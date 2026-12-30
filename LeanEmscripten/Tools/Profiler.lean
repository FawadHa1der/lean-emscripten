import Std.Data.HashMap
import Lean.Data.Json
import LeanEmscripten.Utils
import LeanEmscripten.Config
import LeanEmscripten.Process
import LeanEmscripten.Cache
import LeanEmscripten.SystemLibs
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser
import LeanEmscripten.Wasm.Encoder
import LeanEmscripten.Wasm.Split
import LeanEmscripten.Tools.WasmSourceMap
import LeanEmscripten.Js.Spec.Escaping

namespace LeanEmscripten.Tools

/-- Render `emprofile` HTML report with verified HTML escaping (`Js.Spec.escapeHtml`, #55)
    so untrusted trace strings cannot inject `<script>` or close `<pre>`. -/
def renderEmProfileHtml (eventCount fileCount : Nat) (jsonPayload : String) : String :=
  let safePayload := Js.Spec.escapeHtml jsonPayload
  "<!doctype html><html><head><meta charset=\"utf-8\"><title>Emscripten Toolchain Profile</title></head>" ++
  "<body><h1>Emscripten Toolchain Profile (lean-emscripten)</h1>" ++
  s!"<p>Collected {eventCount} profile events from {fileCount} trace file(s).</p>" ++
  s!"<pre id=\"data\">{safePayload}</pre></body></html>\n"

/--
`emprofile` — aggregate Emscripten toolchain profiler JSON traces (`EMPROFILE=1`)
into an HTML timeline report or JSON summary (port of `tools/emprofile.py`).
-/
def runEmProfile (_cfg : Config) (args : Array String) : IO UInt32 := do
  if args.contains "-h" || args.contains "--help" then
    IO.println "usage: emprofile [--outfile=FILE] [--delete] [TRACE_JSON...]"
    return 0

  let mut outFile := "toolchain_profiler.results.html"
  let mut deleteAfter := false
  let mut files : Array String := #[]
  for a in args do
    if a.startsWith "--outfile=" then outFile := strDrop a 10
    else if a == "--delete" then deleteAfter := true
    else if !a.startsWith "-" then files := files.push a

  if files.isEmpty then
    let tmpDir := System.FilePath.mk "/tmp/emscripten_temp"
    if ← tmpDir.pathExists then
      for e in (← tmpDir.readDir) do
        if e.fileName.startsWith "toolchain_profiler.pid_" && e.fileName.endsWith ".json" then
          files := files.push e.path.toString

  let mut allEvents : Array Lean.Json := #[]
  for f in files do
    if ← isRegularFile f then
      let txt ← IO.FS.readFile f
      match Lean.Json.parse txt with
      | .ok (.arr evs) => allEvents := allEvents ++ evs
      | .ok obj => allEvents := allEvents.push obj
      | .error _ => pure ()
      if deleteAfter then removeRecursive f

  let jsonPayload := (Lean.Json.arr allEvents).compress
  if outFile.endsWith ".json" then
    IO.FS.writeFile outFile jsonPayload
  else
    IO.FS.writeFile outFile (renderEmProfileHtml allEvents.size files.size jsonPayload)
  IO.println s!"Wrote {allEvents.size} profile events to {outFile}"
  return 0

/--
`empath-split` — split a WebAssembly module into deferred sub-modules grouped by source file path
using Pure Lean `WasmSourceMap` + `Wasm.multiSplitModule` (port of `tools/empath-split.py`).
-/
def runEmpathSplit (cfg : Config) (args : Array String) : IO UInt32 := do
  if args.size < 2 || args.contains "-h" || args.contains "--help" then
    IO.println "usage: empath-split INPUT.wasm MANIFEST.json [-o OUT_PRIMARY.wasm]"
    return 0

  let mut inWasm := ""
  let mut manifestFile := ""
  let mut outPrimary := ""
  let mut i := 0
  while i < args.size do
    let a := args[i]!
    if (a == "-o" || a == "--output") && i + 1 < args.size then
      outPrimary := args[i + 1]!; i := i + 2
    else if !a.startsWith "-" then
      if inWasm.isEmpty then inWasm := a
      else if manifestFile.isEmpty then manifestFile := a
      i := i + 1
    else
      i := i + 1

  if inWasm.isEmpty || manifestFile.isEmpty then
    IO.eprintln "empath-split: error: expected INPUT.wasm and MANIFEST.json"
    return 1
  if outPrimary.isEmpty then outPrimary := unsuffixed inWasm ++ ".primary.wasm"

  let raw ← IO.FS.readBinFile inWasm
  let m ← match Wasm.parseModule raw with
    | .ok mod => pure mod
    | .error e => IO.eprintln s!"empath-split: failed to parse wasm: {e}"; return 1

  let manTxt ← IO.FS.readFile manifestFile
  let manJson ← match Lean.Json.parse manTxt with
    | .ok j => pure j
    | .error e => IO.eprintln s!"empath-split: invalid manifest JSON: {e}"; return 1

  let (_, entries) ← extractDwarfMappings cfg (System.FilePath.mk inWasm)
  let nameSec := Wasm.parseNameSection m
  let numImp := m.numImportedFuncs

  -- Map each defined function to its source file via DWARF offset overlap, plus collect all function/export names
  let mut funcSource : Std.HashMap String String := {}
  let mut allDefNames : Array String := #[]
  for idx in [:m.codes.size] do
    let body := m.codes[idx]!
    let fIdx := numImp + idx
    let fnName := nameSec.funcNames.getD fIdx
      ((m.exports.find? fun e => e.kind == .func && e.index == fIdx).map (·.name) |>.getD s!"func_{fIdx}")
    allDefNames := allDefNames.push fnName
    if let some ent := entries.find? fun e => e.address >= body.rawOffset && e.address < body.rawOffset + body.rawSize then
      funcSource := funcSource.insert fnName ent.file

  -- Build split groups from manifest JSON `{ "module_name": ["path_or_fn_pattern", ...] }`
  let mut groups : Array (String × Array String) := #[]
  if let .obj kvs := manJson then
    for (modName, val) in kvs.toList do
      if let .arr patterns := val then
        let pats := patterns.filterMap fun p => match p with | .str s => some s | _ => none
        let mut fns : Array String := #[]
        for fnName in allDefNames do
          let srcFile := funcSource.getD fnName ""
          if pats.any (fun p => (!srcFile.isEmpty && strContainsSubstr srcFile p) || fnName == p) then
            fns := fns.push fnName
        groups := groups.push (modName, fns)

  let splitOut := Wasm.multiSplitModule m groups
  IO.FS.writeBinFile outPrimary (Wasm.encodeModule splitOut.primary)
  for (secName, secMod) in splitOut.secondaries do
    let secPath := System.FilePath.mk (pathDirname outPrimary) / (secName ++ ".wasm")
    IO.FS.writeBinFile secPath (Wasm.encodeModule secMod)
  return 0

-- ============================================================================
-- Pure Lean `gen_struct_info` — compiles real C probe with LLVM `clang` + `wasm-ld`
-- and extracts computed `sizeof`/`offsetof`/`#define` values directly from the
-- compiled `.wasm` binary via `Wasm.parseModule` (zero Node.js, zero Python!).
-- ============================================================================

/-- Strip `//` and `/* ... */` JSONC comments while preserving string literals. -/
def stripJsonComments (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i := 0
  while i < n do
    let c := cs[i]!
    if c == '"' then
      out := out.push c; i := i + 1
      while i < n && cs[i]! != '"' do
        let ch := cs[i]!
        out := out.push ch
        if ch == '\\' && i + 1 < n then
          out := out.push cs[i + 1]!; i := i + 2
        else
          i := i + 1
      if i < n then out := out.push cs[i]!; i := i + 1
    else if c == '/' && i + 1 < n && cs[i + 1]! == '/' then
      i := i + 2
      while i < n && cs[i]! != '\n' do i := i + 1
    else if c == '/' && i + 1 < n && cs[i + 1]! == '*' then
      i := i + 2
      while i + 1 < n && !(cs[i]! == '*' && cs[i + 1]! == '/') do i := i + 1
      i := min n (i + 2)
    else
      out := out.push c; i := i + 1
  return String.ofList out.toList

/-- Tree representing a struct's probed fields (`__size__`, leaf offsets, and nested sub-structs). -/
inductive StructProbeNode where
  | field  (name : String) (intSlot : Nat)
  | nested (name : String) (sizeSlot : Nat) (children : Array StructProbeNode)
  deriving Inhabited

structure StructInfoPlan where
  headers    : Array String := #[]
  intExprs   : Array String := #[]
  floatExprs : Array String := #[]
  structs    : Array StructProbeNode := #[]
  intDefs    : Array (String × Nat) := #[]
  floatDefs  : Array (String × Nat) := #[]

private def collectStructFieldsAux (fuel : Nat) (cType : String) (memberPrefix : Array String)
    (fields : Array Lean.Json) (plan : StructInfoPlan) : Array StructProbeNode × StructInfoPlan :=
  match fuel with
  | 0 => (#[], plan)
  | fuel + 1 => Id.run do
    let mut curPlan := plan
    let mut nodes : Array StructProbeNode := #[]
    for f in fields do
      match f with
      | .str fname =>
        let fullMem := ".".intercalate (memberPrefix.push fname).toList
        let slot := curPlan.intExprs.size
        curPlan := { curPlan with intExprs := curPlan.intExprs.push s!"offsetof({cType}, {fullMem})" }
        nodes := nodes.push (.field fname slot)
      | .obj kvs =>
        for (subName, subVal) in kvs.toList do
          if let .arr subFields := subVal then
            let subPrefix := memberPrefix.push subName
            let sizeofExpr := s!"sizeof((({cType})\{0}).{".".intercalate subPrefix.toList})"
            let szSlot := curPlan.intExprs.size
            curPlan := { curPlan with intExprs := curPlan.intExprs.push sizeofExpr }
            let (children, nextPlan) := collectStructFieldsAux fuel cType subPrefix subFields curPlan
            curPlan := nextPlan
            nodes := nodes.push (.nested subName szSlot children)
      | _ => pure ()
    return (nodes, curPlan)

private def collectStructFields (cType : String) (memberPrefix : Array String)
    (fields : Array Lean.Json) (plan : StructInfoPlan) : Array StructProbeNode × StructInfoPlan :=
  collectStructFieldsAux 64 cType memberPrefix fields plan

/-- Parse a `struct_info.json` document into a `StructInfoPlan` of C probe expressions. -/
def buildStructInfoPlan (json : Lean.Json) : Except String StructInfoPlan := do
  let entries : Array Lean.Json ← match json with
    | .arr xs => pure xs
    | .obj _ => pure #[json]
    | _ => throw "struct_info JSON must be an array or object"
  let mut plan : StructInfoPlan := {}
  for entry in entries do
    if let .ok (.str hdr) := entry.getObjVal? "file" then
      if !plan.headers.contains hdr then
        plan := { plan with headers := plan.headers.push hdr }
    if let .ok (.obj structsObj) := entry.getObjVal? "structs" then
      for (rawName, val) in structsObj.toList do
        if let .arr fields := val then
          let (cType, jsonName) :=
            if rawName.endsWith "#" then
              let nm := strDropEnd rawName 1
              (nm, nm)
            else
              (s!"struct {rawName}", rawName)
          let szSlot := plan.intExprs.size
          plan := { plan with intExprs := plan.intExprs.push s!"sizeof({cType})" }
          let (children, plan') := collectStructFields cType #[] fields plan
          plan := { plan' with structs := plan'.structs.push (.nested jsonName szSlot children) }
    if let .ok (.arr defsArr) := entry.getObjVal? "defines" then
      for d in defsArr do
        match d with
        | .str nm =>
          let slot := plan.intExprs.size
          plan := { plan with
            intExprs := plan.intExprs.push nm
            intDefs := plan.intDefs.push (nm, slot)
          }
        | .arr #[.str fmt, .str nm] =>
          let isFloat := fmt.endsWith "f" || fmt.endsWith "F" || fmt.endsWith "e" || fmt.endsWith "E"
          if isFloat then
            let slot := plan.floatExprs.size
            plan := { plan with
              floatExprs := plan.floatExprs.push nm
              floatDefs := plan.floatDefs.push (nm, slot)
            }
          else
            let slot := plan.intExprs.size
            plan := { plan with
              intExprs := plan.intExprs.push nm
              intDefs := plan.intDefs.push (nm, slot)
            }
        | _ => pure ()
  return plan

/-- Generate the C probe source that embeds all computed `sizeof`/`offsetof`/`#define` values into `.rodata`. -/
private def generateStructProbeC (plan : StructInfoPlan) : String := Id.run do
  let mut lines : Array String := #[
    "#include <stddef.h>",
    "#include <stdint.h>"
  ]
  for h in plan.headers do
    lines := lines.push s!"#include <{h}>"
  let nInts := plan.intExprs.size
  let nFloats := plan.floatExprs.size
  let arrInts := max 1 nInts
  let arrFloats := max 1 nFloats
  lines := lines ++ #[
    "",
    "typedef struct {",
    "  uint64_t magic;",
    "  uint64_t n_ints;",
    "  uint64_t n_floats;",
    s!"  int64_t ints[{arrInts}];",
    s!"  double floats[{arrFloats}];",
    "} __si_probe_t;",
    "",
    "__attribute__((used, visibility(\"default\")))",
    "const __si_probe_t __si_probe = {",
    "  0x535452554354494EULL,",
    s!"  {nInts}ULL,",
    s!"  {nFloats}ULL,"
  ]
  if nInts == 0 then
    lines := lines.push "  { 0 },"
  else
    lines := lines.push "  {"
    for ex in plan.intExprs do
      lines := lines.push s!"    (int64_t)({ex}),"
    lines := lines.push "  },"
  if nFloats == 0 then
    lines := lines.push "  { 0.0 }"
  else
    lines := lines.push "  {"
    for ex in plan.floatExprs do
      lines := lines.push s!"    (double)({ex}),"
    lines := lines.push "  }"
  lines := lines.push "};"
  return "\n".intercalate lines.toList ++ "\n"

private def readU64LE (bs : ByteArray) (off : Nat) : UInt64 :=
  let b0 := (bs.get! off).toUInt64
  let b1 := (bs.get! (off + 1)).toUInt64
  let b2 := (bs.get! (off + 2)).toUInt64
  let b3 := (bs.get! (off + 3)).toUInt64
  let b4 := (bs.get! (off + 4)).toUInt64
  let b5 := (bs.get! (off + 5)).toUInt64
  let b6 := (bs.get! (off + 6)).toUInt64
  let b7 := (bs.get! (off + 7)).toUInt64
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
  (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

private def u64ToSignedInt (u : UInt64) : Int :=
  if u >= (0x8000000000000000 : UInt64) then
    let mag : Nat := ((0xffffffffffffffff - u) + 1).toNat
    Int.negOfNat mag
  else
    Int.ofNat u.toNat

/-- Extract `(ints, floats)` directly from the `.wasm` binary's data segments using the 64-bit magic sentinel. -/
private def extractProbeValuesFromWasm (m : Wasm.WasmModule) (expectedInts expectedFloats : Nat)
    : Except String (Array Int × Array Float) := do
  let magic : UInt64 := 0x535452554354494E
  for seg in m.datas do
    let bs := seg.data
    if bs.size < 24 then continue
    let mut off : Nat := 0
    while off + 24 <= bs.size do
      if readU64LE bs off == magic then
        let nInts := (readU64LE bs (off + 8)).toNat
        let nFloats := (readU64LE bs (off + 16)).toNat
        if nInts == expectedInts && nFloats == expectedFloats then
          let arrInts := max 1 nInts
          let needBytes := 24 + arrInts * 8 + (max 1 nFloats) * 8
          if off + needBytes <= bs.size then
            let mut ints : Array Int := Array.mkEmpty nInts
            for idx in [:nInts] do
              ints := ints.push (u64ToSignedInt (readU64LE bs (off + 24 + idx * 8)))
            let floatBase := off + 24 + arrInts * 8
            let mut floats : Array Float := Array.mkEmpty nFloats
            for idx in [:nFloats] do
              floats := floats.push (Float.ofBits (readU64LE bs (floatBase + idx * 8)))
            return (ints, floats)
      off := off + 8
  throw "gen_struct_info: could not locate __si_probe sentinel in compiled .wasm data section"

private def structNodeToJsonAux (fuel : Nat) (ints : Array Int) (node : StructProbeNode) : String × Lean.Json :=
  match fuel with
  | 0 => ("", .null)
  | fuel + 1 =>
    match node with
    | .field nm slot => (nm, Lean.Json.num (ints.getD slot 0))
    | .nested nm szSlot children =>
      let pairs := #[("__size__", Lean.Json.num (ints.getD szSlot 0))] ++
        children.map (structNodeToJsonAux fuel ints)
      let sorted := pairs.qsort fun a b => a.1 < b.1
      (nm, Lean.Json.mkObj sorted.toList)

private def structNodeToJson (ints : Array Int) (node : StructProbeNode) : String × Lean.Json :=
  structNodeToJsonAux 64 ints node

/--
`gen_struct_info` — generate `struct_info_generated[_wasm64].json` from `struct_info.json`
by compiling a real C probe via LLVM `clang` + `wasm-ld` and reading the exact target ABI
`sizeof`/`offsetof`/`#define` values directly from the compiled `.wasm` data section in Pure Lean!
(Port of `tools/gen_struct_info.py` — zero Python, zero Node.js!)
-/
def runGenStructInfo (cfg : Config) (args : Array String) : IO UInt32 := do
  if args.contains "-h" || args.contains "--help" then
    IO.println "usage: gen_struct_info [--wasm64] [--cxx] [-I DIR] [-D MACRO] [-o OUT.json] [STRUCT_INFO.json...]"
    return 0

  let mut wasm64 := false
  let mut useCxx := false
  let mut outFile := ""
  let mut inFiles : Array String := #[]
  let mut extraClangFlags : Array String := #[]
  let mut i := 0
  while i < args.size do
    let a := args[i]!
    if a == "--wasm64" then wasm64 := true; i := i + 1
    else if a == "--cxx" then useCxx := true; i := i + 1
    else if (a == "-o" || a == "--output") && i + 1 < args.size then
      outFile := args[i + 1]!; i := i + 2
    else if (a == "-I" || a == "-D") && i + 1 < args.size then
      extraClangFlags := extraClangFlags ++ #[a, args[i + 1]!]; i := i + 2
    else if a.startsWith "-I" || a.startsWith "-D" then
      extraClangFlags := extraClangFlags.push a; i := i + 1
    else if !a.startsWith "-" then
      inFiles := inFiles.push a; i := i + 1
    else
      i := i + 1

  if inFiles.isEmpty then
    inFiles := #[(cfg.pathFromRoot "src/struct_info.json").toString]

  -- Parse & merge all input struct_info JSON files
  let mut mergedEntries : Array Lean.Json := #[]
  for f in inFiles do
    if !(← isRegularFile f) then
      IO.eprintln s!"gen_struct_info: error: input file '{f}' not found"
      return 1
    let txt ← IO.FS.readFile f
    let clean := stripJsonComments txt
    match Lean.Json.parse clean with
    | .error e =>
      IO.eprintln s!"gen_struct_info: error parsing '{f}': {e}"
      return 1
    | .ok (.arr xs) => mergedEntries := mergedEntries ++ xs
    | .ok obj => mergedEntries := mergedEntries.push obj

  let plan ← match buildStructInfoPlan (Lean.Json.arr mergedEntries) with
    | .ok p => pure p
    | .error e => IO.eprintln s!"gen_struct_info: {e}"; return 1

  let cache ← Cache.create cfg
  ensureSysroot cfg cache

  let tmpDir ← IO.FS.createTempDir
  try
    let ext := if useCxx then ".cpp" else ".c"
    let probeSrc := tmpDir / ("probe" ++ ext)
    let probeObj := tmpDir / "probe.o"
    let probeWasm := tmpDir / "probe.wasm"
    IO.FS.writeFile probeSrc (generateStructProbeC plan)

    let triple := if wasm64 then "wasm64-unknown-emscripten" else "wasm32-unknown-emscripten"
    let mut clangArgs : Array String := #[
      "-target", triple,
      "-D_GNU_SOURCE",
      s!"--sysroot={cache.rootDir / "sysroot"}",
      "-I" ++ (cfg.pathFromRoot "system/include").toString,
      "-I" ++ (cfg.pathFromRoot "system/lib/libc/musl/arch/emscripten").toString,
      "-I" ++ (cfg.pathFromRoot "system/lib/libc/musl/arch/generic").toString,
      "-I" ++ (cfg.pathFromRoot "system/lib/libc/musl/src/internal").toString,
      "-I" ++ (cfg.pathFromRoot "system/lib/libc/musl/src/include").toString,
      "-I" ++ (cfg.pathFromRoot "system/lib/pthread").toString,
      "-O0",
      "-Wno-unused-command-line-argument",
      "-c", probeSrc.toString,
      "-o", probeObj.toString
    ]
    if useCxx then
      clangArgs := clangArgs ++ #[
        "-I" ++ (cfg.pathFromRoot "system/lib/libcxxabi/src").toString,
        "-I" ++ (cfg.pathFromRoot "system/lib/wasmfs").toString,
        "-D__EMSCRIPTEN_EXCEPTIONS__"
      ]
    clangArgs := clangArgs ++ extraClangFlags

    checkCall cfg (cfg.clangTool useCxx) clangArgs

    let mut ldArgs : Array String := #[
      "--no-entry",
      "--export=__si_probe",
      probeObj.toString,
      "-o", probeWasm.toString
    ]
    if wasm64 then ldArgs := #["-mwasm64"] ++ ldArgs
    checkCall cfg (cfg.llvmTool "wasm-ld") ldArgs

    let wasmBytes ← IO.FS.readBinFile probeWasm
    let wasmMod ← match Wasm.parseModule wasmBytes with
      | .ok m => pure m
      | .error e => IO.eprintln s!"gen_struct_info: failed to parse probe wasm: {e}"; return 1

    let (ints, floats) ← match extractProbeValuesFromWasm wasmMod plan.intExprs.size plan.floatExprs.size with
      | .ok v => pure v
      | .error e => IO.eprintln e; return 1

    let mut defPairs : Array (String × Lean.Json) := #[]
    for (nm, slot) in plan.intDefs do
      defPairs := defPairs.push (nm, Lean.Json.num (ints.getD slot 0))
    for (nm, slot) in plan.floatDefs do
      let fv := floats.getD slot 0.0
      match Lean.JsonNumber.fromFloat? fv with
      | .inr jn => defPairs := defPairs.push (nm, Lean.Json.num jn)
      | .inl s => defPairs := defPairs.push (nm, Lean.Json.str s)
    let sortedDefs := defPairs.qsort fun a b => a.1 < b.1

    let structPairs := plan.structs.map (structNodeToJson ints)
    let sortedStructs := structPairs.qsort fun a b => a.1 < b.1

    let outJson := Lean.Json.mkObj [
      ("defines", Lean.Json.mkObj sortedDefs.toList),
      ("structs", Lean.Json.mkObj sortedStructs.toList)
    ]
    let outStr := outJson.pretty ++ "\n"
    if outFile.isEmpty then
      IO.print outStr
    else
      IO.FS.writeFile outFile outStr
    return 0
  finally
    removeRecursive tmpDir

-- ============================================================================
-- Live Toolchain Profiler (`EMPROFILE=1` JSON traces & `EMPROFILE=2` stderr log)
-- ============================================================================

structure ProfileSession where
  mode     : Nat := 0
  pid      : Nat := 0
  startMs  : Nat := 0
  events   : IO.Ref (Array Lean.Json)

def ProfileSession.start (toolName : String) (args : Array String) : IO ProfileSession := do
  let mode := match (← IO.getEnv "EMPROFILE") with
    | some v => v.toNat?.getD 0
    | none => 0
  let nowMs ← IO.monoMsNow
  let pid := (← IO.Process.getPID).toNat
  let evRef ← IO.mkRef (#[] : Array Lean.Json)
  let sess : ProfileSession := { mode := mode, pid := pid, startMs := nowMs, events := evRef }
  if mode == 1 then
    let ev := Lean.Json.mkObj [
      ("op", .str "start"),
      ("pid", .num pid),
      ("time", .num nowMs),
      ("cmdLine", .arr ((#[toolName] ++ args).map Lean.Json.str))
    ]
    evRef.modify (·.push ev)
  return sess

def ProfileSession.recordBlock (sess : ProfileSession) (name : String) (action : IO α) : IO α := do
  if sess.mode == 0 then
    return ← action
  let t0 ← IO.monoMsNow
  if sess.mode >= 2 then
    IO.eprintln s!"profiler:INFO: start block \"{name}\""
  if sess.mode == 1 then
    sess.events.modify (·.push (Lean.Json.mkObj [
      ("op", .str "enterBlock"), ("pid", .num sess.pid), ("time", .num t0), ("name", .str name)
    ]))
  let res ← action
  let t1 ← IO.monoMsNow
  let durMs := t1 - t0
  if sess.mode >= 2 then
    let secs := durMs / 1000
    let ms := durMs % 1000
    let msStr := (if ms < 10 then "00" else if ms < 100 then "0" else "") ++ toString ms
    IO.eprintln s!"profiler:INFO: block \"{name}\" took {secs}.{msStr} seconds"
  if sess.mode == 1 then
    sess.events.modify (·.push (Lean.Json.mkObj [
      ("op", .str "exitBlock"), ("pid", .num sess.pid), ("time", .num t1), ("name", .str name), ("durationMs", .num durMs)
    ]))
  return res

def ProfileSession.finish (sess : ProfileSession) (exitCode : UInt32) : IO Unit := do
  if sess.mode != 1 then return
  let nowMs ← IO.monoMsNow
  sess.events.modify (·.push (Lean.Json.mkObj [
    ("op", .str "exit"), ("pid", .num sess.pid), ("time", .num nowMs),
    ("returncode", .num exitCode.toNat), ("totalMs", .num (nowMs - sess.startMs))
  ]))
  let outDir ← match (← IO.getEnv "EMPROFILE_DIR") with
    | some d => pure (System.FilePath.mk d)
    | none => pure (System.FilePath.mk "/tmp/emscripten_temp")
  safeEnsureDirs outDir
  let traceFile := outDir / s!"toolchain_profiler.pid_{sess.pid}_{nowMs}.json"
  let evs ← sess.events.get
  IO.FS.writeFile traceFile ((Lean.Json.arr evs).pretty ++ "\n")

-- ============================================================================
-- `emcoverage` — Pure Lean Emscripten coverage runner & report generator
-- (port of `tools/emcoverage.py` — completes 23/23 official Emscripten CLI tools!)
-- ============================================================================

private def knownLeanTools : Array String := #[
  "emcc", "em++", "emar", "emranlib", "emnm", "emdwp", "emstrip", "emsize",
  "em-config", "emconfigure", "emmake", "emcmake", "embuilder", "emscan-deps",
  "emsymbolizer", "file_packager", "wasm-sourcemap", "webidl_binder", "emrun",
  "emprofile", "empath-split", "gen_struct_info", "emcoverage"
]

def runEmCoverage (_cfg : Config) (args : Array String) : IO UInt32 := do
  let storeDir ← match (← IO.getEnv "EMCOVERAGE_DIR") with
    | some d => pure (System.FilePath.mk d)
    | none => pure (System.FilePath.mk ".emcoverage")

  if args.isEmpty || args[0]! == "help" || args[0]! == "-h" || args[0]! == "--help" then
    IO.println "Usage: emcoverage <help|reset|report|html|xml|COMMAND> ..."
    IO.println ""
    IO.println "Special commands:"
    IO.println "  - help:   show this message"
    IO.println "  - reset:  remove all gathered coverage information"
    IO.println "  - report: show a quick overview of gathered coverage information"
    IO.println "  - html:   generate coverage HTML report in ./htmlcov/index.html"
    IO.println "  - xml:    generate Cobertura XML coverage report in ./coverage.xml"
    return 0

  let cmd := args[0]!
  if cmd == "reset" then
    if ← storeDir.pathExists then
      removeRecursive storeDir
    return 0

  if cmd == "report" || cmd == "html" || cmd == "xml" then
    let mut records : Array (String × Nat × Nat × Nat) := #[] -- (tool, hits, okCount, totalMs)
    let mut toolMap : Std.HashMap String (Nat × Nat × Nat) := {}
    if ← storeDir.pathExists then
      for e in (← storeDir.readDir) do
        if e.fileName.endsWith ".json" && (← isRegularFile e.path) then
          let txt ← IO.FS.readFile e.path
          if let .ok j := Lean.Json.parse txt then
            let tool := match j.getObjVal? "tool" with | .ok (.str s) => s | _ => "unknown"
            let rc := match j.getObjVal? "returncode" with | .ok (.num n) => n.mantissa.toNat | _ => 1
            let ms := match j.getObjVal? "durationMs" with | .ok (.num n) => n.mantissa.toNat | _ => 0
            let (h, ok, tot) := toolMap.getD tool (0, 0, 0)
            toolMap := toolMap.insert tool (h + 1, ok + (if rc == 0 then 1 else 0), tot + ms)
    for (t, (h, ok, tot)) in toolMap.toList do
      records := records.push (t, h, ok, tot)
    records := records.qsort fun a b => a.1 < b.1
    let covered := records.size
    let totalTools := knownLeanTools.size
    let pct := if totalTools == 0 then 0 else (covered * 100) / totalTools
    if cmd == "report" then
      IO.println "Tool                     Runs    Pass   Time(ms)"
      IO.println "------------------------------------------------"
      for (t, h, ok, tot) in records do
        let pad := String.ofList (List.replicate (if t.length < 24 then 24 - t.length else 1) ' ')
        IO.println s!"{t}{pad}{h}       {ok}      {tot}"
      IO.println "------------------------------------------------"
      IO.println s!"TOTAL tools exercised: {covered}/{totalTools} ({pct}%)"
      return 0
    else if cmd == "html" then
      safeEnsureDirs (System.FilePath.mk "htmlcov")
      let rows := records.map fun (t, h, ok, tot) =>
        s!"<tr><td>{t}</td><td>{h}</td><td>{ok}</td><td>{tot}ms</td></tr>"
      let html :=
        "<!doctype html><html><head><meta charset=\"utf-8\"><title>emcoverage report</title></head>" ++
        s!"<body><h1>Emscripten Coverage Report (lean-emscripten)</h1><p>Tools exercised: {covered}/{totalTools} ({pct}%)</p>" ++
        "<table border=\"1\"><tr><th>Tool</th><th>Runs</th><th>Pass</th><th>Duration</th></tr>" ++
        "".intercalate rows.toList ++ "</table></body></html>\n"
      IO.FS.writeFile (System.FilePath.mk "htmlcov" / "index.html") html
      IO.println s!"Wrote HTML coverage report to htmlcov/index.html ({covered}/{totalTools} tools)"
      return 0
    else
      let cls := records.map fun (t, h, ok, _) =>
        let rate := if h == 0 then "0.0" else if ok == h then "1.0" else "0.5"
        s!"    <class name=\"{t}\" filename=\"{t}\" line-rate=\"{rate}\" branch-rate=\"1.0\"/>"
      let xml :=
        "<?xml version=\"1.0\" ?>\n" ++
        s!"<coverage version=\"1.0\" line-rate=\"{pct / 100}.{pct % 100}\" lines-covered=\"{covered}\" lines-valid=\"{totalTools}\">\n" ++
        "  <packages><package name=\"lean-emscripten\"><classes>\n" ++
        "\n".intercalate cls.toList ++ "\n" ++
        "  </classes></package></packages>\n</coverage>\n"
      IO.FS.writeFile "coverage.xml" xml
      IO.println s!"Wrote XML coverage report to coverage.xml ({covered}/{totalTools} tools)"
      return 0

  -- Execute wrapped command and record coverage entry
  safeEnsureDirs storeDir
  let subCmd := args[0]!
  let subArgs := args.extract 1 args.size
  let appPath ← IO.appPath
  let (execProg, execArgs) :=
    if knownLeanTools.contains (pathBasename subCmd) then
      (appPath.toString, #["--lean-tool=" ++ pathBasename subCmd] ++ subArgs)
    else
      (subCmd, subArgs)
  let t0 ← IO.monoMsNow
  let child ← IO.Process.spawn {
    cmd := execProg
    args := execArgs
    stdin := .inherit
    stdout := .inherit
    stderr := .inherit
  }
  let rc ← child.wait
  let t1 ← IO.monoMsNow
  let pid := (← IO.Process.getPID).toNat
  let recJson := Lean.Json.mkObj [
    ("tool", .str (pathBasename subCmd)),
    ("args", .arr (subArgs.map Lean.Json.str)),
    ("returncode", .num rc.toNat),
    ("durationMs", .num (t1 - t0)),
    ("timestampMs", .num t0)
  ]
  IO.FS.writeFile (storeDir / s!"cov_{pid}_{t0}.json") (recJson.pretty ++ "\n")
  return rc

end LeanEmscripten.Tools
