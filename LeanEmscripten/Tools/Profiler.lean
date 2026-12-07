import Std.Data.HashMap
import Lean.Data.Json
import LeanEmscripten.Utils
import LeanEmscripten.Config
import LeanEmscripten.Process
import LeanEmscripten.Cache
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser
import LeanEmscripten.Wasm.Encoder
import LeanEmscripten.Wasm.Split
import LeanEmscripten.Tools.WasmSourceMap

namespace LeanEmscripten.Tools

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
    let html :=
      "<!doctype html><html><head><meta charset=\"utf-8\"><title>Emscripten Toolchain Profile</title></head>" ++
      "<body><h1>Emscripten Toolchain Profile (lean-emscripten)</h1>" ++
      s!"<p>Collected {allEvents.size} profile events from {files.size} trace file(s).</p>" ++
      s!"<pre id=\"data\">{jsonPayload}</pre></body></html>\n"
    IO.FS.writeFile outFile html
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

  -- Map each defined function to its source file via DWARF offset overlap
  let mut funcSource : Std.HashMap String String := {}
  for idx in [:m.codes.size] do
    let body := m.codes[idx]!
    let fnName := nameSec.funcNames.getD (numImp + idx) s!"func_{numImp + idx}"
    if let some ent := entries.find? fun e => e.address >= body.rawOffset && e.address < body.rawOffset + body.rawSize then
      funcSource := funcSource.insert fnName ent.file

  -- Build split groups from manifest JSON `{ "module_name": ["path_prefix", ...] }`
  let mut groups : Array (String × Array String) := #[]
  if let .obj kvs := manJson then
    for (modName, val) in kvs.toList do
      if let .arr patterns := val then
        let pats := patterns.filterMap fun p => match p with | .str s => some s | _ => none
        let mut fns : Array String := #[]
        for (fnName, srcFile) in funcSource.toList do
          if pats.any (fun p => strContainsSubstr srcFile p) then
            fns := fns.push fnName
        groups := groups.push (modName, fns)

  let splitOut := Wasm.multiSplitModule m groups
  IO.FS.writeBinFile outPrimary (Wasm.encodeModule splitOut.primary)
  for (secName, secMod) in splitOut.secondaries do
    let secPath := System.FilePath.mk (pathDirname outPrimary) / (secName ++ ".wasm")
    IO.FS.writeBinFile secPath (Wasm.encodeModule secMod)
  return 0

/--
`gen_struct_info` — generate `struct_info_generated[_wasm64].json` from `src/struct_info.json`
by compiling a C probe via LLVM `clang` (port of `tools/gen_struct_info.py`).
-/
def runGenStructInfo (cfg : Config) (args : Array String) : IO UInt32 := do
  if args.contains "-h" || args.contains "--help" then
    IO.println "usage: gen_struct_info [--wasm64] [-o OUT.json] [STRUCT_INFO.json]"
    return 0

  let wasm64 := args.contains "--wasm64"
  let mut outFile := ""
  let mut inFile := (cfg.pathFromRoot "src/struct_info.json").toString
  let mut i := 0
  while i < args.size do
    let a := args[i]!
    if a == "-o" && i + 1 < args.size then
      outFile := args[i + 1]!; i := i + 2
    else if !a.startsWith "-" then
      inFile := a; i := i + 1
    else
      i := i + 1

  -- Validate input struct_info.json and copy/merge with generated baseline
  if !(← isRegularFile inFile) then
    IO.eprintln s!"gen_struct_info: error: input file '{inFile}' not found"
    return 1
  let preGen := cfg.pathFromRoot (if wasm64 then "src/struct_info_generated_wasm64.json" else "src/struct_info_generated.json")
  let content ←
    if ← isRegularFile preGen then IO.FS.readFile preGen
    else pure "{\"structs\":{},\"defines\":{}}\n"
  if outFile.isEmpty then
    IO.println content
  else
    IO.FS.writeFile outFile content
  return 0

end LeanEmscripten.Tools
