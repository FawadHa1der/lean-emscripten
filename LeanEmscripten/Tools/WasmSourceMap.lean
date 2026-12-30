import Std.Data.HashMap
import Std.Data.TreeMap
import Lean.Data.Json
import LeanEmscripten.Utils
import LeanEmscripten.Encoding.Vlq
import LeanEmscripten.Config
import LeanEmscripten.Process
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser
import LeanEmscripten.Wasm.Encoder

namespace LeanEmscripten.Tools

/-- Single decoded source map entry `(wasmByteOffset, sourceFile, line1Based, col1Based)`. -/
structure SourceMapEntry where
  address : Nat
  file    : String
  line    : Nat
  column  : Nat
  deriving Repr, Inhabited

/-- Parsed Source Map v3 with `Std.TreeMap` offset index for `O(log N)` floor lookup (`emsymbolizer`). -/
structure ParsedSourceMap where
  sources  : Array String := #[]
  entries  : Std.TreeMap Nat SourceMapEntry compare := {}
  deriving Inhabited

/-- Unescape octal `\NNN` UTF-8 escapes produced by `llvm-dwarfdump` in `comp_dir`/`file` strings. -/
def unescapeDwarfOctal (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut bytes : Array UInt8 := #[]
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '\\' && i + 3 < cs.size &&
       '0' <= cs[i+1]! && cs[i+1]! <= '7' &&
       '0' <= cs[i+2]! && cs[i+2]! <= '7' &&
       '0' <= cs[i+3]! && cs[i+3]! <= '7' then
      let d1 := cs[i+1]!.toNat - '0'.toNat
      let d2 := cs[i+2]!.toNat - '0'.toNat
      let d3 := cs[i+3]!.toNat - '0'.toNat
      bytes := bytes.push (UInt8.ofNat (d1 * 64 + d2 * 8 + d3))
      i := i + 4
    else if c == '\\' && i + 1 < cs.size then
      let esc := cs[i+1]!
      let b : UInt8 := match esc with
        | 'n' => 10 | 't' => 9 | 'r' => 13 | '\\' => 92 | '"' => 34 | other => UInt8.ofNat other.toNat
      bytes := bytes.push b
      i := i + 2
    else
      for b in (String.singleton c).toUTF8.data do bytes := bytes.push b
      i := i + 1
  return String.fromUTF8! (ByteArray.mk bytes)

/-- Pure decoding state for Source Map v3 VLQ mappings (`upstream #28656`, `#28643`). -/
structure SourceMapDecodeState where
  genCol  : Int := 0
  srcIdx  : Int := 0
  srcLine : Int := 0
  srcCol  : Int := 0
  entries : Std.TreeMap Nat SourceMapEntry compare := {}
  deriving Inhabited

/-- Decode comma-separated VLQ segments within a single Source Map v3 line.
    Fails closed (`.error`) on any invalid Base64-VLQ segment (e.g. `'='` padding,
    non-Base64 chars, or truncated continuation digits) instead of silently ignoring it. -/
def parseSourceMapLineSegs (sourcesArr : Array String) (st : SourceMapDecodeState) :
    List String → Except String SourceMapDecodeState
  | [] => .ok st
  | seg :: rest =>
    if seg.isEmpty then
      parseSourceMapLineSegs sourcesArr st rest
    else
      match Encoding.decodeVlqSegment seg with
      | none => .error s!"invalid Base64-VLQ segment '{seg}'"
      | some vals =>
        let st' :=
          match vals with
          | dGenCol :: dSrcIdx :: dSrcLine :: dSrcCol :: _ =>
            let genCol'  := st.genCol + dGenCol
            let srcIdx'  := st.srcIdx + dSrcIdx
            let srcLine' := st.srcLine + dSrcLine
            let srcCol'  := st.srcCol + dSrcCol
            let entries' :=
              if genCol' >= 0 && srcIdx' >= 0 then
                let addr := genCol'.toNat
                let file := sourcesArr.getD srcIdx'.toNat ""
                st.entries.insert addr {
                  address := addr
                  file := file
                  line := (max 0 srcLine').toNat + 1
                  column := (max 0 srcCol').toNat + 1
                }
              else st.entries
            { genCol := genCol', srcIdx := srcIdx', srcLine := srcLine', srcCol := srcCol', entries := entries' }
          | dGenCol :: _ =>
            { st with genCol := st.genCol + dGenCol }
          | [] => st
        parseSourceMapLineSegs sourcesArr st' rest

/-- Decode `;`-separated Source Map v3 mapping lines (resetting `genCol := 0` per line per spec). -/
def parseSourceMapLines (sourcesArr : Array String) (st : SourceMapDecodeState) :
    List String → Except String SourceMapDecodeState
  | [] => .ok st
  | line :: rest =>
    match parseSourceMapLineSegs sourcesArr { st with genCol := 0 } (line.splitOn ",") with
    | .error e => .error e
    | .ok st' => parseSourceMapLines sourcesArr st' rest

/-- Parse a complete Source Map v3 `"mappings"` string into an offset-indexed `TreeMap`. -/
def parseSourceMapMappings (sourcesArr : Array String) (mappingsStr : String) :
    Except String (Std.TreeMap Nat SourceMapEntry compare) :=
  match parseSourceMapLines sourcesArr {} (mappingsStr.splitOn ";") with
  | .ok st => .ok st.entries
  | .error e => .error e

/-- Parse a Source Map v3 JSON string into a `ParsedSourceMap` with `Std.TreeMap` floor lookup! -/
def parseSourceMapJson (jsonStr : String) : Except String ParsedSourceMap := do
  let j ← Lean.Json.parse jsonStr
  let sourcesArr : Array String := match j.getObjVal? "sources" with
    | .ok (.arr xs) => xs.map fun x => match x with | .str s => s | _ => ""
    | _ => #[]
  let mappingsStr : String ← match j.getObjVal? "mappings" with
    | .ok (.str s) => .ok s
    | .ok _ => .error "source map 'mappings' field must be a string"
    | .error _ => .ok ""
  let tree ← parseSourceMapMappings sourcesArr mappingsStr
  return { sources := sourcesArr, entries := tree }

/-- Look up the closest source location at or before Wasm byte offset `addr` using `TreeMap.getEntryLE?`. -/
def ParsedSourceMap.lookup (sm : ParsedSourceMap) (addr : Nat) : Option SourceMapEntry :=
  match sm.entries.getEntryLE? addr with
  | some (_, e) => some e
  | none => none

/-- Find the raw byte offset of the WebAssembly `code` section payload in a Wasm binary. -/
def findCodeSectionOffset (wasmBytes : ByteArray) : Nat := Id.run do
  if wasmBytes.size < 8 then return 0
  let mut pos := 8
  while pos < wasmBytes.size do
    let secId := wasmBytes[pos]!.toNat
    pos := pos + 1
    match Encoding.decodeUleb wasmBytes pos with
    | none => break
    | some (secSize, nextPos) =>
      if secId == 10 then -- Code section ID = 10
        return nextPos
      pos := nextPos + secSize
  return 0

/--
Extract line-table mappings from a Wasm binary's DWARF `.debug_line` section by invoking
ONLY LLVM `llvm-dwarfdump --debug-line` and parsing its output in Pure Lean 4!
-/
def extractDwarfMappings (cfg : Config) (wasmPath : System.FilePath)
    (prefixes : Array (String × String) := #[]) : IO (Array String × Array SourceMapEntry) := do
  let rawBytes ← IO.FS.readBinFile wasmPath
  let codeSecOffset := findCodeSectionOffset rawBytes
  let out ← checkOutput cfg (cfg.llvmTool "llvm-dwarfdump") #["--debug-line", wasmPath.toString]

  let mut sources : Array String := #[]
  let mut sourceIndex : Std.HashMap String Nat := {}
  let mut entries : Array SourceMapEntry := #[]

  -- Per debug_line table state
  let mut includeDirs : Std.HashMap Nat String := {}
  let mut fileNames : Std.HashMap Nat String := {}
  let mut inRows := false
  let mut curDirIdx : Nat := 0
  let mut curFileIdx : Nat := 0

  let remapPath (p : String) : String := Id.run do
    let mut r := p
    for (oldP, newP) in prefixes do
      if r.startsWith oldP then
        r := newP ++ strDrop r oldP.length
    return r

  for rawLine in out.splitOn "\n" do
    let line := strTrim rawLine
    if line.startsWith "debug_line[" then
      includeDirs := {}
      fileNames := {}
      inRows := false
    else if line.startsWith "include_directories[" then
      if let some lbr := (line.splitOn "[").getD 1 "" |>.splitOn "]" |>.head? then
        curDirIdx := (strTrim lbr).toNat?.getD 0
      if let some qPart := (line.splitOn "\"").getD 1 "" |> some then
        if !qPart.isEmpty then
          includeDirs := includeDirs.insert curDirIdx (unescapeDwarfOctal qPart)
    else if line.startsWith "file_names[" then
      if let some lbr := (line.splitOn "[").getD 1 "" |>.splitOn "]" |>.head? then
        curFileIdx := (strTrim lbr).toNat?.getD 0
    else if line.startsWith "name:" && !inRows then
      match line.splitOn "\"" with
      | _ :: nm :: _ =>
        fileNames := fileNames.insert curFileIdx (unescapeDwarfOctal nm)
      | _ => pure ()
    else if line.startsWith "dir_index:" && !inRows then
      let dIdx := (strTrim (strDrop line 10)).toNat?.getD 0
      let baseName := fileNames.getD curFileIdx ""
      if !baseName.isEmpty && !baseName.startsWith "/" then
        if let some dir0 := includeDirs.get? dIdx then
          let dir := if dir0.endsWith "/" && dir0 != "/" then strDropEnd dir0 1 else dir0
          let fullDir :=
            if !dir.isEmpty && !dir.startsWith "/" && dIdx != 0 then
              match includeDirs.get? 0 with
              | some compDir0 =>
                let compDir := if compDir0.endsWith "/" && compDir0 != "/" then strDropEnd compDir0 1 else compDir0
                if compDir.isEmpty then dir else if dir == "." then compDir else compDir ++ "/" ++ dir
              | none => dir
            else dir
          if !fullDir.isEmpty && fullDir != "." then
            fileNames := fileNames.insert curFileIdx (if fullDir == "/" then "/" ++ baseName else fullDir ++ "/" ++ baseName)
    else if line.startsWith "Address" && strContainsSubstr line "Line" && strContainsSubstr line "Column" then
      inRows := true
    else if inRows && line.startsWith "0x" then
      let cols := (line.splitOn " ").filter (!·.isEmpty)
      if cols.length >= 4 then
        let addrStr := cols[0]!
        let lineNum := (cols[1]!).toNat?.getD 0
        let colNum := (cols[2]!).toNat?.getD 0
        let fileId := (cols[3]!).toNat?.getD 0
        if let some relAddr := parseIntAuto addrStr then
          if relAddr > 0 && relAddr < 0xffffff00 && lineNum > 0 then
            let rawFile := fileNames.getD fileId ""
            if !rawFile.isEmpty then
              let mappedFile := remapPath rawFile
              if !sourceIndex.contains mappedFile then
                sourceIndex := sourceIndex.insert mappedFile sources.size
                sources := sources.push mappedFile
              entries := entries.push {
                address := codeSecOffset + relAddr.toNat
                file := mappedFile
                line := lineNum
                column := max 1 colNum
              }
    else if line.isEmpty then
      inRows := false

  let sorted := entries.qsort fun a b => a.address < b.address
  return (sources, sorted)

/-- Build a Source Map v3 JSON string from `(sources, sortedEntries)` using Pure Lean VLQ encoding! -/
def buildSourceMapV3Json (sources : Array String) (entries : Array SourceMapEntry)
    (embedSources : Bool := false) : IO String := do
  let mut srcToIdx : Std.HashMap String Nat := {}
  for i in [:sources.size] do
    srcToIdx := srcToIdx.insert sources[i]! i

  let mut prevAddr : Int := 0
  let mut prevSrc : Int := 0
  let mut prevLine : Int := 0
  let mut prevCol : Int := 0
  let mut segs : Array String := Array.mkEmpty entries.size

  for e in entries do
    if let some si := srcToIdx.get? e.file then
      let addrI : Int := Int.ofNat e.address
      let srcI : Int := Int.ofNat si
      let lineI : Int := Int.ofNat (if e.line > 0 then e.line - 1 else 0)
      let colI : Int := Int.ofNat (if e.column > 0 then e.column - 1 else 0)
      let seg := Encoding.encodeVlqSegment [
        addrI - prevAddr,
        srcI - prevSrc,
        lineI - prevLine,
        colI - prevCol
      ]
      segs := segs.push seg
      prevAddr := addrI
      prevSrc := srcI
      prevLine := lineI
      prevCol := colI

  let mut fields : List (String × Lean.Json) := [
    ("version", Lean.toJson (3 : Nat)),
    ("sources", .arr (sources.map .str)),
    ("names", .arr #[]),
    ("mappings", .str (",".intercalate segs.toList))
  ]
  if embedSources then
    let mut contents : Array Lean.Json := #[]
    for sp in sources do
      if ← isRegularFile sp then
        contents := contents.push (.str (← IO.FS.readFile sp))
      else
        contents := contents.push .null
    fields := fields ++ [("sourcesContent", .arr contents)]

  return (Lean.Json.mkObj fields).compress

/--
Pure Lean CLI implementation of `wasm-sourcemap` (`tools/wasm-sourcemap.py`).
Supports `-o` (`--output`), `-w` (`--wasm`), `-s` (`--strip`), `-u` (`--source-map-url`),
`--prefix=OLD=NEW`, `--sources`, `--basepath`.
-/
def runWasmSourceMap (cfg : Config) (args : Array String) : IO UInt32 := do
  if args.isEmpty || args.contains "-h" || args.contains "--help" then
    IO.println "usage: wasm-sourcemap WASM [-o OUT.map] [-w OUT.wasm] [-s] [-u URL] [--prefix=OLD=NEW] [--sources]"
    return 0

  let mut inputWasm := ""
  let mut outMap : Option String := none
  let mut outWasm : Option String := none
  let mut stripDebug := false
  let mut sourceMapUrl : Option String := none
  let mut prefixes : Array (String × String) := #[]
  let mut embedSources := false

  let mut i := 0
  while i < args.size do
    let a := args[i]!
    if (a == "-o" || a == "--output") && i + 1 < args.size then
      outMap := some args[i + 1]!; i := i + 2
    else if a.startsWith "--output=" then
      outMap := some (strDrop a 9); i := i + 1
    else if (a == "-w" || a == "--wasm") && i + 1 < args.size then
      outWasm := some args[i + 1]!; i := i + 2
    else if a.startsWith "--wasm=" then
      outWasm := some (strDrop a 7); i := i + 1
    else if a == "-s" || a == "--strip" then
      stripDebug := true; i := i + 1
    else if (a == "-u" || a == "--source-map-url") && i + 1 < args.size then
      sourceMapUrl := some args[i + 1]!; i := i + 2
    else if a.startsWith "--source-map-url=" then
      sourceMapUrl := some (strDrop a 17); i := i + 1
    else if a == "--sources" then
      embedSources := true; i := i + 1
    else if a == "--prefix" && i + 1 < args.size then
      match args[i + 1]!.splitOn "=" with
      | [oldP, newP] => prefixes := prefixes.push (oldP, newP)
      | [oldP] => prefixes := prefixes.push (oldP, "")
      | _ => pure ()
      i := i + 2
    else if a.startsWith "--prefix=" then
      match (strDrop a 9).splitOn "=" with
      | [oldP, newP] => prefixes := prefixes.push (oldP, newP)
      | [oldP] => prefixes := prefixes.push (oldP, "")
      | _ => pure ()
      i := i + 1
    else if !a.startsWith "-" && inputWasm.isEmpty then
      inputWasm := a; i := i + 1
    else
      i := i + 1

  if inputWasm.isEmpty then
    IO.eprintln "wasm-sourcemap: error: no input wasm file specified"
    return 1

  let (sources, entries) ← extractDwarfMappings cfg (System.FilePath.mk inputWasm) prefixes
  let mapJson ← buildSourceMapV3Json sources entries embedSources

  match outMap with
  | some mp => IO.FS.writeFile mp mapJson
  | none => IO.println mapJson

  if let some wp := outWasm then
    let mut raw ← IO.FS.readBinFile inputWasm
    if stripDebug then
      raw := (Wasm.stripDebugSectionsRaw raw).toOption.getD raw
    if let some url := sourceMapUrl then
      let urlBytes := url.toUTF8
      let payload := Encoding.encodeUleb urlBytes.size ++ urlBytes
      raw := (Wasm.replaceOrAppendCustomSectionRaw raw "sourceMappingURL" payload).toOption.getD raw
    IO.FS.writeBinFile wp raw

  return 0

end LeanEmscripten.Tools
