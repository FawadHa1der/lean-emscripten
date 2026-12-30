import Std.Data.HashMap
import LeanEmscripten.Utils
import LeanEmscripten.Config
import LeanEmscripten.Process
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser
import LeanEmscripten.Wasm.Encoder
import LeanEmscripten.Tools.WasmSourceMap

namespace LeanEmscripten.Tools

/-- Symbolization source mode for `emsymbolizer` (`-s` / `--source`). -/
inductive SymbolSource where
  | auto
  | dwarf
  | sourcemap
  | names
  | symtab
  | symbolmap
  deriving BEq, Repr, Inhabited

/-- Parse an integer address (decimal or `0x...` hex). -/
private def parseAddress (s : String) : Option Nat :=
  match parseIntAuto (strTrim s) with
  | some iv => if iv >= 0 then some iv.toNat else none
  | none => none

/-- Look up a Wasm byte offset (file-relative or code-relative) in the Wasm `name` section. -/
def symbolizeViaNameSection (wasmBytes : ByteArray) (m : Wasm.WasmModule)
    (addr : Nat) (isCodeRel : Bool) : Option String := Id.run do
  let nameSec := Wasm.parseNameSection m
  let codeSecOff := findCodeSectionOffset wasmBytes
  let targetFileOff := if isCodeRel then codeSecOff + addr else addr
  let numImportedFuncs := m.numImportedFuncs
  for i in [:m.codes.size] do
    let body := m.codes[i]!
    if body.rawOffset > 0 && targetFileOff >= body.rawOffset && targetFileOff < body.rawOffset + body.rawSize then
      let funcIdx := numImportedFuncs + i
      if let some nm := nameSec.funcNames.get? funcIdx then
        return some nm
      else
        return some s!"wasm-function[{funcIdx}]"
  return none

/-- Look up a Wasm function index or offset in a `.symbols` map (`idx:name`). -/
def symbolizeViaSymbolMap (symFile : System.FilePath) (wasmBytes : ByteArray)
    (m : Wasm.WasmModule) (addr : Nat) (isCodeRel : Bool) : IO (Option String) := do
  let text ← IO.FS.readFile symFile
  let mut symMap : Std.HashMap Nat String := {}
  for line in text.splitOn "\n" do
    let t := strTrim line
    match t.splitOn ":" with
    | idxStr :: rest =>
      if let some idx := idxStr.toNat? then
        symMap := symMap.insert idx (":".intercalate rest)
    | _ => pure ()
  let codeSecOff := findCodeSectionOffset wasmBytes
  let targetFileOff := if isCodeRel then codeSecOff + addr else addr
  let numImportedFuncs := m.numImportedFuncs
  for i in [:m.codes.size] do
    let body := m.codes[i]!
    if body.rawOffset > 0 && targetFileOff >= body.rawOffset && targetFileOff < body.rawOffset + body.rawSize then
      let funcIdx := numImportedFuncs + i
      return symMap.get? funcIdx
  -- Also allow direct function-index lookup
  return symMap.get? addr

/--
Symbolize a single address against `wasmPath` using auto-priority fallback:
1. `.debug_line` via LLVM `llvm-symbolizer`
2. `sourceMappingURL` (or explicit `-f` `.map`) via Pure Lean `WasmSourceMap` + `TreeMap.getEntryLE?`
3. `name` custom section via Pure Lean `Wasm.parseNameSection`
4. `.symbols` file (when `-s symbolmap` + `-f FILE`)
-/
def symbolizeAddress (cfg : Config) (wasmPath : System.FilePath) (addr : Nat)
    (source : SymbolSource := .auto) (extraFile : Option System.FilePath := none)
    (addrType : String := "file") : IO String := do
  let rawBytes ← IO.FS.readBinFile wasmPath
  let m ← match Wasm.parseModule rawBytes with
    | .ok mod => pure mod
    | .error e => throw (IO.userError s!"emsymbolizer: failed to parse '{wasmPath}': {e}")
  let isCodeRel := addrType == "code"
  let codeSecOff := findCodeSectionOffset rawBytes
  let codeRelAddr := if isCodeRel then addr else (if addr >= codeSecOff then addr - codeSecOff else addr)
  let fileRelAddr := if isCodeRel then codeSecOff + addr else addr

  let hasDwarf := m.customSections.any fun cs => cs.name == ".debug_line"
  let smUrl? := Wasm.parseSourceMappingURL m

  let tryDwarf : IO (Option String) := do
    if !hasDwarf && source != .dwarf then return none
    -- Upstream tools/emsymbolizer.py passes file-relative offset to llvm-symbolizer (falling back to code-relative if needed)
    for candAddr in #[fileRelAddr, codeRelAddr] do
      let hexAddr := s!"0x{Nat.toDigits 16 candAddr |> String.ofList}"
      let res ← runProcess cfg (cfg.llvmTool "llvm-symbolizer")
        #["-e", wasmPath.toString, "--inlines", hexAddr]
      if res.exitCode == 0 then
        let out := strTrim res.stdout
        if !out.isEmpty && !out.startsWith "??" then return some out
    return none

  let trySourceMap : IO (Option String) := do
    let mapPath? : Option System.FilePath ←
      match extraFile with
      | some f => pure (some f)
      | none =>
        match smUrl? with
        | some url =>
          let cand := System.FilePath.mk (pathDirname wasmPath.toString) / url
          if ← isRegularFile cand then pure (some cand)
          else if ← isRegularFile url then pure (some (System.FilePath.mk url))
          else pure none
        | none =>
          let cand := System.FilePath.mk (wasmPath.toString ++ ".map")
          if ← isRegularFile cand then pure (some cand) else pure none
    match mapPath? with
    | none => return none
    | some mp =>
      let txt ← IO.FS.readFile mp
      match parseSourceMapJson txt with
      | .ok psm =>
        match psm.lookup fileRelAddr with
        | some entry =>
          let fnName := (symbolizeViaNameSection rawBytes m fileRelAddr false).getD "??"
          return some s!"{fnName}\n{entry.file}:{entry.line}:{entry.column}"
        | none => return none
      | .error e =>
        throw (IO.userError s!"failed to parse source map '{mp}': {e}")

  let tryNames : IO (Option String) :=
    return (symbolizeViaNameSection rawBytes m addr isCodeRel).map fun nm => s!"{nm}\n??:0:0"

  match source with
  | .dwarf => return (← tryDwarf).getD "??\n??:0:0"
  | .sourcemap => return (← trySourceMap).getD "??\n??:0:0"
  | .names | .symtab => return (← tryNames).getD "??\n??:0:0"
  | .symbolmap =>
    match extraFile with
    | some sf => return ((← symbolizeViaSymbolMap sf rawBytes m addr isCodeRel).map (· ++ "\n??:0:0")).getD "??\n??:0:0"
    | none => return "??\n??:0:0"
  | .auto =>
    if let some r ← tryDwarf then return r
    if let some r ← trySourceMap then return r
    if let some r ← tryNames then return r
    return "??\n??:0:0"

/-- CLI entrypoint for `emsymbolizer` (`tools/emsymbolizer.py`). -/
def runEmSymbolizer (cfg : Config) (args : Array String) : IO UInt32 := do
  if args.isEmpty || args.contains "-h" || args.contains "--help" then
    IO.println "usage: emsymbolizer [-s {dwarf,sourcemap,names,symtab,symbolmap}] [-f FILE] [-t {code,file}] WASM ADDRESS..."
    return 0

  let mut source : SymbolSource := .auto
  let mut extraFile : Option System.FilePath := none
  let mut addrType := "file"
  let mut positional : Array String := #[]
  let mut i := 0
  while i < args.size do
    let a := args[i]!
    if (a == "-s" || a == "--source") && i + 1 < args.size then
      source := match args[i + 1]! with
        | "dwarf" => .dwarf
        | "sourcemap" => .sourcemap
        | "names" => .names
        | "symtab" => .symtab
        | "symbolmap" => .symbolmap
        | _ => .auto
      i := i + 2
    else if (a == "-f" || a == "--file") && i + 1 < args.size then
      extraFile := some (System.FilePath.mk args[i + 1]!)
      i := i + 2
    else if (a == "-t" || a == "--addrtype") && i + 1 < args.size then
      addrType := args[i + 1]!
      i := i + 2
    else if a == "-v" || a == "--verbose" then
      i := i + 1
    else if !a.startsWith "-" then
      positional := positional.push a
      i := i + 1
    else
      i := i + 1

  if positional.size < 2 then
    IO.eprintln "emsymbolizer: error: expected WASM file and at least one ADDRESS"
    return 1

  let wasmPath := System.FilePath.mk positional[0]!
  for j in [1:positional.size] do
    let addrStr := positional[j]!
    match parseAddress addrStr with
    | some addr =>
      try
        let res ← symbolizeAddress cfg wasmPath addr source extraFile addrType
        IO.println res
      catch e =>
        IO.eprintln s!"emsymbolizer: error: {e}"
        return 1
    | none =>
      IO.eprintln s!"emsymbolizer: error: invalid address '{addrStr}'"
      return 1
  return 0

end LeanEmscripten.Tools
