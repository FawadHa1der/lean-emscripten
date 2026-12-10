import Std.Data.HashMap
import LeanEmscripten.Utils
import LeanEmscripten.Version

namespace LeanEmscripten

/--
Resolved Emscripten toolchain configuration (mirrors `tools/config.py`).
Discovers `.emscripten` config, `EM_*` environment overrides, LLVM/Clang, Binaryen, Node.js,
and the Emscripten runtime root (`src/`, `system/`, `html/`, `cmake/`, `dist/`).
-/
structure Config where
  emscriptenRoot : System.FilePath
  llvmRoot : System.FilePath
  binaryenRoot : System.FilePath
  nodeJs : Array String
  cacheDir : System.FilePath
  portsDir : System.FilePath
  frozenCache : Bool := false
  compilerWrapper : Option String := none
  closureCompiler : Option (Array String) := none
  llvmAddVersion : Option String := none
  clangAddVersion : Option String := none
  configFile : Option System.FilePath := none
  debug : Bool := false
  verbose : Bool := false
  skipSubprocs : Bool := false
  deriving Repr, Inhabited

/-- Strip single or double quotes around a simple Python string literal in `.emscripten`. -/
private def unquotePyStr (s : String) : String :=
  let t := strTrim s
  if t.length >= 2 && ((t.startsWith "'" && t.endsWith "'") || (t.startsWith "\"" && t.endsWith "\"")) then
    strDropEnd (strDrop t 1) 1
  else
    t

/-- Parse a Python list-of-strings or single string assignment value from `.emscripten`. -/
private def parsePyStrOrList (raw : String) (cfgDir : String) : Array String :=
  let t := (strTrim raw).replace "$CFGDIR" cfgDir
  if t.startsWith "[" && t.endsWith "]" then
    let inner := strDropEnd (strDrop t 1) 1
    let parts := inner.splitOn ","
    parts.toArray.filterMap fun p =>
      let u := unquotePyStr p
      if u.isEmpty then none else some u
  else
    let u := unquotePyStr t
    if u.isEmpty then #[] else #[u]

/--
Parse a `.emscripten` configuration file (pure Lean, zero Python `exec()`).
Handles `KEY = 'value'`, `KEY = ['a', 'b']`, `KEY = True/False`, `$CFGDIR`, and `#` comments.
-/
def parseEmscriptenConfigFile (path : System.FilePath) : IO (Std.HashMap String String) := do
  let content ← IO.FS.readFile path
  let cfgDir := pathDirname path.toString
  let mut map : Std.HashMap String String := {}
  for line in content.splitOn "\n" do
    let trimmed := strTrim line
    if trimmed.isEmpty || trimmed.startsWith "#" then
      continue
    let parts := trimmed.splitOn "="
    if parts.length >= 2 then
      let key := strTrim parts.head!
      let valRaw := "=".intercalate parts.tail!
      let valClean := strTrim (valRaw.splitOn " #").head!
      let valExpanded := valClean.replace "$CFGDIR" cfgDir
      if !key.isEmpty && key.all (fun c => c.isAlphanum || c == '_') then
        map := map.insert key valExpanded
  return map

/-- Search for `.emscripten` config file in exact upstream priority order, plus standalone install prefix. -/
def findConfigFile (explicitPath : Option String := none) : IO (Option System.FilePath) := do
  if let some p := explicitPath then
    let fp := System.FilePath.mk p
    if ← isRegularFile fp then return some (← abspath fp)
  if let some envCfg ← IO.getEnv "EM_CONFIG" then
    if !envCfg.isEmpty && !envCfg.contains '\n' then
      let fp := System.FilePath.mk envCfg
      if ← isRegularFile fp then return some (← abspath fp)
  if let some emRoot ← IO.getEnv "EMSCRIPTEN_ROOT" then
    let c1 := System.FilePath.mk emRoot / ".emscripten"
    if ← isRegularFile c1 then return some (← abspath c1)
    let c2 := (System.FilePath.mk emRoot / ".." / ".." / ".emscripten").normalize
    if ← isRegularFile c2 then return some (← abspath c2)
  if let some app ← try some <$> IO.appPath catch _ => pure none then
    if let some exeDir := app.parent then
      if let some prefixDir := exeDir.parent then
        let cDist := prefixDir / ".emscripten"
        if ← isRegularFile cDist then return some (← abspath cDist)
  if let some emsdk ← IO.getEnv "EMSDK" then
    let c3 := System.FilePath.mk emsdk / ".emscripten"
    if ← isRegularFile c3 then return some (← abspath c3)
  if let some home ← IO.getEnv "HOME" then
    let c4 := System.FilePath.mk home / ".emsdk" / ".emscripten"
    if ← isRegularFile c4 then return some (← abspath c4)
    let c5 := System.FilePath.mk home / ".emscripten"
    if ← isRegularFile c5 then return some (← abspath c5)
  return none

/-- Resolve `EMSCRIPTEN_ROOT` (directory containing `src/`, `system/`, `html/`), preferring
explicit env/config, then standalone `<prefix>/share/emscripten`, then `emsdk` fallback. -/
private def resolveEmscriptenRoot (cfgMap : Std.HashMap String String) (cfgDir : String) : IO System.FilePath := do
  if let some envRoot ← IO.getEnv "EMSCRIPTEN_ROOT" then
    if !envRoot.isEmpty && (← (System.FilePath.mk envRoot / "src").pathExists) then
      return System.FilePath.mk envRoot
  if let some v := cfgMap.get? "EMSCRIPTEN_ROOT" then
    let p := unquotePyStr (v.replace "$CFGDIR" cfgDir)
    if !p.isEmpty && (← (System.FilePath.mk p / "src").pathExists) then
      return System.FilePath.mk p
  -- Standalone distribution discovery relative to executable (`<prefix>/bin/lean-emscripten` -> `<prefix>/share/emscripten`)
  if let some app ← try some <$> IO.appPath catch _ => pure none then
    if let some exeDir := app.parent then
      let mut candidates : Array System.FilePath := #[]
      if let some prefixDir := exeDir.parent then
        candidates := candidates.push (prefixDir / "share" / "emscripten")
        candidates := candidates.push (prefixDir / "share" / "lean-emscripten")
        if let some p2 := prefixDir.parent then
          if let some repoRoot := p2.parent then
            candidates := candidates.push (repoRoot / "share" / "emscripten")
      for cand in candidates do
        if ← (cand / "src").pathExists then
          return cand
  if let some emsdk ← IO.getEnv "EMSDK" then
    if !emsdk.isEmpty then
      let p := System.FilePath.mk emsdk / "upstream" / "emscripten"
      if ← (p / "src").pathExists then return p
  if let some home ← IO.getEnv "HOME" then
    if !home.isEmpty then
      let p := System.FilePath.mk home / ".emsdk" / "upstream" / "emscripten"
      if ← (p / "src").pathExists then return p
  -- Fallback to cwd
  IO.currentDir

/-- Load full `Config` with exact upstream env-override precedence. -/
def Config.load (explicitConfig : Option String := none) : IO Config := do
  let cfgFileOpt ← findConfigFile explicitConfig
  let cfgMap ← match cfgFileOpt with
    | some p => parseEmscriptenConfigFile p
    | none => pure {}
  let cfgDir := match cfgFileOpt with
    | some p => pathDirname p.toString
    | none => ""

  let emRoot ← resolveEmscriptenRoot cfgMap cfgDir

  -- LLVM_ROOT
  let llvmRoot : System.FilePath ← do
    if let some e ← IO.getEnv "EM_LLVM_ROOT" then
      if !e.isEmpty then pure (System.FilePath.mk e)
      else if let some p ← findInPath "clang" then pure (System.FilePath.mk (pathDirname p.toString))
      else pure (System.FilePath.mk "/usr/bin")
    else if let some v := cfgMap.get? "LLVM_ROOT" then
      pure (System.FilePath.mk (unquotePyStr (v.replace "$CFGDIR" cfgDir)))
    else if ← (emRoot / ".." / "bin" / ("clang" ++ exeSuffix)).pathExists then
      pure (emRoot / ".." / "bin").normalize
    else if let some p ← findInPath "clang" then
      pure (System.FilePath.mk (pathDirname p.toString))
    else
      pure (System.FilePath.mk "/usr/bin")

  -- BINARYEN_ROOT
  let binaryenRoot : System.FilePath ← do
    if let some e ← IO.getEnv "EM_BINARYEN_ROOT" then
      pure (System.FilePath.mk e)
    else if let some v := cfgMap.get? "BINARYEN_ROOT" then
      pure (System.FilePath.mk (unquotePyStr (v.replace "$CFGDIR" cfgDir)))
    else if ← (emRoot / ".." / "bin" / "wasm-opt").pathExists then
      pure (emRoot / "..").normalize
    else if let some p ← findInPath "wasm-opt" then
      pure (System.FilePath.mk (pathDirname (pathDirname p.toString)))
    else
      pure (System.FilePath.mk "/usr")

  -- NODE_JS
  let nodeJs : Array String ← do
    if let some e ← IO.getEnv "EM_NODE_JS" then
      pure #[e]
    else if let some e ← IO.getEnv "EMSDK_NODE" then
      pure #[e]
    else if let some v := cfgMap.get? "NODE_JS" then
      let arr := parsePyStrOrList v cfgDir
      if !arr.isEmpty then pure arr else pure #["node"]
    else if let some p ← findInPath "node" then
      pure #[p.toString]
    else
      pure #["node"]

  -- CACHE
  let cacheDir : System.FilePath ← do
    if let some e ← IO.getEnv "EM_CACHE" then
      if !e.isEmpty then pure (System.FilePath.mk e)
      else pure (emRoot / "cache")
    else if let some v := cfgMap.get? "CACHE" then
      pure (System.FilePath.mk (unquotePyStr (v.replace "$CFGDIR" cfgDir)))
    else
      pure (emRoot / "cache")

  -- PORTS
  let portsDir : System.FilePath ← do
    if let some e ← IO.getEnv "EM_PORTS" then
      pure (System.FilePath.mk e)
    else if let some v := cfgMap.get? "PORTS" then
      pure (System.FilePath.mk (unquotePyStr (v.replace "$CFGDIR" cfgDir)))
    else
      pure (cacheDir / "ports")

  let frozenCache : Bool ← do
    if let some e ← IO.getEnv "EM_FROZEN_CACHE" then
      pure (e == "1" || e.toLower == "true")
    else if let some v := cfgMap.get? "FROZEN_CACHE" then
      pure (v == "True" || v == "1" || v.toLower == "true")
    else
      pure false

  let compilerWrapper : Option String ← do
    if let some e ← IO.getEnv "EM_COMPILER_WRAPPER" then
      pure (if e.isEmpty then none else some e)
    else if let some v := cfgMap.get? "COMPILER_WRAPPER" then
      let u := unquotePyStr v
      pure (if u.isEmpty then none else some u)
    else
      pure none

  let closureCompiler : Option (Array String) ← do
    if let some e ← IO.getEnv "EM_CLOSURE_COMPILER" then
      pure (if e.isEmpty then none else some #[e])
    else if let some v := cfgMap.get? "CLOSURE_COMPILER" then
      let arr := parsePyStrOrList v cfgDir
      pure (if arr.isEmpty then none else some arr)
    else
      pure none

  let debugEnv := (← IO.getEnv "EMCC_DEBUG").getD ""
  let verboseEnv := (← IO.getEnv "EMCC_VERBOSE").getD ""

  return {
    emscriptenRoot := emRoot.normalize
    llvmRoot := llvmRoot.normalize
    binaryenRoot := binaryenRoot.normalize
    nodeJs := nodeJs
    cacheDir := cacheDir.normalize
    portsDir := portsDir.normalize
    frozenCache := frozenCache
    compilerWrapper := compilerWrapper
    closureCompiler := closureCompiler
    llvmAddVersion := cfgMap.get? "LLVM_ADD_VERSION" |>.map unquotePyStr
    clangAddVersion := cfgMap.get? "CLANG_ADD_VERSION" |>.map unquotePyStr
    configFile := cfgFileOpt
    debug := debugEnv != "" && debugEnv != "0"
    verbose := verboseEnv != "" && verboseEnv != "0"
    skipSubprocs := false
  }

/-- Resolve a path relative to `emscriptenRoot`. -/
def Config.pathFromRoot (cfg : Config) (rel : String) : System.FilePath :=
  cfg.emscriptenRoot / rel

/-- Resolve an LLVM tool path inside `llvmRoot`. -/
def Config.llvmTool (cfg : Config) (name : String) : String :=
  let suffix := match cfg.llvmAddVersion with
    | some v => if v.isEmpty then "" else "-" ++ v
    | none => ""
  (cfg.llvmRoot / (name ++ suffix ++ exeSuffix)).toString

/-- Resolve `clang` / `clang++` inside `llvmRoot`. -/
def Config.clangTool (cfg : Config) (cxx : Bool := false) : String :=
  let base := if cxx then "clang++" else "clang"
  let suffix := match cfg.clangAddVersion with
    | some v => if v.isEmpty then "" else "-" ++ v
    | none => ""
  (cfg.llvmRoot / (base ++ suffix ++ exeSuffix)).toString

/-- Resolve a Binaryen tool path inside `binaryenRoot/bin`. -/
def Config.binaryenTool (cfg : Config) (name : String) : String :=
  (cfg.binaryenRoot / "bin" / (name ++ exeSuffix)).toString

/-- Lookup a named config key (for `em-config VAR_NAME`). -/
def Config.getConfigVar (cfg : Config) (key : String) : Option String :=
  match key with
  | "EMSCRIPTEN_ROOT" => some cfg.emscriptenRoot.toString
  | "LLVM_ROOT" => some cfg.llvmRoot.toString
  | "BINARYEN_ROOT" => some cfg.binaryenRoot.toString
  | "NODE_JS" => some (cfg.nodeJs[0]?.getD "node")
  | "CACHE" => some cfg.cacheDir.toString
  | "PORTS" => some cfg.portsDir.toString
  | "FROZEN_CACHE" => some (if cfg.frozenCache then "True" else "False")
  | "COMPILER_WRAPPER" => some (cfg.compilerWrapper.getD "")
  | "CLOSURE_COMPILER" => some (cfg.closureCompiler.map (fun a => " ".intercalate a.toList) |>.getD "")
  | "LLVM_ADD_VERSION" => some (cfg.llvmAddVersion.getD "")
  | "CLANG_ADD_VERSION" => some (cfg.clangAddVersion.getD "")
  | _ => none

/-- Read and unquote `emscripten-version.txt` inside `emRoot` (e.g. `"7.0.3"` → `"7.0.3"`). -/
def readEmscriptenAssetsVersion (emRoot : System.FilePath) : IO (Option String) := do
  let p := emRoot / "emscripten-version.txt"
  if !(← isRegularFile p) then
    return none
  let raw ← IO.FS.readFile p
  let cleaned := unquotePyStr (strTrim raw)
  return if cleaned.isEmpty then none else some cleaned

/--
Pure version-verification policy for Emscripten runtime assets (`emscripten-version.txt`):
- Exact match (`some expected`) succeeds with no warning (`.ok none`).
- Missing (`none`) or mismatched (`some v`, `v ≠ expected`) fails closed (`.error`) when
  `allowMismatch = false`, and succeeds with an explicit warning (`.ok (some msg)`) when
  `allowMismatch = true`.
-/
def checkAssetsVersionDecision (emRoot : System.FilePath) (found : Option String)
    (expected : String) (allowMismatch : Bool) : Except String (Option String) :=
  match found with
  | some ver =>
    if ver == expected then
      .ok none
    else
      let msg :=
        s!"Emscripten runtime assets version mismatch at '{emRoot}': found '{ver}', " ++
        s!"expected '{expected}' (set EMCC_IGNORE_VERSION_MISMATCH=1 to override)"
      if allowMismatch then .ok (some msg) else .error msg
  | none =>
    let msg :=
      s!"missing '{emRoot / "emscripten-version.txt"}': cannot verify Emscripten " ++
      s!"'{expected}' runtime assets (set EMCC_IGNORE_VERSION_MISMATCH=1 to override)"
    if allowMismatch then .ok (some msg) else .error msg

/--
Verify that the runtime assets at `cfg.emscriptenRoot` match the Emscripten version implemented
by `lean-emscripten` (`emscriptenVersion`, e.g. `7.0.3`). Fails closed on missing or mismatched
versions unless `EMCC_IGNORE_VERSION_MISMATCH=1` is set (in which case a warning is emitted).
-/
def Config.checkEmscriptenAssetsVersion (cfg : Config) : IO Unit := do
  let ignoreEnv := (← IO.getEnv "EMCC_IGNORE_VERSION_MISMATCH").getD ""
  let allowMismatch := ignoreEnv == "1" || ignoreEnv.toLower == "true"
  let found ← readEmscriptenAssetsVersion cfg.emscriptenRoot
  match checkAssetsVersionDecision cfg.emscriptenRoot found emscriptenVersion allowMismatch with
  | .ok none => pure ()
  | .ok (some warnMsg) => IO.eprintln s!"emcc: warning: {warnMsg}"
  | .error errMsg => throw (IO.userError errMsg)

/-- Generate a starter `.emscripten` configuration file (for `--generate-config`). -/
def Config.generateTemplate (cfg : Config) : String :=
  s!"# Emscripten configuration generated by lean-emscripten {emscriptenVersion}\n" ++
  s!"NODE_JS = '{cfg.nodeJs[0]?.getD "node"}'\n" ++
  s!"LLVM_ROOT = '{cfg.llvmRoot}'\n" ++
  s!"BINARYEN_ROOT = '{cfg.binaryenRoot}'\n" ++
  s!"EMSCRIPTEN_ROOT = '{cfg.emscriptenRoot}'\n"

end LeanEmscripten
