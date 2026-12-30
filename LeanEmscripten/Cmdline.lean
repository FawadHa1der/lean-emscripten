import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Diagnostics
import LeanEmscripten.Config
import LeanEmscripten.Settings
import LeanEmscripten.FeatureMatrix

namespace LeanEmscripten

/-- Output format produced by `emcc`/`em++`. -/
inductive OFormat where
  | object
  | wasm
  | js
  | mjs
  | html
  | bare
  deriving BEq, Repr, Inhabited

def OFormat.fromString? : String → Option OFormat
  | "object" => some .object
  | "wasm"   => some .wasm
  | "js"     => some .js
  | "mjs"    => some .mjs
  | "html"   => some .html
  | "bare"   => some .bare
  | _        => none

def OFormat.toString : OFormat → String
  | .object => "object"
  | .wasm   => "wasm"
  | .js     => "js"
  | .mjs    => "mjs"
  | .html   => "html"
  | .bare   => "bare"

instance : ToString OFormat := ⟨OFormat.toString⟩

def simdIntelFeatureTower : Array String := #[
  "-msse", "-msse2", "-msse3", "-mssse3", "-msse4.1", "-msse4.2",
  "-msse4", "-mavx", "-mavx2", "-mfma"
]

def simdNeonFlags : Array String := #["-mfpu=neon"]

/-- Argument arity of a CLI flag (single source of truth for `Cmdline` and `Driver.Emcc`). -/
inductive FlagArity where
  | zero
  | one
  | optEq
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Complete canonical list of 2-argument Clang / LLVM flags whose next token is always a flag value, never a positional file. -/
def clangTwoArgFlags : List String := [
  "-MT", "-MF", "-MJ", "-MQ", "-D", "-U", "-o", "-x",
  "-Xpreprocessor", "-include", "-imacros", "-idirafter",
  "-iprefix", "-iwithprefix", "-iwithprefixbefore",
  "-isysroot", "-imultilib", "-A", "-isystem", "-iquote",
  "-install_name", "-compatibility_version", "-mllvm",
  "-current_version", "-I", "-L", "-include-pch", "-u",
  "-undefined", "-target", "-Xlinker", "-Xclang", "-z",
  "--param", "-arch", "-F", "-framework", "-iframework",
  "-isystem-after", "-fmodule-file", "-serialize-diagnostics",
  "-dependency-file", "-dependency-dot", "-working-directory",
  "-b", "-B", "-iquote", "-ivfsoverlay"
]

/-- Pure constructive lookup of a Clang/driver flag's argument arity. -/
def lookupFlagArity (flag : String) : FlagArity :=
  if clangTwoArgFlags.contains flag then .one else .zero

def clangFlagsWithArgs : Std.HashSet String :=
  Std.HashSet.ofList clangTwoArgFlags

def legacyCliFlags : Std.HashSet String :=
  Std.HashSet.ofList [
    "--separate-asm", "--jcache", "--proxy-to-worker",
    "--default-obj-ext", "--embind-emit-tsd", "--remove-duplicates",
    "--no-heap-copy"
  ]

def legacyCliFlagsWithArg : Std.HashSet String :=
  Std.HashSet.ofList [
    "--js-opts", "--llvm-opts", "--llvm-lto", "--memory-init-file"
  ]

/-- Parsed command-line options (mirrors `tools/cmdline.py:EmccOptions`). -/
structure EmccOptions where
  check                  : Bool := false
  clearCache             : Bool := false
  clearPorts             : Bool := false
  cpuProfiler            : Bool := false
  dashE                  : Bool := false
  dashM                  : Bool := false
  dashS                  : Bool := false
  dashC                  : Bool := false
  dylibs                 : Array String := #[]
  embedFiles             : Array String := #[]
  emitSymbolMap          : Bool := false
  emitTsd                : String := ""
  emrun                  : Bool := false
  excludeFiles           : Array String := #[]
  executable             : Bool := false
  externPostJs           : Array String := #[]
  externPreJs            : Array String := #[]
  fastMath               : Bool := false
  ignoreDynamicLinking   : Bool := false
  inputFiles             : Array String := #[]
  inputLanguage          : Option String := none
  jsTransform            : Option String := none
  libDirs                : Array String := #[]
  lto                    : Option String := none
  memoryProfiler         : Bool := false
  noEntry                : Bool := false
  noMinify               : Bool := false
  nodefaultlibs          : Bool := false
  openmp                 : Bool := false
  nolibc                 : Bool := false
  nostartfiles           : Bool := false
  nostdlib               : Bool := false
  nostdlibxx             : Bool := false
  oformat                : Option OFormat := none
  outputEol              : String := "\n"
  outputFile             : Option String := none
  postJs                 : Array String := #[]
  postLink               : Bool := false
  preJs                  : Array String := #[]
  preloadFiles           : Array String := #[]
  profile                : Bool := false
  relocatable            : Bool := false
  reproduce              : Option String := none
  requestedDebug         : Option String := none
  sanitize               : Std.HashSet String := {}
  sanitizeMinimalRuntime : Bool := false
  showPorts              : Bool := false
  sArgs                  : Array String := #[]
  saveTemps              : Bool := false
  shared                 : Bool := false
  shellHtml              : Option String := none
  sourceMapBase          : String := ""
  syntaxOnly             : Bool := false
  target                 : String := ""
  useClosureCompiler     : Option Nat := none
  closureArgs            : Array String := #[]
  usePorts               : Array String := #[]
  usePreloadCache        : Bool := false
  usePreloadPlugins      : Bool := false
  validAbspaths          : Array String := #[]
  jsEvalMode             : String := "lean"
  deriving Inhabited

/-- Check whether `s` is a valid uppercase identifier for `-sOPT[=VAL]`. -/
private def isUpperIdent (s : String) : Bool :=
  !s.isEmpty &&
  (match s.toList with
   | c :: rest =>
     (c.isUpper || c == '_') && rest.all fun ch => ch.isUpper || ch.isDigit || ch == '_'
   | [] => false)

/-- Determine whether `-s` token(s) represent an Emscripten `-sKEY[=VAL]` setting vs linker `-s`. -/
def isDashSForEmcc (arg : String) (nextArg : Option String) : Bool :=
  if arg == "-s" then
    match nextArg with
    | some nxt =>
      let key := (nxt.splitOn "=").headD ""
      isUpperIdent key
    | none => false
  else if arg.startsWith "-s" && arg.length > 2 then
    let rest := strDrop arg 2
    let key := (rest.splitOn "=").headD ""
    isUpperIdent key
  else
    false

/-- Normalize two-argument forms (`-l foo` -> `-lfoo`, `--js-library foo` -> `--js-library=foo`, etc.). -/
def normalizeArgs (args : Array String) : Array String := Id.run do
  let joinConcat : Std.HashSet String := Std.HashSet.ofList ["-l", "-L", "-I", "-z", "-o", "-x", "-u"]
  let mut out : Array String := Array.mkEmpty args.size
  let mut i := 0
  while h : i < args.size do
    let arg := args[i]
    if h2 : i + 1 < args.size then
      let nxt := args[i + 1]
      if arg == "-Xlinker" || arg == "-Xclang" || arg == "-Xpreprocessor" || arg == "-mllvm" then
        out := out.push arg
        out := out.push nxt
        i := i + 2
      else if joinConcat.contains arg then
        out := out.push (arg ++ nxt)
        i := i + 2
      else if arg == "--js-library" then
        out := out.push ("--js-library=" ++ nxt)
        i := i + 2
      else
        out := out.push arg
        i := i + 1
    else
      out := out.push arg
      i := i + 1
  return out

/-- Strip optional outer matching quotes from a string value. -/
private def parseStringValue (text : String) : String :=
  let t := strTrim text
  if t.length >= 2 && ((t.startsWith "'" && t.endsWith "'") || (t.startsWith "\"" && t.endsWith "\"")) then
    strDropEnd (strDrop t 1) 1
  else
    t

/-- Parse a relaxed comma-separated Emscripten list (`foo,bar`, `[foo, 'bar']`, `["_main","_add"]`). -/
def parseStringList (text : String) : Except String (Array String) := Id.run do
  let mut t := strTrim text
  if t.startsWith "[" && t.endsWith "]" then
    t := strTrim (strDropEnd (strDrop t 1) 1)
  if t.isEmpty then
    return .ok #[]
  let cs := t.toList.toArray
  let mut items : Array String := #[]
  let mut cur : Array Char := #[]
  let mut quote : Option Char := none
  let mut i := 0
  while h : i < cs.size do
    let c := cs[i]
    match quote with
    | some q =>
      if c == '\\' then
        if h2 : i + 1 < cs.size then
          cur := cur.push cs[i + 1]
          i := i + 2
        else
          cur := cur.push c
          i := i + 1
      else if c == q then
        quote := none
        i := i + 1
      else
        cur := cur.push c
        i := i + 1
    | none =>
      if c == '\'' || c == '"' then
        quote := some c
        i := i + 1
      else if c == ',' then
        let item := strTrim (String.ofList cur.toList)
        if item.isEmpty then
          return .error s!"empty entry in list setting: '{text}'"
        items := items.push item
        cur := #[]
        i := i + 1
      else
        cur := cur.push c
        i := i + 1
  if quote.isSome then
    return .error s!"unclosed quote in list setting: '{text}'"
  let last := strTrim (String.ofList cur.toList)
  if !last.isEmpty then
    items := items.push last
  return .ok items

/-- Parse a line-oriented `@symbol_list` file (stripping full-line and inline `#` comments). -/
def parseSymbolListFile (content : String) : Array String := Id.run do
  let mut out : Array String := #[]
  for line in content.splitOn "\n" do
    let noComment := (line.splitOn "#").headD ""
    let t := strTrim noComment
    if !t.isEmpty then
      out := out.push t
  return out

/-- Parse a `-sKEY=VALUE` value string given expected type tag (`bool`/`int`/`float`/`str`/`list`). -/
def parseSettingValue (text : String) (expectedType : Option String) : Except String SettingValue :=
  let t := strTrim text
  if expectedType == some "list" || t.startsWith "[" then
    match Lean.Json.parse t with
    | .ok (.arr arr) =>
      let strs := arr.map fun j => match j with | .str s => s | other => other.compress
      .ok (.list strs)
    | .ok (.str s) => .ok (.list (if s.isEmpty then #[] else #[s]))
    | _ =>
      match parseStringList t with
      | .ok items => .ok (.list items)
      | .error e => .error e
  else if expectedType == some "float" then
    match parseFloat? t with
    | some f => .ok (.float f)
    | none => .error s!"invalid float setting value: '{t}'"
  else
    match parseIntAuto t with
    | some i => .ok (.int i)
    | none => .ok (.str (parseStringValue t))

/-- Normalize `NO_FOO=0/1` into `FOO=1/0` (mirrors `cmdline.py:normalize_boolean_setting`). -/
def normalizeBooleanSetting (name value : String) : String × String :=
  if name.startsWith "NO_" && (value == "0" || value == "1") then
    (strDrop name 3, if value == "1" then "0" else "1")
  else
    (name, value)

/-- Parse `-s` assignments collected during arg scanning into `(key, rawValue)` pairs. -/
def parseSArgs (sArgs : Array String) : Array (String × String) := Id.run do
  let mut out : Array (String × String) := Array.mkEmpty sArgs.size
  for sArg in sArgs do
    let (rawKey, rawVal) :=
      match sArg.splitOn "=" with
      | [] => ("", "1")
      | [k] => (strTrim k, "1")
      | k :: rest => (strTrim k, "=".intercalate rest)
    -- MIN_*_VERSION < 0 -> 0x7FFFFFFF
    let val1 :=
      if rawKey.startsWith "MIN_" && rawKey.endsWith "_VERSION" then
        match parseIntAuto rawVal with
        | some i => if i < 0 then "0x7FFFFFFF" else rawVal
        | none => rawVal
      else
        rawVal
    let (key, val2) := normalizeBooleanSetting rawKey val1
    out := out.push (key, val2)
  return out

/-- Pure helper negating `-pthread` (`-no-pthread`, `-mno-pthread`, or `-sUSE_PTHREADS=0`, upstream `#27723`):
    disables `PTHREADS` and clears `SHARED_MEMORY` unless the user explicitly configured
    `SHARED_MEMORY` or enabled `WASM_WORKERS`. Directly proved in `Proofs/DriverAndAbi.lean`. -/
def applyPthreadNegation (st : SettingsManager) : SettingsManager :=
  let st1 := st.setRaw "PTHREADS" (.bool false)
  if st1.userSettings.contains "SHARED_MEMORY" || st1.getBool "WASM_WORKERS" then
    st1
  else
    st1.setRaw "SHARED_MEMORY" (.bool false)

/-- Strip forwarded `-pthread` flags from `newArgs` when `-no-pthread` / `-mno-pthread` / `-sUSE_PTHREADS=0`
    disables pthreads, preventing stale `-pthread` flags from reaching Clang. -/
def stripPthreadArgs (args : Array String) : Array String :=
  args.filter (· != "-pthread")

/-- Apply parsed user `-s` settings onto `SettingsManager` with full upstream validation & side effects. -/
def applyUserSettings (s : SettingsManager) (diag : DiagnosticsState) (pairs : Array (String × String))
    (warnDeprecated : Bool := true) : IO SettingsManager := do
  -- Snapshot ALL_INCOMING_MODULE_JS_API before user edits
  let allIncoming := dedupPreserveOrder (s.getList "INCOMING_MODULE_JS_API" ++ s.getList "EXTRA_INCOMING_JS_API")
  let mut st := s.setRaw "ALL_INCOMING_MODULE_JS_API" (.list allIncoming)

  -- Apply STRICT first so legacy checks work regardless of flag ordering
  for (key, val) in pairs do
    if key == "STRICT" then
      st := { st with userSettings := st.userSettings.insert key val }
      let parsed ← match parseSettingValue val (some "bool") with
        | .ok v => pure v
        | .error e => exitWithError e diag.toolName diag.colorEnabled
      st ← st.set diag key parsed (fromUser := true)

  for (userKey, rawVal) in pairs do
    if userKey == "STRICT" then continue
    if st.internalKeys.contains userKey then
      exitWithError s!"'{userKey}' is an internal setting and cannot be set from command line" diag.toolName diag.colorEnabled

    st := { st with userSettings := st.userSettings.insert userKey rawVal }

    -- Deprecated warnings
    if warnDeprecated then
      if let some reason := deprecatedSettings.get? userKey then
        diag.warn "deprecated" s!"{userKey} is deprecated: {reason}"
      let kv := s!"{userKey}={rawVal}"
      if let some reason := deprecatedSettings.get? kv then
        diag.warn "deprecated" s!"{kv} is deprecated: {reason}"

    -- Experimental warnings
    if let some reason := experimentalSettings.get? userKey then
      if rawVal != "0" then
        diag.warn "experimental" reason

    let lookupKey := st.canonicalName userKey
    let expectedType := st.types.get? lookupKey
    let expanded :=
      if memSizeSettings.contains userKey || memSizeSettings.contains lookupKey then
        expandByteSizeSuffixes rawVal
      else
        rawVal

    let parsedVal ←
      if expanded.startsWith "@" && expanded.length > 1 then
        let filePath := strDrop expanded 1
        let fileText ← IO.FS.readFile filePath
        let trimmed := strTrim fileText
        if expectedType == some "list" && !trimmed.startsWith "[" then
          pure (.list (parseSymbolListFile trimmed))
        else
          match parseSettingValue trimmed expectedType with
          | .ok v => pure v
          | .error e => exitWithError e diag.toolName diag.colorEnabled
      else
        match parseSettingValue expanded expectedType with
        | .ok v => pure v
        | .error e => exitWithError e diag.toolName diag.colorEnabled

    st ← st.set diag userKey parsedVal (fromUser := true)

    -- Special side effects matching tools/cmdline.py:apply_user_settings
    if userKey == "USE_PTHREADS" then
      if parsedVal.asBool then
        st := st.setRaw "PTHREADS" (.int 1) |>.setRaw "SHARED_MEMORY" (.int 1)
      else
        st := applyPthreadNegation st
    else if lookupKey == "EXPORTED_FUNCTIONS" then
      st := st.setRaw "USER_EXPORTS" (st.get "EXPORTED_FUNCTIONS")
    else if lookupKey == "JSPI" then
      if st.getBool "JSPI" then
        st := st.setRaw "ASYNCIFY" (.int 2)
      else if st.getInt "ASYNCIFY" == 2 then
        st := st.setRaw "ASYNCIFY" (.int 0)
    else if lookupKey == "JSPI_IMPORTS" then
      st := st.setRaw "ASYNCIFY_IMPORTS" (st.get "JSPI_IMPORTS")
    else if lookupKey == "JSPI_EXPORTS" then
      st := st.setRaw "ASYNCIFY_EXPORTS" (st.get "JSPI_EXPORTS")

  return st

/-- Pure helper applying a `--target` / `-target` triple to `SettingsManager` (`wasm64*` -> `MEMORY64=1`, `wasm32*` -> `MEMORY64=0`). -/
def applyTargetTripleSetting (st : SettingsManager) (target : String) : SettingsManager :=
  if target.startsWith "wasm64" then
    st.setRaw "MEMORY64" (.int 1)
  else if target.startsWith "wasm32" then
    st.setRaw "MEMORY64" (.int 0)
  else
    st

/-- Pure helper applying `-shared` to `SettingsManager` (defaults `SIDE_MODULE=1` unless user overrode it). -/
def applySharedFlagSetting (st : SettingsManager) : SettingsManager :=
  st.defaultSetting "SIDE_MODULE" (.int 1)

/-- Output of `parseArguments`: updated config, diagnostics, feature matrix, settings, options, and remaining clang/linker args. -/
structure ParsedCmdline where
  cfg      : Config
  diag     : DiagnosticsState
  fm       : FeatureMatrix
  settings : SettingsManager
  options  : EmccOptions
  newArgs  : Array String
  deriving Inhabited

/--
Complete `emcc`/`em++` argument parser (mirrors `tools/cmdline.py:parse_arguments`).
-/
def parseArguments (cfg : Config) (diag : DiagnosticsState) (fm : FeatureMatrix)
    (settings : SettingsManager) (rawArgs : Array String) : IO ParsedCmdline := do
  let (diag1, afterWarnArgs, warnDeprecated) := diag.captureWarnings rawArgs
  let normArgs := normalizeArgs afterWarnArgs

  let mut curCfg := cfg
  let mut curFm := fm
  let mut st := settings
  let mut opts : EmccOptions := {}
  if let some rep ← IO.getEnv "EMCC_REPRODUCE" then
    if !rep.isEmpty then opts := { opts with reproduce := some rep }

  let mut newArgs : Array String := Array.mkEmpty normArgs.size
  let mut jsDefs : Array (String × String) := #[]

  let mut i := 0
  while h : i < normArgs.size do
    let arg := normArgs[i]
    let nextArg : Option String := normArgs[i + 1]?

    let consumeNext (flagName : String) : IO String := do
      match normArgs[i + 1]? with
      | some v => return v
      | none =>
        exitWithError s!"option '{flagName}' requires an argument" diag1.toolName diag1.colorEnabled

    -- Check -s Emscripten settings first
    if isDashSForEmcc arg nextArg then
      if arg == "-s" then
        let v ← consumeNext "-s"
        opts := { opts with sArgs := opts.sArgs.push v }
        i := i + 2
      else
        opts := { opts with sArgs := opts.sArgs.push (strDrop arg 2) }
        i := i + 1
      continue

    -- Check -jsD custom JS compiler definitions
    if arg.startsWith "-jsD" && arg.length > 4 then
      let body := strDrop arg 4
      let (k, v) :=
        match body.splitOn "=" with
        | [] => ("", "1")
        | [k] => (k, "1")
        | k :: rest => (k, "=".intercalate rest)
      jsDefs := jsDefs.push (k, v)
      i := i + 1
      continue

    -- Optimization flags -O*
    if arg == "-O" then
      st := st.setRaw "OPT_LEVEL" (.int 2) |>.setRaw "SHRINK_LEVEL" (.int 0)
      newArgs := newArgs.push "-O2"
      i := i + 1; continue
    if arg == "-O0" then
      st := st.setRaw "OPT_LEVEL" (.int 0) |>.setRaw "SHRINK_LEVEL" (.int 0)
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-O1" then
      st := st.setRaw "OPT_LEVEL" (.int 1) |>.setRaw "SHRINK_LEVEL" (.int 0)
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-O2" then
      st := st.setRaw "OPT_LEVEL" (.int 2) |>.setRaw "SHRINK_LEVEL" (.int 0)
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-O3" then
      st := st.setRaw "OPT_LEVEL" (.int 3) |>.setRaw "SHRINK_LEVEL" (.int 0)
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-Os" then
      st := st.setRaw "OPT_LEVEL" (.int 2) |>.setRaw "SHRINK_LEVEL" (.int 1)
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-Oz" then
      st := st.setRaw "OPT_LEVEL" (.int 2) |>.setRaw "SHRINK_LEVEL" (.int 2)
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-Og" then
      let dl := max 1 (st.getInt "DEBUG_LEVEL")
      st := st.setRaw "OPT_LEVEL" (.int 1) |>.setRaw "SHRINK_LEVEL" (.int 0) |>.setRaw "DEBUG_LEVEL" (.int dl)
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-Ofast" then
      st := st.setRaw "OPT_LEVEL" (.int 3) |>.setRaw "SHRINK_LEVEL" (.int 0)
      opts := { opts with fastMath := true }
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg.startsWith "-O" && arg.length > 2 && isUnsignedInt (strDrop arg 2) then
      diag1.warn "emcc" s!"optimization level '{arg}' is not supported; clamping to -O3"
      st := st.setRaw "OPT_LEVEL" (.int 3) |>.setRaw "SHRINK_LEVEL" (.int 0)
      newArgs := newArgs.push "-O3"
      i := i + 1; continue

    -- Debug flags -g*
    if arg == "-g0" then
      st := st.setRaw "DEBUG_LEVEL" (.int 0)
        |>.setRaw "GENERATE_DWARF" (.int 0)
        |>.setRaw "GENERATE_SOURCE_MAP" (.int 0)
        |>.setRaw "EMIT_NAME_SECTION" (.bool false)
      newArgs := newArgs.push "-g0"
      i := i + 1; continue
    if arg == "-g1" then
      st := st.setRaw "DEBUG_LEVEL" (.int 1)
      opts := { opts with requestedDebug := some "-g1" }
      if !st.getBool "GENERATE_SOURCE_MAP" && !st.getBool "SEPARATE_DWARF" then
        newArgs := newArgs.push "-g0"
      i := i + 1; continue
    if arg == "-g2" then
      st := st.setRaw "DEBUG_LEVEL" (.int 2) |>.setRaw "EMIT_NAME_SECTION" (.bool true)
      opts := { opts with requestedDebug := some "-g2" }
      if !st.getBool "GENERATE_SOURCE_MAP" && !st.getBool "SEPARATE_DWARF" then
        newArgs := newArgs.push "-g0"
      i := i + 1; continue
    if arg == "-g" || arg == "-g3" then
      st := st.setRaw "DEBUG_LEVEL" (.int 3) |>.setRaw "GENERATE_DWARF" (.int 1) |>.setRaw "EMIT_NAME_SECTION" (.bool true)
      opts := { opts with requestedDebug := some arg }
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-g4" then
      diag1.warn "deprecated" "-g4 is deprecated; use -gsource-map instead"
      st := st.setRaw "DEBUG_LEVEL" (.int 3) |>.setRaw "GENERATE_DWARF" (.int 1)
        |>.setRaw "GENERATE_SOURCE_MAP" (.int 1) |>.setRaw "EMIT_NAME_SECTION" (.bool true)
      opts := { opts with requestedDebug := some "-g4" }
      newArgs := newArgs.push "-g3"
      i := i + 1; continue
    if arg == "-gsource-map" || arg == "-gsource-map=inline" then
      let smLevel : Int := if arg == "-gsource-map=inline" then 2 else 1
      st := st.setRaw "GENERATE_SOURCE_MAP" (.int smLevel)
        |>.setRaw "DEBUG_LEVEL" (.int (max 2 (st.getInt "DEBUG_LEVEL")))
      newArgs := newArgs.push "-g"
      i := i + 1; continue
    if arg == "-gseparate-dwarf" || arg.startsWith "-gseparate-dwarf=" then
      let val : SettingValue :=
        if arg.startsWith "-gseparate-dwarf=" then .str (strDrop arg 17)
        else .bool true
      st := st.setRaw "SEPARATE_DWARF" val
        |>.setRaw "GENERATE_DWARF" (.int 1)
        |>.setRaw "DEBUG_LEVEL" (.int 3)
        |>.setRaw "EMIT_NAME_SECTION" (.bool true)
      newArgs := newArgs.push "-g"
      i := i + 1; continue
    if arg == "-gz" || arg.startsWith "-gz=" then
      i := i + 1; continue
    if arg.startsWith "-g" && arg != "-g" && !arg.startsWith "-gdwarf-aranges" then
      st := st.setRaw "GENERATE_DWARF" (.int 1) |>.setRaw "EMIT_NAME_SECTION" (.bool true) |>.setRaw "DEBUG_LEVEL" (.int 3)
      newArgs := newArgs.push arg
      i := i + 1; continue

    -- Profiling flags
    if arg == "-profiling" || arg == "--profiling" then
      st := st.setRaw "DEBUG_LEVEL" (.int (max 2 (st.getInt "DEBUG_LEVEL"))) |>.setRaw "EMIT_NAME_SECTION" (.bool true)
      i := i + 1; continue
    if arg == "-profiling-funcs" || arg == "--profiling-funcs" then
      st := st.setRaw "EMIT_NAME_SECTION" (.bool true)
      i := i + 1; continue
    if arg == "--tracing" then
      st := st.setRaw "EMSCRIPTEN_TRACING" (.bool true)
      i := i + 1; continue
    if arg == "--memoryprofiler" then
      st := st.setRaw "EMSCRIPTEN_TRACING" (.bool true)
      opts := { opts with memoryProfiler := true }
      i := i + 1; continue
    if arg == "--cpuprofiler" then
      opts := { opts with cpuProfiler := true }
      i := i + 1; continue
    if arg == "--threadprofiler" then
      st := st.setRaw "PTHREADS_PROFILING" (.bool true)
      i := i + 1; continue

    -- Compilation mode flags
    if arg == "-c" || arg == "--precompile" then
      opts := { opts with dashC := true }
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-S" then
      opts := { opts with dashS := true }
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-E" then
      opts := { opts with dashE := true }
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-M" || arg == "-MM" then
      opts := { opts with dashM := true }
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-fsyntax-only" then
      opts := { opts with syntaxOnly := true }
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "--post-link" then
      opts := { opts with postLink := true }
      i := i + 1; continue
    if arg == "-shared" then
      opts := { opts with shared := true }
      i := i + 1; continue
    if arg == "-r" || arg == "--relocatable" then
      opts := { opts with relocatable := true, oformat := some .object }
      i := i + 1; continue

    -- Output file `-o<path>` (already joined by normalizeArgs)
    if arg.startsWith "-o" && arg.length > 2 then
      opts := { opts with outputFile := some (strDrop arg 2) }
      newArgs := newArgs.push arg
      i := i + 1; continue

    -- Input language `-x<lang>`
    if arg.startsWith "-x" && arg.length > 2 then
      let lang := strDrop arg 2
      opts := { opts with inputLanguage := if lang == "none" then none else some lang }
      newArgs := newArgs.push arg
      i := i + 1; continue

    -- Library search paths `-L<dir>`
    if arg.startsWith "-L" && arg.length > 2 then
      opts := { opts with libDirs := opts.libDirs.push (strDrop arg 2) }
      newArgs := newArgs.push arg
      i := i + 1; continue

    -- Stdlib control flags
    if arg == "-nostdlib" then
      opts := { opts with nostdlib := true }
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-nostdlib++" then
      opts := { opts with nostdlibxx := true }
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-nodefaultlibs" then
      opts := { opts with nodefaultlibs := true }
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-nolibc" then
      opts := { opts with nolibc := true }
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-nostartfiles" then
      opts := { opts with nostartfiles := true }
      newArgs := newArgs.push arg
      i := i + 1; continue

    -- Emscripten link/output options
    if arg == "--bind" then
      newArgs := newArgs.push "-lembind"
      i := i + 1; continue
    if arg == "--emrun" then
      opts := { opts with emrun := true }
      i := i + 1; continue
    if arg == "--emit-symbol-map" then
      opts := { opts with emitSymbolMap := true }
      st := st.setRaw "EMIT_SYMBOL_MAP" (.bool true)
      i := i + 1; continue
    if arg == "--no-entry" then
      opts := { opts with noEntry := true }
      i := i + 1; continue
    if arg == "--save-temps" || arg == "-save-temps" then
      opts := { opts with saveTemps := true }
      i := i + 1; continue
    if arg == "--ignore-dynamic-linking" then
      opts := { opts with ignoreDynamicLinking := true }
      i := i + 1; continue
    if arg == "--use-preload-cache" then
      opts := { opts with usePreloadCache := true }
      i := i + 1; continue
    if arg == "--use-preload-plugins" then
      opts := { opts with usePreloadPlugins := true }
      i := i + 1; continue
    if arg == "--check" then
      opts := { opts with check := true }
      i := i + 1; continue
    if arg == "--clear-cache" then
      opts := { opts with clearCache := true }
      i := i + 1; continue
    if arg == "--clear-ports" then
      opts := { opts with clearPorts := true }
      i := i + 1; continue
    if arg == "--show-ports" then
      opts := { opts with showPorts := true }
      i := i + 1; continue

    -- Two-arg / `=` Emscripten options
    let matchOptVal (flag : String) : IO (Option (String × Nat)) := do
      if arg == flag then
        let v ← consumeNext flag
        return some (v, 2)
      else if arg.startsWith (flag ++ "=") then
        return some (strDrop arg (flag.length + 1), 1)
      else
        return none

    if let some (v, step) ← matchOptVal "--oformat" then
      match OFormat.fromString? v with
      | some fmt => opts := { opts with oformat := some fmt }
      | none => exitWithError s!"Invalid --oformat value: '{v}'" diag1.toolName diag1.colorEnabled
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--output-eol" then
      if v == "windows" then opts := { opts with outputEol := "\r\n" }
      else if v == "linux" then opts := { opts with outputEol := "\n" }
      else exitWithError s!"Invalid --output-eol value: '{v}'" diag1.toolName diag1.colorEnabled
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--output_eol" then
      if v == "windows" then opts := { opts with outputEol := "\r\n" }
      else if v == "linux" then opts := { opts with outputEol := "\n" }
      else exitWithError s!"Invalid --output_eol value: '{v}'" diag1.toolName diag1.colorEnabled
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--js-library" then
      st := st.setRaw "JS_LIBRARIES" (.list (st.getList "JS_LIBRARIES" |>.push v))
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--pre-js" then
      opts := { opts with preJs := opts.preJs.push v }
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--post-js" then
      opts := { opts with postJs := opts.postJs.push v }
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--extern-pre-js" then
      opts := { opts with externPreJs := opts.externPreJs.push v }
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--extern-post-js" then
      opts := { opts with externPostJs := opts.externPostJs.push v }
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--js-transform" then
      opts := { opts with jsTransform := some v }
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--shell-file" then
      opts := { opts with shellHtml := some v }
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--preload-file" then
      opts := { opts with preloadFiles := opts.preloadFiles.push v }
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--embed-file" then
      opts := { opts with embedFiles := opts.embedFiles.push v }
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--exclude-file" then
      opts := { opts with excludeFiles := opts.excludeFiles.push v }
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--source-map-base" then
      opts := { opts with sourceMapBase := v }
      st := st.setRaw "SOURCE_MAP_BASE" (.str v)
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--emit-tsd" then
      opts := { opts with emitTsd := v }
      st := st.setRaw "EMIT_TSD" (.bool true)
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--embind-emit-tsd" then
      opts := { opts with emitTsd := v }
      st := st.setRaw "EMIT_TSD" (.bool true)
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--emit-minification-map" then
      st := st.setRaw "MINIFICATION_MAP" (.str v)
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--closure" then
      match v.toNat? with
      | some n =>
        if n <= 2 then
          opts := { opts with useClosureCompiler := some n }
          st := st.setRaw "USE_CLOSURE_COMPILER" (.int n)
        else
          exitWithError s!"Invalid --closure value: {v} (expected 0, 1, or 2)" diag1.toolName diag1.colorEnabled
      | none => exitWithError s!"Invalid --closure value: {v}" diag1.toolName diag1.colorEnabled
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--closure-args" then
      match shlexSplit v with
      | .ok toks => opts := { opts with closureArgs := opts.closureArgs ++ toks }
      | .error e => exitWithError s!"Invalid --closure-args: {e}" diag1.toolName diag1.colorEnabled
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--closure-externs" then
      opts := { opts with closureArgs := opts.closureArgs.push s!"--externs={v}" }
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--minify" then
      if v == "0" then opts := { opts with noMinify := true }
      else exitWithError "--minify=1 is not supported; use -O2/-O3/-Os/-Oz" diag1.toolName diag1.colorEnabled
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--reproduce" then
      opts := { opts with reproduce := some v }
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--use-port" then
      opts := { opts with usePorts := opts.usePorts.push v }
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--cache" then
      curCfg := { curCfg with cacheDir := System.FilePath.mk v }
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--compiler-wrapper" then
      curCfg := { curCfg with compilerWrapper := some v }
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--valid-abspath" then
      opts := { opts with validAbspaths := opts.validAbspaths.push v }
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--em-config" then
      curCfg ← Config.load (some v)
      i := i + step; continue
    if let some (v, step) ← matchOptVal "--js-eval" then
      if v == "lean" || v == "node" then
        opts := { opts with jsEvalMode := v }
      else
        exitWithError s!"Invalid --js-eval value: '{v}' (expected 'lean' or 'node')" diag1.toolName diag1.colorEnabled
      i := i + step; continue

    -- LTO flags
    if arg == "-flto" || arg == "-flto=full" then
      opts := { opts with lto := some "full" }
      st := st.setRaw "LTO" (.str "full")
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-flto=thin" then
      opts := { opts with lto := some "thin" }
      st := st.setRaw "LTO" (.str "thin")
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-fno-lto" then
      opts := { opts with lto := none }
      st := st.setRaw "LTO" (.int 0)
      newArgs := newArgs.push arg
      i := i + 1; continue

    -- Pthreads & OpenMP
    if arg == "-pthread" then
      st := st.setRaw "PTHREADS" (.bool true) |>.setRaw "SHARED_MEMORY" (.bool true)
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-no-pthread" || arg == "-mno-pthread" then
      st := applyPthreadNegation st
      newArgs := stripPthreadArgs newArgs
      i := i + 1; continue
    if arg == "-fopenmp" || arg == "-fopenmp=libomp" then
      opts := { opts with openmp := true }
      st := st.setRaw "PTHREADS" (.bool true) |>.setRaw "SHARED_MEMORY" (.bool true)
      newArgs := newArgs.push "-fopenmp=libomp"
      i := i + 1; continue

    -- Target architecture flags
    if arg == "-m64" then
      st := st.setRaw "MEMORY64" (.int 1)
      i := i + 1; continue
    if arg == "-m32" then
      st := st.setRaw "MEMORY64" (.int 0)
      i := i + 1; continue
    if arg == "-target" || arg == "--target" then
      let v ← consumeNext arg
      opts := { opts with target := v }
      st := applyTargetTripleSetting st v
      i := i + 2; continue
    if arg.startsWith "--target=" then
      let v := strDrop arg 9
      opts := { opts with target := v }
      st := applyTargetTripleSetting st v
      i := i + 1; continue
    if arg.startsWith "-target=" then
      let v := strDrop arg 8
      opts := { opts with target := v }
      st := applyTargetTripleSetting st v
      i := i + 1; continue

    -- Exceptions & RTTI & math & extended-const
    if arg == "-fexceptions" then
      st := st.setRaw "DISABLE_EXCEPTION_CATCHING" (.int 0) |>.setRaw "DISABLE_EXCEPTION_THROWING" (.int 0)
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-fno-exceptions" then
      st := st.setRaw "DISABLE_EXCEPTION_CATCHING" (.int 1) |>.setRaw "DISABLE_EXCEPTION_THROWING" (.int 1)
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-fwasm-exceptions" then
      st := st.setRaw "WASM_EXCEPTIONS" (.bool true)
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-fignore-exceptions" then
      st := st.setRaw "DISABLE_EXCEPTION_CATCHING" (.int 1)
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-frtti" then
      st := st.setRaw "USE_RTTI" (.bool true)
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-fno-rtti" then
      st := st.setRaw "USE_RTTI" (.bool false)
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-ffast-math" then
      opts := { opts with fastMath := true }
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-mextended-const" then
      curFm := curFm.enableOverride .extendedConst
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-mno-extended-const" then
      curFm := curFm.disable .extendedConst
      newArgs := newArgs.push arg
      i := i + 1; continue

    -- Sanitizers
    if arg.startsWith "-fsanitize=" then
      let listStr := strDrop arg 11
      let mut san := opts.sanitize
      for item in listStr.splitOn "," do
        if item == "cfi" then
          exitWithError "-fsanitize=cfi is not supported" diag1.toolName diag1.colorEnabled
        if !item.isEmpty then san := san.insert item
      opts := { opts with sanitize := san }
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg.startsWith "-fno-sanitize=" then
      let listStr := strDrop arg 14
      let mut san := opts.sanitize
      for item in listStr.splitOn "," do
        san := san.erase item
      opts := { opts with sanitize := san }
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-fsanitize-minimal-runtime" then
      opts := { opts with sanitizeMinimalRuntime := true }
      newArgs := newArgs.push arg
      i := i + 1; continue

    -- Coverage / profiling instrumentation
    if arg.startsWith "-fprofile-" || arg == "--coverage" then
      opts := { opts with profile := true }
      newArgs := newArgs.push arg
      i := i + 1; continue

    -- Verbose / dry-run
    if arg == "-v" then
      curCfg := { curCfg with verbose := true }
      newArgs := newArgs.push arg
      i := i + 1; continue
    if arg == "-###" then
      curCfg := { curCfg with skipSubprocs := true, verbose := true }
      i := i + 1; continue

    -- Keep x86/NEON SIMD flags in passthroughArgs so Compile.lean translates them into -msimd128 + -D__SSE*__ macros before stripping raw flags

    -- Legacy ignored flags
    if legacyCliFlags.contains arg then
      diag1.warn "deprecated" s!"ignoring legacy flag '{arg}'"
      i := i + 1; continue
    if legacyCliFlagsWithArg.contains arg then
      diag1.warn "deprecated" s!"ignoring legacy flag '{arg}'"
      i := i + 2; continue

    -- Clang flags that take a separate next argument (pass both through untouched via canonical FlagArity table)
    if lookupFlagArity arg == .one then
      let v ← consumeNext arg
      newArgs := newArgs.push arg |>.push v
      i := i + 2; continue

    -- Positional input files
    if !arg.startsWith "-" || arg == "-" then
      opts := { opts with inputFiles := opts.inputFiles.push arg }
      newArgs := newArgs.push arg
      i := i + 1; continue

    -- Default: pass through to clang / linker
    newArgs := newArgs.push arg
    i := i + 1

  -- Apply -s user settings
  let sPairs := parseSArgs opts.sArgs
  st ← applyUserSettings st diag1 sPairs warnDeprecated
  if !st.getBool "PTHREADS" then
    newArgs := stripPthreadArgs newArgs

  -- `-shared` defaults `SIDE_MODULE=1` unless user explicitly configured `SIDE_MODULE`
  if opts.shared then
    st := applySharedFlagSetting st

  -- Apply -jsD custom settings
  for (k, rawVal) in jsDefs do
    let val : SettingValue :=
      if rawVal == "0" || rawVal == "false" then .bool false
      else .str rawVal
    st ← st.defineCustomJs diag1 k val

  return {
    cfg := curCfg
    diag := diag1
    fm := curFm
    settings := st
    options := opts
    newArgs := newArgs
  }

end LeanEmscripten
