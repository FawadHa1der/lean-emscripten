import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Version
import LeanEmscripten.Config
import LeanEmscripten.Diagnostics
import LeanEmscripten.ResponseFile
import LeanEmscripten.TempFiles
import LeanEmscripten.Process
import LeanEmscripten.Settings
import LeanEmscripten.FeatureMatrix
import LeanEmscripten.Cmdline
import LeanEmscripten.Cache
import LeanEmscripten.SystemLibs
import LeanEmscripten.Ports
import LeanEmscripten.Compile
import LeanEmscripten.Building
import LeanEmscripten.Link
import LeanEmscripten.Tools.Profiler

namespace LeanEmscripten.Driver

/-- GNU `ld` archive-grouping flags unsupported by LLVM `wasm-ld` (which searches archives iteratively by default). -/
def isIgnoredWasmLdFlag (flag : String) : Bool :=
  flag == "--start-group" || flag == "--end-group" || flag == "-(" || flag == "-)"

/-- Positional `wasm-ld` flags whose position relative to input objects/archives is semantically significant. -/
def isPositionalWasmLdFlag (flag : String) : Bool :=
  flag == "--whole-archive" || flag == "--no-whole-archive" ||
  flag == "--start-lib" || flag == "--end-lib" ||
  flag == "-Bstatic" || flag == "--Bstatic" ||
  flag == "-Bdynamic" || flag == "--Bdynamic" ||
  flag == "-dn" || flag == "--dn" ||
  flag == "-dy" || flag == "--dy" ||
  flag == "-call_shared" || flag == "--call_shared" ||
  flag == "-non_shared" || flag == "--non_shared" ||
  flag == "-static" || flag == "--static"

/--
LLVM `wasm-ld` flags that strictly consume the immediately following token as their value argument
(excluding `-L`/`--library-path` and `-l`/`--library`, which are handled positionally).
Prevents `-Wl,-u,sym`, `-Xlinker --export -Xlinker sym`, `-Wl,-z,stack-size=N`, etc. from
misclassifying the option's value operand as a positional linker input file.
-/
def isWasmLdValueFlag (flag : String) : Bool :=
  flag == "-u" || flag == "--undefined" ||
  flag == "-e" || flag == "--entry" ||
  flag == "-o" || flag == "--output" ||
  flag == "-z" ||
  flag == "-y" || flag == "--trace-symbol" ||
  flag == "-m" ||
  flag == "-mllvm" || flag == "--mllvm" ||
  flag == "-Map" || flag == "--Map" ||
  flag == "-h" || flag == "--soname" ||
  flag == "-R" || flag == "-rpath" || flag == "--rpath" ||
  flag == "-O" ||
  flag == "--export" || flag == "--export-if-defined" ||
  flag == "--allow-undefined-file" || flag == "--keep-section" ||
  flag == "--wrap" || flag == "--why-extract" ||
  flag == "--error-limit" || flag == "--initial-heap" ||
  flag == "--initial-memory" || flag == "--max-memory" ||
  flag == "--global-base" || flag == "--table-base" || flag == "--page-size" ||
  flag == "--features" || flag == "--extra-features" ||
  flag == "--lto-partitions" || flag == "--thinlto-cache-dir" ||
  flag == "--thinlto-cache-policy" || flag == "--thinlto-jobs" ||
  flag == "--threads" || flag == "--unresolved-symbols" ||
  flag == "--reproduce" || flag == "--rsp-quoting"

/-- System library names automatically supplied by Emscripten's syslibs (ignored when passed via `-l`). -/
def ignoredSysLibs : Array String :=
  #["m", "c", "rt", "dl", "pthread", "stdc++", "c++", "c++abi", "gcc", "gcc_s", "ssp", "ssp_nonshared", "util", "resolv", "anl"]

/-- Pending 2-argument option state carried across `-Wl,` comma tokens and consecutive `-Xlinker` arguments. -/
inductive WasmLdPending where
  | none
  | extraVal -- next token is value of a 2-arg flag in `extraLinkerFlags` (e.g. `-u`, `--export`, `-z`)
  | libDir   -- next token is value of `-L` / `--library-path` -> positional search dir (not a real input)
  | libName  -- next token is value of `-l` / `--library` -> positional library input
  deriving BEq, Repr, Inhabited

/-- Pure state for routing `-Wl,` and `-Xlinker` tokens while preserving exact positional order. -/
structure WasmLdRouteState where
  linkerInputs     : Array String := #[]
  extraLinkerFlags : Array String := #[]
  hasRealInput     : Bool := false
  jsLibraries      : Array String := #[]
  enableEmbind     : Bool := false
  pending          : WasmLdPending := .none
  deriving Inhabited

/-- Route a library name `lib` (from `-l<lib>`, `-l <lib>`, or `--library=<lib>`). -/
def routeLibName (st : WasmLdRouteState) (lib : String) : WasmLdRouteState :=
  if lib.isEmpty then
    st
  else if lib == "embind" then
    { st with enableEmbind := true }
  else if lib.endsWith ".js" then
    { st with jsLibraries := st.jsLibraries.push lib }
  else if ignoredSysLibs.contains lib then
    st
  else
    { st with linkerInputs := st.linkerInputs.push ("-l" ++ lib), hasRealInput := true }

/--
Route a single token extracted from `-Wl,...` or `-Xlinker <tok>`:
- Preserves positional flags (`--whole-archive`, `--no-whole-archive`, `--start-lib`, `--end-lib`, ...),
  library search dirs (`-L`), library names (`-l`), and archive/object paths (non-`-` operands not
  consumed by a preceding 2-argument flag) in exact command-line order inside `linkerInputs`.
- Keeps 2-argument value flags (`-u`, `--export`, `-z`, `-mllvm`, ...) paired with their value operand
  in `extraLinkerFlags`.
- Sets `hasRealInput := true` ONLY on actual archive/object/library inputs (never on `-L`, positional
  flags, ignored flags, or 2-argument option values).
-/
def routeWasmLdToken (st : WasmLdRouteState) (tok : String) : WasmLdRouteState :=
  if tok.isEmpty then st
  else
    match st.pending with
    | .extraVal =>
      { st with extraLinkerFlags := st.extraLinkerFlags.push tok, pending := .none }
    | .libDir =>
      { st with linkerInputs := st.linkerInputs.push ("-L" ++ tok), pending := .none }
    | .libName =>
      let st' := routeLibName st tok
      { st' with pending := .none }
    | .none =>
      if isIgnoredWasmLdFlag tok then
        st
      else if isPositionalWasmLdFlag tok then
        { st with linkerInputs := st.linkerInputs.push tok }
      else if tok == "-L" || tok == "--library-path" then
        { st with pending := .libDir }
      else if tok.startsWith "-L" then
        { st with linkerInputs := st.linkerInputs.push tok }
      else if tok.startsWith "--library-path=" then
        { st with linkerInputs := st.linkerInputs.push ("-L" ++ strDrop tok 15) }
      else if tok == "-l" || tok == "--library" then
        { st with pending := .libName }
      else if tok.startsWith "-l" then
        routeLibName st (strDrop tok 2)
      else if tok.startsWith "--library=" then
        routeLibName st (strDrop tok 10)
      else if isWasmLdValueFlag tok then
        { st with extraLinkerFlags := st.extraLinkerFlags.push tok, pending := .extraVal }
      else if tok.startsWith "-" then
        { st with extraLinkerFlags := st.extraLinkerFlags.push tok }
      else
        { st with linkerInputs := st.linkerInputs.push tok, hasRealInput := true }

/-- Route a sequence of `-Wl,` / `-Xlinker` tokens in order. -/
def routeWasmLdTokens (st : WasmLdRouteState) (toks : Array String) : WasmLdRouteState :=
  toks.foldl routeWasmLdToken st

/-- Print `--version` output matching Emscripten 7.0.3 format. -/
private def printVersion (toolName : String) : IO Unit := do
  IO.println s!"{toolName} (Lean 4 Emscripten toolchain) {emscriptenVersion} (lean-emscripten)"
  IO.println "Copyright (C) 2014 the Emscripten authors (see AUTHORS.txt)"
  IO.println "This is free and open source software under the MIT license."
  IO.println "There is NO warranty; not even for MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE."

/-- Infer output format from target extension and optional `-oformat`. -/
private def inferOutputFormat (targetPath : String) (oformatOpt : Option OFormat) : OFormat :=
  match oformatOpt with
  | some f => f
  | none =>
    let ext := (getFileSuffix targetPath).toLower
    if ext == ".html" || ext == ".htm" then .html
    else if ext == ".mjs" then .mjs
    else if ext == ".wasm" then .wasm
    else if ext == ".o" || ext == ".obj" || ext == ".bc" then .object
    else if ext == ".js" then .js
    else if ext.isEmpty then .bare
    else .js

/-- Handle early-exit flags (`--version`, `-dumpversion`, `--help`, `--show-ports`, `--clear-cache`, `--clear-ports`, `--check`, `--cflags`, `-print-*`). -/
private def handleEarlyExit (cfg : Config) (cache : Cache) (s : SettingsManager)
    (opts : EmccOptions) (rawArgs : Array String) (isCxx : Bool) : IO (Option UInt32) := do
  let toolName := if isCxx then "em++" else "emcc"
  if rawArgs.contains "--version" then
    printVersion toolName
    return some 0
  if rawArgs.contains "-dumpversion" then
    IO.println emscriptenVersion
    return some 0
  if rawArgs.contains "--help" || rawArgs.contains "-help" then
    IO.println s!"Usage: {toolName} [options] file..."
    IO.println "Lean 4 port of Emscripten — LLVM backend only (zero Python, zero Binaryen, zero Node.js compiler)."
    return some 0
  if opts.showPorts || rawArgs.contains "--show-ports" then
    showPorts
    return some 0
  if opts.clearCache || rawArgs.contains "--clear-cache" then
    cache.erase
    IO.eprintln "cache:INFO: cleared cache"
    return some 0
  if opts.clearPorts || rawArgs.contains "--clear-ports" then
    clearPorts cache
    IO.eprintln "ports:INFO: cleared ports"
    return some 0
  if opts.check || rawArgs.contains "--check" then
    cfg.checkEmscriptenAssetsVersion
    cache.checkSanity cfg true
    IO.println s!"lean-emscripten {emscriptenVersion}"
    IO.println s!"  LLVM_ROOT: {cfg.llvmRoot}"
    IO.println s!"  EMSCRIPTEN_ROOT: {cfg.emscriptenRoot}"
    IO.println s!"  CACHE: {cfg.cacheDir}"
    return some 0
  if rawArgs.contains "--cflags" then
    ensureSysroot cfg cache
    let cf := getCflags cfg cache s opts isCxx #[]
    IO.println (" ".intercalate cf.toList)
    return some 0
  if rawArgs.any (fun a => a.startsWith "-print-" || a == "-dumpmachine") then
    let mut clangArgs : Array String := #["-target", getTargetTriple s, "--sysroot=" ++ cache.getSysroot.toString]
    for a in rawArgs do
      if a.startsWith "-print-" || a == "-dumpmachine" || a == "-v" then
        clangArgs := clangArgs.push a
    let rc ← execProcess cfg (cfg.clangTool isCxx) clangArgs
    return some rc
  if rawArgs.size == 1 && rawArgs[0]? == some "-v" then
    IO.eprintln s!"{toolName} (Lean 4 Emscripten toolchain) {emscriptenVersion} (lean-emscripten)"
    let rc ← execProcess cfg (cfg.clangTool isCxx) #["-v"]
    return some rc
  return none

/-- Determine default output target path and `OFormat` from `-o` and mode flags. -/
private def resolveTargetAndFormat (opts : EmccOptions) (s : SettingsManager)
    (sourceInputs : Array String) : System.FilePath × OFormat :=
  let target : System.FilePath :=
    match opts.outputFile with
    | some o => System.FilePath.mk o
    | none =>
      if opts.dashC || opts.dashS then
        let first := sourceInputs[0]?.getD "a.c"
        let base := unsuffixedBasename first
        if opts.dashS then System.FilePath.mk (base ++ ".s")
        else System.FilePath.mk (base ++ ".o")
      else if s.getBool "SIDE_MODULE" then
        System.FilePath.mk "a.out.wasm"
      else if s.getBool "EXPORT_ES6" then
        System.FilePath.mk "a.out.mjs"
      else
        System.FilePath.mk "a.out.js"
  let oformat :=
    if opts.dashC || opts.dashS || opts.dashM || opts.relocatable then .object
    else inferOutputFormat target.toString opts.oformat
  (target, oformat)

/--
Typestate 1: Command-line arguments have been expanded (`@file`, `-Wl,@file`, `EMCC_CFLAGS`)
and parsed into `ParsedCmdline` (`--cache` / `--em-config` overrides are now applied to `parsed.cfg`).
-/
structure ParsedInvocation where
  parsed       : ParsedCmdline
  expandedArgs : Array String
  isCxx        : Bool

/--
Typestate 2: `Cache` is bound strictly AFTER `parseArguments` (`bindCache`), making `#39`
(`--cache <dir> --clear-cache` clearing the wrong default cache!) unrepresentable at compile time.
-/
structure CacheBoundInvocation where
  inv   : ParsedInvocation
  cache : Cache

/-- Transition `ParsedInvocation → CacheBoundInvocation` (sole authorized constructor for driver `Cache`). -/
def bindCache (inv : ParsedInvocation) : IO CacheBoundInvocation := do
  let cache ← Cache.create inv.parsed.cfg
  return { inv := inv, cache := cache }

/-- Pure single-step classification of a non-`-Wl`/`-Xlinker`/`-L`/`-l` token pair using canonical `lookupFlagArity`.
Returns `(consumedCount, clangFlagAdditions, extraLinkerFlagAdditions)`.
Checks `lookupFlagArity a == .one` BEFORE `-u*`/`-z*` prefix matching so 2-arg flags like
`-undefined <arg>` are never misclassified as joined `-u<sym>` (bug caught by Theorem `DA-4`!). -/
def classifyClangOrLinkerFlag (a : String) (nextOpt : Option String) : Nat × Array String × Array String :=
  if lookupFlagArity a == .one then
    match nextOpt with
    | some v =>
      if a == "-u" then (2, #[], #["-u" ++ v])
      else if a == "-z" then (2, #[], #["-z", v])
      else (2, #[a, v], #[])
    | none => (1, #[a], #[])
  else if a.startsWith "-u" && a.length > 2 then
    (1, #[], #[a])
  else if a.startsWith "-z" && a.length > 2 then
    (1, #[], #["-z", strDrop a 2])
  else if a.startsWith "-" && a != "-" then
    (1, #[a], #[])
  else
    (0, #[], #[])

/-- Main `emcc` / `em++` driver entrypoint (`emcc.py:main`). -/
def runEmcc (cfg0 : Config) (rawArgs : Array String) (isCxx : Bool := false) : IO UInt32 := do
  let toolName := if isCxx then "em++" else "emcc"
  let prof ← Tools.ProfileSession.start toolName rawArgs

  -- Expand `EMCC_CFLAGS` via `shlexSplit` before `parseArguments` so `-s`/`-O`/quoted `-D` work (`#52`).
  let envExtraArgs : Array String ←
    match ← IO.getEnv "EMCC_CFLAGS" with
    | some rawEnv =>
      if strTrim rawEnv |>.isEmpty then pure #[]
      else match shlexSplit rawEnv with
        | .ok toks => pure toks
        | .error e => throw (IO.userError s!"{toolName}: error: invalid EMCC_CFLAGS: {e}")
    | none => pure #[]

  let expandedArgs ← expandResponseFiles (envExtraArgs ++ rawArgs)
  let baseSettings ← SettingsManager.load cfg0.emscriptenRoot
  let diag0 ← DiagnosticsState.init toolName
  let fm0 : FeatureMatrix := {}
  let parsed ← prof.recordBlock "parse_args" (parseArguments cfg0 diag0 fm0 baseSettings expandedArgs)

  -- Typestate transition: `ParsedInvocation → CacheBoundInvocation` strictly AFTER `--cache` / `--em-config` (`#39`)!
  let bound ← bindCache { parsed := parsed, expandedArgs := expandedArgs, isCxx := isCxx }
  let cfg := bound.inv.parsed.cfg
  let cache := bound.cache
  let diag := bound.inv.parsed.diag
  let opts := bound.inv.parsed.options
  let fm := bound.inv.parsed.fm
  let mut s := bound.inv.parsed.settings
  if isCxx || (s.getBool "DEFAULT_TO_CXX" && !opts.nostdlibxx) then
    s := s.setRaw "LINK_AS_CXX" (.int 1)
  -- Normalize SUPPORT_LONGJMP=true/1 -> 'wasm' (if WASM_EXCEPTIONS) or 'emscripten' (emcc.py:514-521)
  let rawSjlj := s.getStr "SUPPORT_LONGJMP"
  if rawSjlj == "1" || rawSjlj == "true" then
    let normSjlj := if s.getBool "WASM_EXCEPTIONS" then "wasm" else "emscripten"
    s := s.setRaw "SUPPORT_LONGJMP" (.str normSjlj)
  else if rawSjlj == "0" || rawSjlj == "false" then
    s := s.setRaw "SUPPORT_LONGJMP" (.int 0)
  if opts.sanitize.contains "address" then
    s := s.setRaw "USE_ASAN" (.int 1)

  -- Handle early exit flags (`--version`, `--help`, `--check`, `--show-ports`, `--clear-cache`, `--cflags`, etc.)
  if let some rc ← handleEarlyExit cfg cache s opts expandedArgs isCxx then
    return rc

  -- Verify runtime assets version matches expected Emscripten version and run cache sanity check
  cfg.checkEmscriptenAssetsVersion
  cache.checkSanity cfg

  -- Partition `parsed.newArgs` into: source inputs, ordered linker items, clang compile flags, and linker flags
  let mut sourceInputs : Array String := #[]
  let mut orderedLinkItems : Array (Sum Nat String) := #[]
  let mut hasRealLinkerInput : Bool := false
  let mut clangFlags : Array String := #[]
  let mut extraLinkerFlags : Array String := #[]
  let mut wlPending : WasmLdPending := .none
  -- Note: `Cmdline.parseArguments` preserves `-L<dir>` in `parsed.newArgs` in command-line order.
  let applyWlTokens (toks : Array String) (p0 : WasmLdPending)
      (items0 : Array (Sum Nat String)) (extra0 : Array String) (hasReal0 : Bool) (s0 : SettingsManager) :=
    let res := routeWasmLdTokens { pending := p0 } toks
    let items1 := res.linkerInputs.foldl (fun acc x => acc.push (.inr x)) items0
    let extra1 := extra0 ++ res.extraLinkerFlags
    let hasReal1 := hasReal0 || res.hasRealInput
    let s1 := if res.enableEmbind then s0.setRaw "EMBIND" (.int 1) else s0
    let s2 := if res.jsLibraries.isEmpty then s1
              else s1.setRaw "JS_LIBRARIES" (.list (s1.getList "JS_LIBRARIES" ++ res.jsLibraries))
    (res.pending, items1, extra1, hasReal1, s2)
  let remainingArgs := parsed.newArgs
  let mut i : Nat := 0
  while h : i < remainingArgs.size do
    let a := remainingArgs[i]
    let nextOpt : Option String := remainingArgs[i + 1]?
    if a == "-Wl" then
      wlPending := .none
      i := i + 1
    else if a.startsWith "-Wl," then
      let parts := ((strDrop a 4).splitOn ",").toArray
      let (p1, items1, extra1, hasReal1, s1) :=
        applyWlTokens parts wlPending orderedLinkItems extraLinkerFlags hasRealLinkerInput s
      wlPending := p1; orderedLinkItems := items1; extraLinkerFlags := extra1
      hasRealLinkerInput := hasReal1; s := s1
      i := i + 1
    else if a == "-Xlinker" then
      match nextOpt with
      | some nxt =>
        let (p1, items1, extra1, hasReal1, s1) :=
          applyWlTokens #[nxt] wlPending orderedLinkItems extraLinkerFlags hasRealLinkerInput s
        wlPending := p1; orderedLinkItems := items1; extraLinkerFlags := extra1
        hasRealLinkerInput := hasReal1; s := s1
        i := i + 2
      | none =>
        i := i + 1
    else
      wlPending := .none
      if a == "-L" then
        match nextOpt with
        | some nxt =>
          orderedLinkItems := orderedLinkItems.push (.inr ("-L" ++ nxt))
          i := i + 2
        | none => i := i + 1
      else if a.startsWith "-L" then
        orderedLinkItems := orderedLinkItems.push (.inr a)
        i := i + 1
      else if a == "-l" then
        match nextOpt with
        | some nxt =>
          let res := routeLibName {} nxt
          orderedLinkItems := res.linkerInputs.foldl (fun acc x => acc.push (.inr x)) orderedLinkItems
          hasRealLinkerInput := hasRealLinkerInput || res.hasRealInput
          if res.enableEmbind then s := s.setRaw "EMBIND" (.int 1)
          if !res.jsLibraries.isEmpty then
            s := s.setRaw "JS_LIBRARIES" (.list (s.getList "JS_LIBRARIES" ++ res.jsLibraries))
          i := i + 2
        | none => i := i + 1
      else if a.startsWith "-l" then
        let res := routeLibName {} (strDrop a 2)
        orderedLinkItems := res.linkerInputs.foldl (fun acc x => acc.push (.inr x)) orderedLinkItems
        hasRealLinkerInput := hasRealLinkerInput || res.hasRealInput
        if res.enableEmbind then s := s.setRaw "EMBIND" (.int 1)
        if !res.jsLibraries.isEmpty then
          s := s.setRaw "JS_LIBRARIES" (.list (s.getList "JS_LIBRARIES" ++ res.jsLibraries))
        i := i + 1
      else
        let (step, addClang, addLink) := classifyClangOrLinkerFlag a nextOpt
        if step > 0 then
          clangFlags := clangFlags ++ addClang
          extraLinkerFlags := extraLinkerFlags ++ addLink
          i := i + step
        else if a == "-" || isSourceFile a || (opts.inputLanguage.isSome && !(isLinkerInputFile a)) then
          let srcIdx := sourceInputs.size
          sourceInputs := sourceInputs.push a
          orderedLinkItems := orderedLinkItems.push (.inl srcIdx)
          if isCxxSourceFile a || (match opts.inputLanguage with | some l => l.startsWith "c++" | none => false) then
            s := s.setRaw "LINK_AS_CXX" (.int 1)
          i := i + 1
        else if isLinkerInputFile a then
          orderedLinkItems := orderedLinkItems.push (.inr a)
          hasRealLinkerInput := true
          i := i + 1
        else
          if ← isRegularFile a then
            if isSourceFile a then
              let srcIdx := sourceInputs.size
              sourceInputs := sourceInputs.push a
              orderedLinkItems := orderedLinkItems.push (.inl srcIdx)
            else
              orderedLinkItems := orderedLinkItems.push (.inr a)
              hasRealLinkerInput := true
          else
            clangFlags := clangFlags.push a
          i := i + 1

  if sourceInputs.isEmpty && !hasRealLinkerInput then
    throw (IO.userError s!"{toolName}: error: no input files")

  let isCompileOnly := opts.dashC || opts.dashE || opts.dashS || opts.dashM || opts.syntaxOnly
  if isCompileOnly && opts.outputFile.isSome && sourceInputs.size > 1 then
    throw (IO.userError s!"{toolName}: error: cannot specify -o when generating multiple output files")

  let tf ← TempFiles.create opts.saveTemps
  let mut exitCode : UInt32 := 1
  try
    let (target, oformat) := resolveTargetAndFormat opts s sourceInputs

    -- Mode 1: Compile-only (`-c`, `-S`, `-E`, `-M`/`-MM`, `-fsyntax-only`)
    if isCompileOnly then
      prof.recordBlock "compile" do
        if sourceInputs.size == 1 then
          if let some src0 := sourceInputs[0]? then
            let outPath :=
              if (opts.dashE || opts.dashM) && opts.outputFile.isNone then System.FilePath.mk "-"
              else target
            compileSourceFile cfg cache s opts (System.FilePath.mk src0) outPath clangFlags isCxx
        else
          for src in sourceInputs do
            let ext := if opts.dashS then ".s" else ".o"
            let outPath :=
              if opts.dashE || opts.dashM then System.FilePath.mk "-"
              else System.FilePath.mk (unsuffixedBasename src ++ ext)
            compileSourceFile cfg cache s opts (System.FilePath.mk src) outPath clangFlags isCxx
      exitCode := 0
      return 0

    -- Mode 2: Compile any source files to temp `.o` files, then link in exact command-line order!
    let compiledObjs ← prof.recordBlock "compile" do
      let mut objs : Array String := #[]
      for idx in [:sourceInputs.size] do
        if let some src := sourceInputs[idx]? then
          let stem := if src == "-" then "stdin" else unsuffixedBasename src
          let objPath ← tf.get ".o" s!"{stem}_{idx}_"
          compileSourceFile cfg cache s opts (System.FilePath.mk src) objPath clangFlags isCxx
          objs := objs.push objPath.toString
      return objs

    let allLinkInputs := orderedLinkItems.map fun item =>
      match item with
      | .inl srcIdx => compiledObjs[srcIdx]?.getD ""
      | .inr tok => tok

    -- Mode 2a: Relocatable link (`-r`) -> `wasm-ld -r`
    if opts.relocatable then
      prof.recordBlock "link" (runWasmLd cfg tf (#["-r", "-o", target.toString] ++ allLinkInputs ++ extraLinkerFlags))
      exitCode := 0
      return 0

    -- Collect user-requested exports before link phase modifies EXPORTED_FUNCTIONS
    let userReqExports := Std.HashSet.ofList (s.getList "EXPORTED_FUNCTIONS").toList

    -- Mode 2b: Full 10-phase Link!
    prof.recordBlock "link" (runLink cfg cache tf s fm opts allLinkInputs extraLinkerFlags target oformat userReqExports diag)
    exitCode := 0
    return 0
  finally
    prof.finish exitCode
    tf.clean

end LeanEmscripten.Driver
