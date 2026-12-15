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
  flag == "-Bstatic" || flag == "-Bdynamic" ||
  flag == "-dn" || flag == "-dy" || flag == "-call_shared" || flag == "-non_shared"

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
  if rawArgs.size == 1 && rawArgs[0]! == "-v" then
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
    if opts.dashC || opts.dashS || opts.relocatable then .object
    else inferOutputFormat target.toString opts.oformat
  (target, oformat)

/-- Main `emcc` / `em++` driver entrypoint (`emcc.py:main`). -/
def runEmcc (cfg0 : Config) (rawArgs : Array String) (isCxx : Bool := false) : IO UInt32 := do
  let toolName := if isCxx then "em++" else "emcc"
  let prof ← Tools.ProfileSession.start toolName rawArgs
  let expandedArgs ← expandResponseFiles rawArgs
  let cache ← Cache.create cfg0
  let baseSettings ← SettingsManager.load cfg0.emscriptenRoot
  let diag0 ← DiagnosticsState.init toolName
  let fm0 : FeatureMatrix := {}
  let parsed ← prof.recordBlock "parse_args" (parseArguments cfg0 diag0 fm0 baseSettings expandedArgs)
  let cfg := parsed.cfg
  let opts := parsed.options
  let fm := parsed.fm
  let mut s := parsed.settings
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

  -- Partition `parsed.newArgs` into: source inputs, linker inputs, clang compile flags, and linker flags
  let mut sourceInputs : Array String := #[]
  let mut linkerInputs : Array String := #[]
  let mut clangFlags : Array String := #[]
  let mut extraLinkerFlags : Array String := #[]
  for d in opts.libDirs do
    linkerInputs := linkerInputs.push ("-L" ++ d)
  let remainingArgs := parsed.newArgs
  let mut i : Nat := 0
  while i < remainingArgs.size do
    let a := remainingArgs[i]!
    if a == "-Wl" then
      i := i + 1
    else if a.startsWith "-Wl," then
      let parts := (strDrop a 4).splitOn ","
      for p in parts do
        if !p.isEmpty && !isIgnoredWasmLdFlag p then
          if isPositionalWasmLdFlag p then
            linkerInputs := linkerInputs.push p
          else
            extraLinkerFlags := extraLinkerFlags.push p
      i := i + 1
    else if a == "-Xlinker" && i + 1 < remainingArgs.size then
      let p := remainingArgs[i + 1]!
      if !p.isEmpty && !isIgnoredWasmLdFlag p then
        if isPositionalWasmLdFlag p then
          linkerInputs := linkerInputs.push p
        else
          extraLinkerFlags := extraLinkerFlags.push p
      i := i + 2
    else if a == "-L" && i + 1 < remainingArgs.size then
      linkerInputs := linkerInputs.push ("-L" ++ remainingArgs[i + 1]!)
      i := i + 2
    else if a.startsWith "-L" then
      linkerInputs := linkerInputs.push a
      i := i + 1
    else if a == "-l" && i + 1 < remainingArgs.size then
      let lib := remainingArgs[i + 1]!
      let ignoredSysLibs : Array String := #["m", "c", "rt", "dl", "pthread", "stdc++", "c++", "c++abi", "gcc", "gcc_s", "ssp", "ssp_nonshared", "util", "resolv", "anl"]
      if lib == "embind" then
        s := s.setRaw "EMBIND" (.int 1)
      else if lib.endsWith ".js" then
        s := s.setRaw "JS_LIBRARIES" (.list (s.getList "JS_LIBRARIES" ++ #[lib]))
      else if !ignoredSysLibs.contains lib then
        linkerInputs := linkerInputs.push ("-l" ++ lib)
      i := i + 2
    else if a.startsWith "-l" then
      let lib := strDrop a 2
      let ignoredSysLibs : Array String := #["m", "c", "rt", "dl", "pthread", "stdc++", "c++", "c++abi", "gcc", "gcc_s", "ssp", "ssp_nonshared", "util", "resolv", "anl"]
      if lib == "embind" then
        s := s.setRaw "EMBIND" (.int 1)
      else if lib.endsWith ".js" then
        s := s.setRaw "JS_LIBRARIES" (.list (s.getList "JS_LIBRARIES" ++ #[lib]))
      else if !ignoredSysLibs.contains lib then
        linkerInputs := linkerInputs.push a
      i := i + 1
    else if a == "-I" || a == "-isystem" || a == "-include" || a == "-D" || a == "-U" ||
            a == "-x" || a == "-MF" || a == "-MT" || a == "-MQ" then
      if i + 1 < remainingArgs.size then
        clangFlags := clangFlags ++ #[a, remainingArgs[i + 1]!]
        i := i + 2
      else
        clangFlags := clangFlags.push a
        i := i + 1
    else if a.startsWith "-" then
      clangFlags := clangFlags.push a
      i := i + 1
    else if isSourceFile a then
      sourceInputs := sourceInputs.push a
      if isCxxSourceFile a then
        s := s.setRaw "LINK_AS_CXX" (.int 1)
      i := i + 1
    else if isLinkerInputFile a then
      linkerInputs := linkerInputs.push a
      i := i + 1
    else
      if ← isRegularFile a then
        if isSourceFile a then sourceInputs := sourceInputs.push a
        else linkerInputs := linkerInputs.push a
      else
        clangFlags := clangFlags.push a
      i := i + 1

  if sourceInputs.isEmpty && linkerInputs.isEmpty then
    throw (IO.userError s!"{toolName}: error: no input files")

  let tf ← TempFiles.create opts.saveTemps
  let mut exitCode : UInt32 := 1
  try
    let (target, oformat) := resolveTargetAndFormat opts s sourceInputs

    -- Mode 1: Compile-only (`-c`, `-S`, `-E`, `-fsyntax-only`)
    if opts.dashC || opts.dashE || opts.dashS || opts.syntaxOnly then
      prof.recordBlock "compile" do
        if sourceInputs.size == 1 then
          let outPath :=
            if opts.dashE && opts.outputFile.isNone then System.FilePath.mk "-"
            else target
          compileSourceFile cfg cache s opts (System.FilePath.mk sourceInputs[0]!) outPath clangFlags isCxx
        else
          for src in sourceInputs do
            let ext := if opts.dashS then ".s" else ".o"
            let outPath := System.FilePath.mk (unsuffixedBasename src ++ ext)
            compileSourceFile cfg cache s opts (System.FilePath.mk src) outPath clangFlags isCxx
      exitCode := 0
      return 0

    -- Mode 2: Compile any source files to temp `.o` files, then link!
    let compiledObjs ← prof.recordBlock "compile" do
      let mut objs : Array String := #[]
      for idx in [:sourceInputs.size] do
        let src := sourceInputs[idx]!
        let stem := unsuffixedBasename src
        let objPath ← tf.get ".o" s!"{stem}_{idx}_"
        compileSourceFile cfg cache s opts (System.FilePath.mk src) objPath clangFlags isCxx
        objs := objs.push objPath.toString
      return objs

    let allLinkInputs := compiledObjs ++ linkerInputs

    -- Mode 2a: Relocatable link (`-r`) -> `wasm-ld -r`
    if opts.relocatable then
      prof.recordBlock "link" (runWasmLd cfg tf (#["-r", "-o", target.toString] ++ allLinkInputs ++ extraLinkerFlags))
      exitCode := 0
      return 0

    -- Collect user-requested exports before link phase modifies EXPORTED_FUNCTIONS
    let userReqExports := Std.HashSet.ofList (s.getList "EXPORTED_FUNCTIONS").toList

    -- Mode 2b: Full 10-phase Link!
    prof.recordBlock "link" (runLink cfg cache tf s fm opts allLinkInputs extraLinkerFlags target oformat userReqExports)
    exitCode := 0
    return 0
  finally
    prof.finish exitCode
    tf.clean

end LeanEmscripten.Driver
