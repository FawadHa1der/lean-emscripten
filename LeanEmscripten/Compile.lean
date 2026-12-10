import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Config
import LeanEmscripten.Diagnostics
import LeanEmscripten.Process
import LeanEmscripten.TempFiles
import LeanEmscripten.Settings
import LeanEmscripten.Cmdline
import LeanEmscripten.Cache
import LeanEmscripten.SystemLibs
import LeanEmscripten.Ports

namespace LeanEmscripten

/-- Check if a file path is a C/C++/Assembly source file to compile. -/
def isSourceFile (path : String) : Bool :=
  let ext := (getFileSuffix path).toLower
  #[".c", ".i", ".cpp", ".cxx", ".cc", ".c++", ".ii", ".m", ".mm", ".s", ".S", ".ll", ".bc"].contains ext

/-- Check if a file path is a C++ source file. -/
def isCxxSourceFile (path : String) : Bool :=
  let ext := (getFileSuffix path).toLower
  #[".cpp", ".cxx", ".cc", ".c++", ".ii", ".mm"].contains ext

/-- Check if a file path is an already-compiled object, archive, or Wasm binary. -/
def isLinkerInputFile (path : String) : Bool :=
  let ext := (getFileSuffix path).toLower
  #[".o", ".obj", ".lo", ".a", ".so", ".dylib", ".wasm", ".bc"].contains ext ||
    strContainsSubstr (pathBasename path) ".so."

/-- Compute target architecture triple (`wasm32-unknown-emscripten` or `wasm64-unknown-emscripten`). -/
def getTargetTriple (s : SettingsManager) : String :=
  if s.getBool "MEMORY64" then "wasm64-unknown-emscripten" else "wasm32-unknown-emscripten"

/-- Compute LLVM backend `-mllvm` flags needed at both compile and link time (matches `tools/building.py:llvm_backend_args`). -/
def getLlvmBackendFlags (s : SettingsManager) : Array String := Id.run do
  let mut flags : Array String := #["-mllvm", "-combiner-global-alias-analysis=false"]
  if s.getInt "DISABLE_EXCEPTION_CATCHING" != 1 && !s.getBool "WASM_EXCEPTIONS" then
    let allow := s.getList "EXCEPTION_CATCHING_ALLOWED"
    if !allow.isEmpty then
      flags := flags ++ #["-mllvm", "-emscripten-cxx-exceptions-allowed=" ++ ",".intercalate allow.toList]
  let sjlj := s.getStr "SUPPORT_LONGJMP"
  if sjlj == "wasm" then
    flags := flags ++ #["-mllvm", "-wasm-enable-sjlj"]
  else if sjlj == "emscripten" then
    flags := flags ++ #["-mllvm", "-enable-emscripten-sjlj"]
  if s.getBool "WASM_EXCEPTIONS" || sjlj == "wasm" then
    if s.getBool "WASM_LEGACY_EXCEPTIONS" then
      flags := flags ++ #["-mllvm", "-wasm-use-legacy-eh"]
    else
      flags := flags ++ #["-mllvm", "-wasm-use-legacy-eh=0"]
  -- Upstream passes `-disable-lsr` unconditionally (`tools/building.py:128`, binaryen#1054)
  flags := flags ++ #["-mllvm", "-disable-lsr"]
  return flags

/--
Compute the complete Clang compilation flags (`tools/compile.py:get_cflags`).
Invokes ONLY LLVM `clang` / `clang++`.
-/
def getCflags (cfg : Config) (cache : Cache) (s : SettingsManager) (opts : EmccOptions)
    (isCxx : Bool) (userFlags : Array String) : Array String := Id.run do
  let mut flags : Array String := #[
    "-target", getTargetTriple s
  ]

  -- Exceptions (matching upstream `tools/compile.py:38-41`)
  if s.getBool "WASM_EXCEPTIONS" then
    if !userFlags.contains "-fwasm-exceptions" then
      flags := flags.push "-fwasm-exceptions"
  else if s.getInt "DISABLE_EXCEPTION_CATCHING" != 0 then
    if !userFlags.contains "-fexceptions" then
      flags := flags.push "-fignore-exceptions"
  else
    flags := flags.push "-femscripten-exceptions"

  if s.getBool "INLINING_LIMIT" then
    flags := flags.push "-fno-inline-functions"

  -- Threading & Shared Memory (matching upstream `tools/compile.py:46-54`)
  if s.getBool "PTHREADS" then
    if !userFlags.contains "-pthread" then
      flags := flags.push "-pthread"
  else if s.getBool "SHARED_MEMORY" || s.getBool "WASM_WORKERS" then
    if !userFlags.contains "-matomics" then
      flags := flags.push "-matomics"
    if !userFlags.contains "-mbulk-memory" then
      flags := flags.push "-mbulk-memory"

  -- Dynamic linking / PIC (matching upstream `tools/compile.py:55-64`:
  -- only pass `-fvisibility=default` for relocatable/PIC code!)
  if (s.getBool "MAIN_MODULE" || s.getBool "SIDE_MODULE") && !userFlags.contains "-fPIC" then
    flags := flags.push "-fPIC"
  if s.getBool "MAIN_MODULE" || s.getBool "SIDE_MODULE" || s.getBool "LINKABLE" || userFlags.contains "-fPIC" then
    if !userFlags.any (·.startsWith "-fvisibility") then
      flags := flags.push "-fvisibility=default"

  -- LLVM backend flags (`tools/compile.py:66-67`)
  flags := flags ++ getLlvmBackendFlags s

  -- Sysroot (`tools/compile.py:77`)
  flags := flags.push ("--sysroot=" ++ cache.getSysroot.toString)

  -- Feature macros (`tools/compile.py:79-86`)
  if s.getBool "EMSCRIPTEN_TRACING" then
    flags := flags.push "-D__EMSCRIPTEN_TRACING__=1"
  if s.getBool "PTHREADS" || s.getBool "SHARED_MEMORY" || s.getBool "WASM_WORKERS" then
    flags := flags.push "-D__EMSCRIPTEN_SHARED_MEMORY__=1"
  if s.getBool "WASM_WORKERS" then
    flags := flags.push "-D__EMSCRIPTEN_WASM_WORKERS__=1"

  -- Ports include dirs (`tools/compile.py:88`)
  flags := flags ++ portsAddCflags cache s opts.usePorts

  -- SIMD (Wasm SIMD + x86 SSE/AVX & ARM NEON emulation flags, `tools/compile.py:96-127`)
  if userFlags.any (fun a => a == "-msimd128" || a.startsWith "-msse" || a.startsWith "-mavx" || a == "-mfpu=neon") then
    if !userFlags.contains "-msimd128" && !userFlags.contains "-mrelaxed-simd" then
      flags := flags.push "-msimd128"
  if userFlags.any (fun a => a.startsWith "-msse" || a.startsWith "-mavx" || a == "-mfpu=neon") then
    flags := flags.push "-D__SSE__=1"
    if userFlags.any (fun a => a == "-msse2" || a == "-msse3" || a == "-mssse3" || a == "-msse4.1" || a == "-msse4.2" || a.startsWith "-mavx") then
      flags := flags.push "-D__SSE2__=1"
    if userFlags.any (fun a => a == "-msse3" || a == "-mssse3" || a == "-msse4.1" || a == "-msse4.2" || a.startsWith "-mavx") then
      flags := flags.push "-D__SSE3__=1"
    if userFlags.any (fun a => a == "-mssse3" || a == "-msse4.1" || a == "-msse4.2" || a.startsWith "-mavx") then
      flags := flags.push "-D__SSSE3__=1"
    if userFlags.any (fun a => a == "-msse4.1" || a == "-msse4.2" || a.startsWith "-mavx") then
      flags := flags.push "-D__SSE4_1__=1"
    if userFlags.any (fun a => a == "-msse4.2" || a.startsWith "-mavx") then
      flags := flags.push "-D__SSE4_2__=1"
    if userFlags.any (fun a => a.startsWith "-mavx") then
      flags := flags.push "-D__AVX__=1"
    if userFlags.contains "-mavx2" then
      flags := flags.push "-D__AVX2__=1"
    if userFlags.contains "-mfpu=neon" then
      flags := flags.push "-D__ARM_NEON__=1"

  -- Sysroot compat & fake-SDL include dirs (`tools/compile.py:129-135`)
  if !userFlags.contains "-nostdinc" then
    if s.getInt "USE_SDL" != 2 && !opts.usePorts.any (fun p => p.startsWith "sdl2" || p.startsWith "sdl3") then
      flags := flags ++ #["-Xclang", "-iwithsysroot/include/fakesdl"]
    flags := flags ++ #["-Xclang", "-iwithsysroot/include/compat"]

  -- Optimization level (only add if not already in userFlags!)
  let hasUserOpt := userFlags.any (fun a => a == "-O0" || a == "-O1" || a == "-O2" || a == "-O3" || a == "-Os" || a == "-Oz" || a == "-Og")
  if !hasUserOpt then
    let optLevel := s.getInt "OPT_LEVEL"
    let shrinkLevel := s.getInt "SHRINK_LEVEL"
    if optLevel > 0 || shrinkLevel > 0 then
      if shrinkLevel >= 2 then flags := flags.push "-Oz"
      else if shrinkLevel == 1 then flags := flags.push "-Os"
      else flags := flags.push s!"-O{optLevel}"

  -- Debug info (only if not already in userFlags)
  if !userFlags.any (fun a => a == "-g" || a.startsWith "-g") then
    let debugLevel := s.getInt "DEBUG_LEVEL"
    if debugLevel >= 3 then flags := flags.push "-g"
    else if debugLevel == 2 then flags := flags.push "-g1"

  -- LTO
  if !userFlags.any (·.startsWith "-flto") then
    match opts.lto with
    | some "thin" => flags := flags.push "-flto=thin"
    | some "full" => flags := flags.push "-flto=full"
    | some other => flags := flags.push s!"-flto={other}"
    | none => pure ()

  -- Sanitizers
  if !opts.sanitize.isEmpty && !userFlags.any (·.startsWith "-fsanitize=") then
    flags := flags.push ("-fsanitize=" ++ ",".intercalate opts.sanitize.toList)
  if s.getBool "USE_ASAN" && !userFlags.contains "-fno-omit-frame-pointer" then
    flags := flags.push "-fno-omit-frame-pointer"

  let _ := cfg; let _ := isCxx
  return flags

/--
Filter user compiler args to strip flags that only belong to `wasm-ld` or Emscripten's driver
before passing to LLVM `clang`.
-/
def filterCompileArgs (args : Array String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut i : Nat := 0
  while i < args.size do
    let a := args[i]!
    if a == "-Wl" || a.startsWith "-Wl," || a == "-L" || a.startsWith "-L" ||
       a == "-l" || a.startsWith "-l" || a == "-Xlinker" ||
       a == "-o" || a.startsWith "-o" ||
       a == "--js-library" || a.startsWith "--js-library=" ||
       a == "-rpath" || a == "--rpath" || a == "-shared" || a == "-r" ||
       a == "-nostdlib" || a == "-nodefaultlibs" || a == "-nostartfiles" ||
       a == "-nostdlib++" || a == "-nolibc" then
      if a == "-L" || a == "-l" || a == "-Xlinker" || a == "-rpath" || a == "-o" || a == "--js-library" then
        i := i + 2
      else
        i := i + 1
    else if a == "-msse" || a == "-msse2" || a == "-msse3" || a == "-mssse3" ||
            a == "-msse4.1" || a == "-msse4.2" || a == "-mavx" || a == "-mavx2" ||
            a == "-mfpu=neon" || a == "-c" || a == "-S" || a == "-E" || a == "-fsyntax-only" then
      i := i + 1
    else
      out := out.push a
      i := i + 1
  return out

/--
Compile a single source file (`.c`, `.cpp`, `.S`, `.ll`, etc.) to an object file (or `-S`/`-E` output)
using ONLY LLVM `clang`/`clang++`.
-/
def compileSourceFile (cfg : Config) (cache : Cache) (s : SettingsManager) (opts : EmccOptions)
    (srcFile : System.FilePath) (outFile : System.FilePath)
    (extraClangArgs : Array String) (forceCxx : Bool := false) : IO Unit := do
  ensureSysroot cfg cache
  let portHdrFlags ← portsPrepareHeaders cfg cache s opts.usePorts
  let isCxx := forceCxx || isCxxSourceFile srcFile.toString
  let compiler := cfg.clangTool isCxx
  let baseFlags := getCflags cfg cache s opts isCxx extraClangArgs ++ portHdrFlags
  let filteredUser := filterCompileArgs extraClangArgs

  let modeFlag : Array String :=
    if opts.dashE then #["-E"]
    else if opts.syntaxOnly then #["-fsyntax-only"]
    else if opts.dashS then #["-S"]
    else #["-c"]

  let mut cmdArgs := baseFlags ++ filteredUser ++ modeFlag ++ #[srcFile.toString]
  if !opts.syntaxOnly && !(opts.dashE && outFile.toString == "-") then
    cmdArgs := cmdArgs ++ #["-o", outFile.toString]

  -- Respect `EMCC_CFLAGS` env var if set
  if let some envCflags ← IO.getEnv "EMCC_CFLAGS" then
    let extra := (envCflags.splitOn " ").filter (!·.isEmpty) |>.toArray
    cmdArgs := cmdArgs ++ extra

  -- Respect `EM_COMPILER_WRAPPER` (e.g. `ccache` / `sccache`) if configured
  match cfg.compilerWrapper with
  | some w =>
    let wParts := (w.splitOn " ").filter (!·.isEmpty) |>.toArray
    if h : wParts.size > 0 then
      checkCall cfg wParts[0] ((wParts.extract 1 wParts.size).push compiler ++ cmdArgs)
    else
      checkCall cfg compiler cmdArgs
  | none =>
    checkCall cfg compiler cmdArgs

end LeanEmscripten
