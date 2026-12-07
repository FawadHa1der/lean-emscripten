import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Version
import LeanEmscripten.Config
import LeanEmscripten.Process
import LeanEmscripten.Settings
import LeanEmscripten.Cmdline
import LeanEmscripten.Cache

namespace LeanEmscripten

/-- Description of one Emscripten system library or CRT object file (mirrors `tools/system_libs.py:Library`). -/
structure SysLibSpec where
  name              : String       -- canonical family name (e.g. "libc", "libc++", "libmalloc", "crt1")
  fileName          : String       -- exact resolved filename (e.g. "libc-mt-debug.a", "crt1.o")
  ext               : String := ".a"
  wholeArchive      : Bool := false
  neverForce        : Bool := false
  forceObjectFiles  : Bool := false
  srcDirs           : Array String := #[]
  srcFiles          : Array String := #[]
  includes          : Array String := #[]
  extraCflags       : Array String := #[]
  isCxx             : Bool := false
  deriving Repr, Inhabited

/-- Compute `-mt` / `-ww` / `` suffix and flags for `MTLibrary`. -/
private def mtSuffixAndFlags (s : SettingsManager) : String × Array String :=
  if s.getBool "PTHREADS" then ("-mt", #["-pthread"])
  else if s.getBool "SHARED_MEMORY" then ("-ww", #["-matomics", "-mbulk-memory", "-D__EMSCRIPTEN_WASM_WORKERS__=1"])
  else ("", #["-mthread-model", "single", "-fno-threadsafe-statics"])

/-- Compute exception-handling suffix and flags for `ExceptionLibrary`. -/
private def ehSuffixAndFlags (s : SettingsManager) : String × Array String :=
  if s.getBool "WASM_EXCEPTIONS" then
    if s.getBool "WASM_LEGACY_EXCEPTIONS" then
      ("-legacyexcept", #["-fwasm-exceptions", "-mllvm", "-wasm-use-legacy-eh"])
    else
      ("-wasmexcept", #["-fwasm-exceptions", "-mllvm", "-wasm-use-legacy-eh=0"])
  else if s.getInt "DISABLE_EXCEPTION_CATCHING" == 1 then
    ("-noexcept", #["-fno-exceptions"])
  else
    ("", #["-femscripten-exceptions"])

/-- Compute SjLj suffix and flags for `SjLjLibrary`. -/
private def sjljSuffixAndFlags (s : SettingsManager) : String × Array String :=
  if s.getStr "SUPPORT_LONGJMP" == "wasm" then
    if s.getBool "WASM_LEGACY_EXCEPTIONS" then
      ("-legacysjlj", #["-mllvm", "-wasm-enable-sjlj", "-mllvm", "-wasm-use-legacy-eh", "-D__WASM_SJLJ__"])
    else
      ("-wasmsjlj", #["-mllvm", "-wasm-enable-sjlj", "-mllvm", "-wasm-use-legacy-eh=0", "-D__WASM_SJLJ__"])
  else
    ("", #["-mllvm", "-enable-emscripten-sjlj"])

/-- Build the exact resolved `SysLibSpec` table for all 39 concrete upstream Emscripten system libraries! -/
def getUsableSystemLibraries (s : SettingsManager) : Std.HashMap String SysLibSpec := Id.run do
  let (mtSuf, mtFlags) := mtSuffixAndFlags s
  let (ehSuf, ehFlags) := ehSuffixAndFlags s
  let (sjljSuf, sjljFlags) := sjljSuffixAndFlags s
  let isDebug := s.getBool "ASSERTIONS"
  let dbgSuf := if isDebug then "-debug" else ""
  let dbgFlags : Array String := if isDebug then #[] else #["-DNDEBUG"]
  let isAsan := s.getBool "USE_ASAN"
  let asanSuf := if isAsan then "-asan" else ""
  let asanFlags : Array String := if isAsan then #["-fsanitize=address"] else #[]

  let muslIncludes : Array String := #[
    "system/lib/libc/musl/src/internal",
    "system/lib/libc/musl/src/include",
    "system/lib/libc/musl/arch/emscripten",
    "system/lib/libc/musl/arch/generic",
    "system/lib/libc/musl/include",
    "system/lib/pthread"
  ]
  let muslFlags : Array String := #[
    "-std=c99", "-D_XOPEN_SOURCE=700", "-Wno-dangling-else", "-Wno-ignored-attributes",
    "-Wno-bitwise-op-parentheses", "-Wno-logical-op-parentheses", "-Wno-shift-op-parentheses",
    "-Wno-string-plus-int", "-Wno-unknown-pragmas", "-Wno-shift-count-overflow",
    "-Wno-return-type", "-Wno-macro-redefined", "-Wno-unused-result", "-Wno-pointer-sign"
  ]

  -- Malloc variant filename
  let mallocName := s.getStr "MALLOC"
  let mallocBase :=
    if mallocName == "emmalloc" || mallocName.startsWith "emmalloc-" then "lib" ++ mallocName
    else "libdlmalloc"
  let mallocDbgSuf :=
    if mallocName.endsWith "memvalidate" || mallocName.endsWith "verbose" then ""
    else dbgSuf
  let mallocTraceSuf := if s.getBool "EMSCRIPTEN_TRACING" then "-tracing" else ""

  -- libGL suffix order: [-mt|-ww][-emu][-webgl2][-ofb][-full_es3][-getprocaddr]
  let glSuf := mtSuf ++
    (if s.getBool "LEGACY_GL_EMULATION" then "-emu" else "") ++
    (if s.getInt "MAX_WEBGL_VERSION" >= 2 then "-webgl2" else "") ++
    (if s.getBool "OFFSCREEN_FRAMEBUFFER" then "-ofb" else "") ++
    (if s.getBool "FULL_ES3" then "-full_es3" else "") ++
    (if s.getBool "GL_ENABLE_GET_PROC_ADDRESS" then "-getprocaddr" else "")

  -- libstandalonewasm suffix order: [-mt|-ww][-nocatch][-memgrow][-pure]
  let saSuf := mtSuf ++
    (if s.getInt "DISABLE_EXCEPTION_CATCHING" == 1 then "-nocatch" else "") ++
    (if s.getBool "ALLOW_MEMORY_GROWTH" then "-memgrow" else "") ++
    (if s.getBool "PURE_WASI" then "-pure" else "")

  -- libc++abi debug flag includes EXCEPTION_STACK_TRACES
  let cxxAbiDbg := isDebug || s.getBool "EXCEPTION_STACK_TRACES"
  let cxxAbiDbgSuf := if cxxAbiDbg then "-debug" else ""

  let specs : Array SysLibSpec := #[
    -- 1. libemcc: [-legacysjlj|-wasmsjlj][-mt|-ww]
    { name := "libemcc", fileName := s!"libemcc{sjljSuf}{mtSuf}.a",
      forceObjectFiles := true, srcDirs := #["system/lib/libc/emscripten"],
      extraCflags := #["-fno-builtin"] ++ sjljFlags ++ mtFlags },
    -- 2. libclang_rt.builtins: [-mt|-ww]
    { name := "libclang_rt.builtins", fileName := s!"libclang_rt.builtins{mtSuf}.a",
      forceObjectFiles := true, srcDirs := #["system/lib/compiler-rt/lib/builtins"],
      extraCflags := #["-fno-builtin", "-fvisibility=hidden"] ++ mtFlags },
    -- 3. libclang_rt.profile: [-mt|-ww]
    { name := "libclang_rt.profile", fileName := s!"libclang_rt.profile{mtSuf}.a",
      neverForce := true, forceObjectFiles := true,
      srcDirs := #["system/lib/compiler-rt/lib/profile"], extraCflags := mtFlags },
    -- 4. libnoexit
    { name := "libnoexit", fileName := "libnoexit.a",
      srcFiles := #["system/lib/libc/atexit_dummy.c"] },
    -- 5. libllvmlibc
    { name := "libllvmlibc", fileName := s!"libllvmlibc{mtSuf}{asanSuf}{dbgSuf}.a",
      neverForce := true, extraCflags := mtFlags ++ asanFlags ++ dbgFlags },
    -- 6. libc: [-mt|-ww][-asan][-debug]
    { name := "libc", fileName := s!"libc{mtSuf}{asanSuf}{dbgSuf}.a",
      includes := muslIncludes,
      srcDirs := #["system/lib/libc/musl/src/string", "system/lib/libc/musl/src/stdlib",
                   "system/lib/libc/musl/src/stdio", "system/lib/libc/musl/src/math",
                   "system/lib/libc/musl/src/ctype", "system/lib/libc/musl/src/errno",
                   "system/lib/libc/musl/src/time", "system/lib/libc/musl/src/unistd",
                   "system/lib/libc/musl/src/fcntl", "system/lib/libc/musl/src/stat",
                   "system/lib/libc/musl/src/exit", "system/lib/libc/musl/src/env",
                   "system/lib/libc/musl/src/misc", "system/lib/libc/musl/src/internal",
                   "system/lib/libc/musl/src/locale", "system/lib/libc/musl/src/multibyte",
                   "system/lib/libc/musl/src/network", "system/lib/libc/musl/src/signal",
                   "system/lib/libc/musl/src/thread", "system/lib/libc/musl/src/mman",
                   "system/lib/libc/musl/src/prng", "system/lib/libc/musl/src/regex",
                   "system/lib/libc/musl/src/search", "system/lib/libc/musl/src/select",
                   "system/lib/libc/musl/src/termios", "system/lib/libc/musl/src/dirent",
                   "system/lib/libc/musl/src/complex", "system/lib/libc/musl/src/fenv",
                   "system/lib/libc/musl/src/conf", "system/lib/libc/musl/src/crypt",
                   "system/lib/libc/musl/src/ipc", "system/lib/libc/musl/src/linux",
                   "system/lib/libc/musl/src/passwd", "system/lib/libc/musl/src/process",
                   "system/lib/libc/musl/src/sched", "system/lib/libc/musl/src/temp",
                   "system/lib/libc"],
      extraCflags := muslFlags ++ mtFlags ++ asanFlags ++ dbgFlags },
    -- 7. libc_optz
    { name := "libc_optz", fileName := s!"libc_optz{mtSuf}{asanSuf}{dbgSuf}.a",
      includes := muslIncludes, extraCflags := muslFlags ++ mtFlags ++ asanFlags ++ dbgFlags },
    -- 8. libprintf_long_double
    { name := "libprintf_long_double", fileName := s!"libprintf_long_double{mtSuf}{asanSuf}{dbgSuf}.a",
      includes := muslIncludes, srcFiles := #["system/lib/libc/musl/src/stdio/vfprintf.c"],
      extraCflags := #["-DEMSCRIPTEN_PRINTF_LONG_DOUBLE"] ++ muslFlags ++ mtFlags ++ asanFlags ++ dbgFlags },
    -- 9. libwasm_workers: [-debug][-mt]
    { name := "libwasm_workers", fileName := s!"libwasm_workers{dbgSuf}{if s.getBool "PTHREADS" then "-mt" else ""}.a",
      wholeArchive := true, includes := muslIncludes,
      srcDirs := #["system/lib/wasm_worker"], extraCflags := muslFlags ++ dbgFlags },
    -- 10. libsockets: [-mt|-ww]
    { name := "libsockets", fileName := s!"libsockets{mtSuf}.a",
      includes := muslIncludes, srcDirs := #["system/lib/sockets"], extraCflags := muslFlags ++ mtFlags },
    -- 11. libsockets_proxy: [-mt|-ww]
    { name := "libsockets_proxy", fileName := s!"libsockets_proxy{mtSuf}.a",
      srcDirs := #["system/lib/websocket"], extraCflags := mtFlags },
    -- 12..15. CRT object files (.o)
    { name := "crt1", fileName := "crt1.o", ext := ".o", forceObjectFiles := true,
      srcFiles := #["system/lib/libc/crt1.c"] },
    { name := "crt1_reactor", fileName := "crt1_reactor.o", ext := ".o", forceObjectFiles := true,
      srcFiles := #["system/lib/libc/crt1_reactor.c"] },
    { name := "crt1_proxy_main", fileName := "crt1_proxy_main.o", ext := ".o", forceObjectFiles := true,
      srcFiles := #["system/lib/libc/crt1_proxy_main.c"] },
    { name := "crtbegin-mt", fileName := "crtbegin-mt.o", ext := ".o", forceObjectFiles := true,
      srcFiles := #["system/lib/libc/crtbegin.c"], extraCflags := #["-pthread"] },
    -- 16. libc++abi: [-debug][-mt|-ww][-noexcept|-legacyexcept|-wasmexcept]
    { name := "libc++abi", fileName := s!"libc++abi{cxxAbiDbgSuf}{mtSuf}{ehSuf}.a",
      isCxx := true, srcDirs := #["system/lib/libcxxabi/src"],
      includes := #["system/lib/libcxxabi/include", "system/lib/libcxx/include"],
      extraCflags := #["-std=c++20", "-D_LIBCPP_BUILDING_LIBRARY"] ++ ehFlags ++ mtFlags ++ (if cxxAbiDbg then #[] else #["-DNDEBUG"]) },
    -- 17. libc++: [-debug][-mt|-ww][-noexcept|-legacyexcept|-wasmexcept]
    { name := "libc++", fileName := s!"libc++{dbgSuf}{mtSuf}{ehSuf}.a",
      isCxx := true, srcDirs := #["system/lib/libcxx/src"],
      includes := #["system/lib/libcxx/include", "system/lib/libcxxabi/include"],
      extraCflags := #["-std=c++26", "-Oz", "-D_LIBCPP_BUILDING_LIBRARY"] ++ ehFlags ++ mtFlags ++ dbgFlags },
    -- 18. libunwind: [-mt|-ww][-noexcept|-legacyexcept|-wasmexcept]
    { name := "libunwind", fileName := s!"libunwind{mtSuf}{ehSuf}.a",
      forceObjectFiles := true, srcDirs := #["system/lib/libunwind/src"],
      includes := #["system/lib/libunwind/include"], extraCflags := ehFlags ++ mtFlags },
    -- 19. libmalloc
    { name := "libmalloc", fileName := s!"{mallocBase}{mtSuf}{mallocDbgSuf}{mallocTraceSuf}.a",
      forceObjectFiles := true, srcFiles := #["system/lib/dlmalloc.c", "system/lib/sbrk.c"],
      extraCflags := mtFlags ++ dbgFlags },
    -- 20. libmimalloc
    { name := "libmimalloc", fileName := s!"libmimalloc{mtSuf}.a",
      forceObjectFiles := true, srcDirs := #["system/lib/mimalloc/src"],
      includes := #["system/lib/mimalloc/include"], extraCflags := mtFlags },
    -- 21. libal
    { name := "libal", fileName := "libal.a", srcFiles := #["system/lib/al.c"] },
    -- 22. libGL
    { name := "libGL", fileName := s!"libGL{glSuf}.a", srcDirs := #["system/lib/gl"], extraCflags := mtFlags },
    -- 23. libembind
    { name := "libembind", fileName := s!"libembind{mtSuf}{if s.getBool "USE_RTTI" then "-rtti" else ""}.a",
      neverForce := true, isCxx := true, srcDirs := #["system/lib/embind"],
      extraCflags := #["-std=c++20"] ++ mtFlags },
    -- 24. libfetch
    { name := "libfetch", fileName := s!"libfetch{mtSuf}.a",
      neverForce := true, srcDirs := #["system/lib/fetch"], extraCflags := mtFlags },
    -- 25. libstb_image
    { name := "libstb_image", fileName := "libstb_image.a",
      neverForce := true, srcDirs := #["system/lib/stb_image"] },
    -- 26..28. libwasmfs family
    { name := "libwasmfs", fileName := s!"libwasmfs{mtSuf}{asanSuf}{dbgSuf}{if s.getBool "CASE_INSENSITIVE_FS" then "-icase" else ""}.a",
      isCxx := true, srcDirs := #["system/lib/wasmfs"], extraCflags := mtFlags ++ asanFlags ++ dbgFlags },
    { name := "libwasmfs_no_fs", fileName := "libwasmfs_no_fs.a",
      isCxx := true, srcFiles := #["system/lib/wasmfs/no_fs.cpp"] },
    { name := "libwasmfs_noderawfs", fileName := "libwasmfs_noderawfs.a",
      isCxx := true, srcFiles := #["system/lib/wasmfs/noderawfs_root.cpp"] },
    -- 29. libhtml5
    { name := "libhtml5", fileName := "libhtml5.a", srcDirs := #["system/lib/html5"] },
    -- 30..35. Sanitizer libraries
    { name := "libclang_rt.ubsan_minimal", fileName := s!"libclang_rt.ubsan_minimal{mtSuf}.a",
      neverForce := true, forceObjectFiles := true, isCxx := true,
      srcDirs := #["system/lib/compiler-rt/lib/ubsan_minimal"], extraCflags := mtFlags },
    { name := "libclang_rt.sanitizer_common", fileName := s!"libclang_rt.sanitizer_common{mtSuf}.a",
      neverForce := true, forceObjectFiles := true, isCxx := true,
      srcDirs := #["system/lib/compiler-rt/lib/sanitizer_common"], extraCflags := mtFlags },
    { name := "libclang_rt.ubsan", fileName := s!"libclang_rt.ubsan{mtSuf}.a",
      neverForce := true, forceObjectFiles := true, isCxx := true,
      srcDirs := #["system/lib/compiler-rt/lib/ubsan"], extraCflags := mtFlags },
    { name := "libclang_rt.lsan_common", fileName := s!"libclang_rt.lsan_common{mtSuf}.a",
      neverForce := true, forceObjectFiles := true, isCxx := true,
      srcDirs := #["system/lib/compiler-rt/lib/lsan"], extraCflags := mtFlags },
    { name := "libclang_rt.lsan", fileName := s!"libclang_rt.lsan{mtSuf}.a",
      neverForce := true, forceObjectFiles := true, isCxx := true,
      srcDirs := #["system/lib/compiler-rt/lib/lsan"], extraCflags := mtFlags },
    { name := "libclang_rt.asan", fileName := s!"libclang_rt.asan{mtSuf}.a",
      neverForce := true, forceObjectFiles := true, isCxx := true,
      srcDirs := #["system/lib/compiler-rt/lib/asan"], extraCflags := mtFlags },
    -- 36. libstandalonewasm
    { name := "libstandalonewasm", fileName := s!"libstandalonewasm{saSuf}.a",
      forceObjectFiles := true, includes := muslIncludes,
      srcDirs := #["system/lib/standalone"], extraCflags := muslFlags ++ mtFlags },
    -- 37. libjsmath
    { name := "libjsmath", fileName := "libjsmath.a", srcDirs := #["system/lib/jsmath"] },
    -- 38. libstubs
    { name := "libstubs", fileName := s!"libstubs{dbgSuf}.a",
      srcDirs := #["system/lib/libc"], extraCflags := dbgFlags },
    -- 39. libopenmp
    { name := "libopenmp", fileName := "libopenmp.a",
      neverForce := true, srcDirs := #["system/lib/openmp"], extraCflags := #["-O3", "-pthread"] }
  ]

  let mut m : Std.HashMap String SysLibSpec := {}
  for sp in specs do
    m := m.insert sp.name sp
  return m

/-- Format linker flag for a `SysLibSpec`: absolute path for `.o`, `-l<stem>` for `.a`. -/
def SysLibSpec.getLinkFlag (spec : SysLibSpec) (cache : Cache) (s : SettingsManager) (opts : EmccOptions) : String :=
  if spec.ext == ".a" && spec.fileName.startsWith "lib" then
    let withoutLib := strDrop spec.fileName 3
    "-l" ++ strDropEnd withoutLib 2
  else
    (cache.getLibName s opts spec.fileName).toString

/-- Install system headers into `<cache>/sysroot/include` and generate `emscripten/version.h` (`ensure_sysroot`). -/
def ensureSysroot (cfg : Config) (cache : Cache) : IO Unit := do
  let stamp := cache.getPath "sysroot_install.stamp"
  if ← isRegularFile stamp then return
  if cache.frozenCache then return
  let _ ← cache.get "sysroot_install.stamp" (what := "system headers") fun target => do
    let sysroot := cache.getSysroot
    let incDir := sysroot / "include"
    safeEnsureDirs incDir
    safeEnsureDirs (sysroot / "lib" / "pkgconfig")
    safeEnsureDirs (sysroot / "bin")
    let copyIfExists (relSrc : String) (dst : System.FilePath) : IO Unit := do
      let sp := cfg.pathFromRoot relSrc
      if ← sp.pathExists then copyDirRecursive sp dst
    copyIfExists "system/include" incDir
    copyIfExists "system/lib/compiler-rt/include" incDir
    copyIfExists "system/lib/libunwind/include" incDir
    copyIfExists "system/lib/libc/musl/arch/generic/bits" (incDir / "bits")
    copyIfExists "system/lib/libc/musl/arch/emscripten/bits" (incDir / "bits")
    copyIfExists "system/lib/libc/musl/include" incDir
    copyIfExists "system/lib/libcxx/include" (incDir / "c++" / "v1")
    copyIfExists "system/lib/libcxxabi/include" (incDir / "c++" / "v1")
    copyIfExists "system/lib/mimalloc/include" incDir
    copyIfExists "system/lib/openmp/include" incDir
    copyIfExists "system/lib/pkgconfig" (sysroot / "lib" / "pkgconfig")
    copyIfExists "system/bin" (sysroot / "bin")
    -- Generate `emscripten/version.h`
    let verDir := incDir / "emscripten"
    safeEnsureDirs verDir
    let verH :=
      s!"#define __EMSCRIPTEN_major__ {emscriptenVersionMajor}\n" ++
      s!"#define __EMSCRIPTEN_minor__ {emscriptenVersionMinor}\n" ++
      s!"#define __EMSCRIPTEN_tiny__ {emscriptenVersionTiny}\n"
    IO.FS.writeFile (verDir / "version.h") verH
    IO.FS.writeFile target "x"

/-- Clean environment overlay stripping host compiler vars when building system libraries. -/
private def cleanBuildEnv : EnvOverlay := #[
  ("CPATH", none), ("C_INCLUDE_PATH", none), ("CPLUS_INCLUDE_PATH", none),
  ("OBJC_INCLUDE_PATH", none), ("CFLAGS", none), ("CXXFLAGS", none),
  ("LDFLAGS", none), ("EMCC_CFLAGS", none), ("EMCC_AUTODEBUG", none),
  ("EMCC_FORCE_STDLIBS", none), ("EMMAKEN_JUST_CONFIGURE", none)
]

/-- Collect C/C++ source files for a `SysLibSpec` relative to `emscriptenRoot`. -/
private partial def collectSourceFiles (cfg : Config) (spec : SysLibSpec) : IO (Array System.FilePath) := do
  let mut out : Array System.FilePath := #[]
  for f in spec.srcFiles do
    let p := cfg.pathFromRoot f
    if ← isRegularFile p then out := out.push p
  for d in spec.srcDirs do
    let dp := cfg.pathFromRoot d
    if ← dp.pathExists then
      let entries ← dp.readDir
      for e in entries do
        if ← isRegularFile e.path then
          let ext := getFileSuffix e.fileName
          if ext == ".c" || ext == ".cpp" || ext == ".cc" || ext == ".S" then
            out := out.push e.path
  return out

/--
Ensure a single `SysLibSpec` exists in `cache`, building it on-demand from `system/` C/C++
sources with LLVM `clang`/`clang++` + `llvm-ar` if not already cached!
-/
def buildSystemLib (cfg : Config) (cache : Cache) (s : SettingsManager) (opts : EmccOptions)
    (spec : SysLibSpec) (force : Bool := false) : IO System.FilePath := do
  let libRel := Cache.getLibDirRelative s opts ++ "/" ++ spec.fileName
  cache.get libRel (what := s!"system library: {spec.fileName}") (force := force) fun outPath => do
    ensureSysroot cfg cache
    let sources ← collectSourceFiles cfg spec
    if sources.isEmpty then
      -- Create empty archive if no local sources matched
      if spec.ext == ".a" then
        checkCall cfg (cfg.llvmTool "llvm-ar") #["rcs", outPath.toString] none cleanBuildEnv
      else
        throw (IO.userError s!"no source files found for system library '{spec.name}'")
      return

    let targetTriple := if s.getBool "MEMORY64" then "wasm64-unknown-emscripten" else "wasm32-unknown-emscripten"
    let mut baseFlags : Array String := #[
      "-target", targetTriple,
      "--sysroot=" ++ cache.getSysroot.toString,
      "-O2", "-g", "-fno-unroll-loops", "-Wno-everything"
    ]
    if let some lto := opts.lto then
      if !spec.forceObjectFiles then
        baseFlags := baseFlags.push ("-flto=" ++ lto)
    if s.getBool "MAIN_MODULE" || s.getBool "SIDE_MODULE" then
      baseFlags := baseFlags ++ #["-fPIC", "-fvisibility=default", "-DEMSCRIPTEN_DYNAMIC_LINKING"]
    for inc in spec.includes do
      baseFlags := baseFlags.push ("-I" ++ (cfg.pathFromRoot inc).toString)
    baseFlags := baseFlags ++ spec.extraCflags

    if spec.ext == ".o" then
      let src := sources[0]!
      let compiler := cfg.clangTool spec.isCxx
      checkCall cfg compiler (baseFlags ++ #["-c", src.toString, "-o", outPath.toString]) none cleanBuildEnv
    else
      let tmpDir ← IO.FS.createTempDir
      try
        let mut objs : Array String := #[]
        let mut idx : Nat := 0
        for src in sources do
          let ext := getFileSuffix src.toString
          let useCxx := spec.isCxx || ext == ".cpp" || ext == ".cc"
          let compiler := cfg.clangTool useCxx
          let stem := unsuffixedBasename src.toString
          let objPath := tmpDir / s!"{stem}_{idx}.o"
          idx := idx + 1
          checkCall cfg compiler (baseFlags ++ #["-c", src.toString, "-o", objPath.toString]) none cleanBuildEnv
          objs := objs.push objPath.toString
        -- Sort object files with `vmlock` first (matching upstream `objectfile_sort_key`!)
        let sortedObjs := objs.qsort fun a b =>
          let ka := if pathBasename a |>.startsWith "vmlock" then "AAA_" ++ a else a
          let kb := if pathBasename b |>.startsWith "vmlock" then "AAA_" ++ b else b
          ka < kb
        checkCall cfg (cfg.llvmTool "llvm-ar") (#["crs", outPath.toString] ++ sortedObjs) none cleanBuildEnv
      finally
        removeRecursive tmpDir

/--
Compute exact ordered list of system libraries & `--whole-archive` link flags
(mirrors `tools/system_libs.py:get_libs_to_link` & `calculate`).
-/
def calculateSystemLibs (cfg : Config) (cache : Cache) (s : SettingsManager) (opts : EmccOptions)
    : IO (Array String) := do
  if opts.nostdlib then return #[]
  let usable := getUsableSystemLibraries s
  let mut selected : Array (SysLibSpec × Bool) := #[]

  let addLib (name : String) (whole : Bool := false) (cur : Array (SysLibSpec × Bool)) : Array (SysLibSpec × Bool) :=
    match usable.get? name with
    | some sp => cur.push (sp, whole || sp.wholeArchive)
    | none => cur

  -- Startfiles (unless -nostartfiles)
  if !opts.nostartfiles then
    if s.getBool "PTHREADS" then
      selected := addLib "crtbegin-mt" false selected
    if !s.getBool "SIDE_MODULE" then
      if s.getBool "STANDALONE_WASM" then
        if s.getBool "EXPECT_MAIN" then
          selected := addLib "crt1" false selected
        else
          selected := addLib "crt1_reactor" false selected
      else if s.getBool "PROXY_TO_PTHREAD" then
        selected := addLib "crt1_proxy_main" false selected

  -- SIDE_MODULE only needs compiler-rt builtins (+ profile)
  if s.getBool "SIDE_MODULE" then
    if !opts.nodefaultlibs then
      selected := addLib "libclang_rt.builtins" false selected
      if opts.profile then selected := addLib "libclang_rt.profile" false selected
  else if !opts.nodefaultlibs then
    if s.getBool "AUTO_NATIVE_LIBRARIES" then
      selected := addLib "libGL" false selected
      selected := addLib "libal" false selected
      selected := addLib "libhtml5" false selected
    if s.getBool "JS_MATH" then
      selected := addLib "libjsmath" false selected
    if opts.openmp then
      selected := addLib "libopenmp" false selected
    if opts.profile then
      selected := addLib "libclang_rt.profile" false selected
    if s.getBool "PRINTF_LONG_DOUBLE" then
      selected := addLib "libprintf_long_double" false selected
    if s.getInt "SHRINK_LEVEL" >= 2 && !s.getBool "LINKABLE" then
      selected := addLib "libc_optz" false selected
    if s.getBool "STANDALONE_WASM" then
      selected := addLib "libstandalonewasm" false selected
    if s.getBool "ALLOW_UNIMPLEMENTED_SYSCALLS" then
      selected := addLib "libstubs" false selected
    if !opts.nolibc then
      if !s.getBool "EXIT_RUNTIME" then
        selected := addLib "libnoexit" false selected
      selected := addLib "libc" false selected
      let mallocKind := s.getStr "MALLOC"
      if mallocKind == "mimalloc" then
        selected := addLib "libmimalloc" false selected
      else if mallocKind != "none" then
        selected := addLib "libmalloc" false selected
    selected := addLib "libemcc" false selected
    selected := addLib "libclang_rt.builtins" false selected
    if s.getBool "LINK_AS_CXX" && !opts.nostdlibxx then
      selected := addLib "libc++" false selected
    if (s.getBool "LINK_AS_CXX" && !opts.nostdlibxx) || !opts.sanitize.isEmpty then
      selected := addLib "libc++abi" false selected
    if s.getBool "WASM_EXCEPTIONS" then
      selected := addLib "libunwind" false selected
    if s.getBool "PROXY_POSIX_SOCKETS" then
      selected := addLib "libsockets_proxy" false selected
    else
      selected := addLib "libsockets" false selected
    if s.getBool "WASM_WORKERS" && !s.getBool "SINGLE_FILE" && !s.getBool "MAIN_MODULE" then
      selected := addLib "libwasm_workers" true selected
    if s.getBool "WASMFS" then
      if !s.getBool "FORCE_FILESYSTEM" then
        selected := addLib "libwasmfs_no_fs" false selected
      selected := addLib "libwasmfs" false selected

  -- Sanitizer libraries (added even with -nodefaultlibs)
  if !opts.sanitize.isEmpty || s.getBool "USE_ASAN" || s.getBool "USE_LSAN" || s.getInt "UBSAN_RUNTIME" > 0 then
    if s.getBool "USE_ASAN" then
      selected := addLib "libclang_rt.asan" true selected
    else if s.getBool "USE_LSAN" then
      selected := addLib "libclang_rt.lsan" true selected
    if s.getInt "UBSAN_RUNTIME" == 1 then
      selected := addLib "libclang_rt.ubsan_minimal" false selected
    else if s.getInt "UBSAN_RUNTIME" == 2 then
      selected := addLib "libclang_rt.ubsan" false selected
    if s.getBool "USE_ASAN" || s.getBool "USE_LSAN" then
      selected := addLib "libclang_rt.lsan_common" false selected
    selected := addLib "libclang_rt.sanitizer_common" false selected

  -- Ensure every selected library exists (using cached sysroot libs or building on-demand!)
  for (spec, _) in selected do
    let path := cache.getLibName s opts spec.fileName
    if !(← isRegularFile path) then
      let _ ← buildSystemLib cfg cache s opts spec

  -- Emit link flags with `--whole-archive ... --no-whole-archive` grouping
  let mut flags : Array String := #[]
  let isLinkableOrSide := s.getBool "LINKABLE" || s.getBool "SIDE_MODULE"
  if s.getBool "SIDE_MODULE" && s.getBool "LINKABLE" && !selected.isEmpty then
    flags := flags.push "--no-whole-archive"

  let mut inWhole := false
  for (spec, needWhole) in selected do
    let flag := spec.getLinkFlag cache s opts
    if isLinkableOrSide then
      flags := flags.push flag
    else
      if needWhole && !inWhole then
        flags := flags.push "--whole-archive"
        inWhole := true
      else if !needWhole && inWhole then
        flags := flags.push "--no-whole-archive"
        inWhole := false
      flags := flags.push flag
  if inWhole then
    flags := flags.push "--no-whole-archive"

  return flags

end LeanEmscripten
