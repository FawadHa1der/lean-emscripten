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
  excludes          : Array String := #[]
  includes          : Array String := #[]
  extraCflags       : Array String := #[]
  isCxx             : Bool := false
  deriving Repr, Inhabited

/-- Compute `-mt` / `-ww` / `` suffix and flags for `MTLibrary`. -/
def mtSuffixAndFlags (s : SettingsManager) : String × Array String :=
  if s.getBool "PTHREADS" then ("-mt", #["-pthread", "-D__EMSCRIPTEN_SHARED_MEMORY__=1"])
  else if s.getBool "SHARED_MEMORY" then ("-ww", #["-matomics", "-mbulk-memory", "-D__EMSCRIPTEN_SHARED_MEMORY__=1", "-D__EMSCRIPTEN_WASM_WORKERS__=1"])
  else ("", #["-mthread-model", "single", "-fno-threadsafe-statics"])

/-- Compute exception-handling suffix and flags for `ExceptionLibrary`. -/
def ehSuffixAndFlags (s : SettingsManager) : String × Array String :=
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
def sjljSuffixAndFlags (s : SettingsManager) : String × Array String :=
  if s.getStr "SUPPORT_LONGJMP" == "wasm" then
    if s.getBool "WASM_LEGACY_EXCEPTIONS" then
      ("-legacysjlj", #["-mllvm", "-wasm-enable-sjlj", "-mllvm", "-wasm-use-legacy-eh", "-D__WASM_SJLJ__"])
    else
      ("-wasmsjlj", #["-mllvm", "-wasm-enable-sjlj", "-mllvm", "-wasm-use-legacy-eh=0", "-D__WASM_SJLJ__"])
  else
    ("", #["-mllvm", "-enable-emscripten-sjlj"])

/-- Pure `libembind` compile flags (exact upstream `tools/system_libs.py:2030-2035`, fixes `#50`). -/
def libembindExtraCflags (useRtti : Bool) (mtFlags : Array String) : Array String :=
  #["-std=c++20"] ++
  (if !useRtti then #["-fno-rtti", "-DEMSCRIPTEN_HAS_UNBOUND_TYPE_NAMES=0"] else #[]) ++
  mtFlags

/-- Pure `libstandalonewasm` compile flags (exact upstream `tools/system_libs.py:2245-2273`, fixes `#50`). -/
def libstandalonewasmExtraCflags (memGrow isPure nocatch : Bool)
    (muslFlags mtFlags : Array String) : Array String :=
  #["-Os", "-fno-builtin", "-DNDEBUG", "-DEMSCRIPTEN_STANDALONE_WASM"] ++
  (if memGrow then #["-DEMSCRIPTEN_MEMORY_GROWTH"] else #[]) ++
  (if isPure then #["-DEMSCRIPTEN_PURE_WASI"] else #[]) ++
  (if nocatch then #["-DEMSCRIPTEN_NOCATCH"] else #[]) ++
  muslFlags ++ mtFlags

/-- Single-threaded musl thread/C11 source files included in non-pthreads, non-wasm-worker `libc` (`tools/system_libs.py:1284-1307`, fixes `#50`). -/
def libcSingleThreadedMuslThreadFiles : Array String := #[
  "system/lib/libc/musl/src/thread/pthread_self.c",
  "system/lib/libc/musl/src/thread/pthread_cleanup_push.c",
  "system/lib/libc/musl/src/thread/pthread_getconcurrency.c",
  "system/lib/libc/musl/src/thread/pthread_getcpuclockid.c",
  "system/lib/libc/musl/src/thread/pthread_getschedparam.c",
  "system/lib/libc/musl/src/thread/pthread_setschedprio.c",
  "system/lib/libc/musl/src/thread/pthread_setconcurrency.c",
  "system/lib/libc/musl/src/thread/default_attr.c",
  "system/lib/libc/musl/src/thread/call_once.c",
  "system/lib/libc/musl/src/thread/sem_destroy.c",
  "system/lib/libc/musl/src/thread/sem_init.c",
  "system/lib/libc/musl/src/thread/cnd_broadcast.c",
  "system/lib/libc/musl/src/thread/cnd_destroy.c",
  "system/lib/libc/musl/src/thread/cnd_init.c",
  "system/lib/libc/musl/src/thread/cnd_signal.c",
  "system/lib/libc/musl/src/thread/cnd_timedwait.c",
  "system/lib/libc/musl/src/thread/cnd_wait.c",
  "system/lib/libc/musl/src/thread/mtx_destroy.c",
  "system/lib/libc/musl/src/thread/mtx_init.c",
  "system/lib/libc/musl/src/thread/mtx_lock.c",
  "system/lib/libc/musl/src/thread/mtx_timedlock.c",
  "system/lib/libc/musl/src/thread/mtx_trylock.c",
  "system/lib/libc/musl/src/thread/mtx_unlock.c",
  "system/lib/libc/musl/src/thread/pthread_attr_destroy.c",
  "system/lib/libc/musl/src/thread/pthread_attr_get.c",
  "system/lib/libc/musl/src/thread/pthread_attr_init.c",
  "system/lib/libc/musl/src/thread/pthread_attr_setdetachstate.c",
  "system/lib/libc/musl/src/thread/pthread_attr_setguardsize.c",
  "system/lib/libc/musl/src/thread/pthread_attr_setinheritsched.c",
  "system/lib/libc/musl/src/thread/pthread_attr_setschedparam.c",
  "system/lib/libc/musl/src/thread/pthread_attr_setschedpolicy.c",
  "system/lib/libc/musl/src/thread/pthread_attr_setscope.c",
  "system/lib/libc/musl/src/thread/pthread_attr_setstack.c",
  "system/lib/libc/musl/src/thread/pthread_attr_setstacksize.c",
  "system/lib/libc/musl/src/thread/pthread_barrierattr_destroy.c",
  "system/lib/libc/musl/src/thread/pthread_barrierattr_init.c",
  "system/lib/libc/musl/src/thread/pthread_barrierattr_setpshared.c",
  "system/lib/libc/musl/src/thread/pthread_condattr_destroy.c",
  "system/lib/libc/musl/src/thread/pthread_condattr_init.c",
  "system/lib/libc/musl/src/thread/pthread_condattr_setclock.c",
  "system/lib/libc/musl/src/thread/pthread_condattr_setpshared.c",
  "system/lib/libc/musl/src/thread/pthread_getattr_np.c",
  "system/lib/libc/musl/src/thread/pthread_mutexattr_destroy.c",
  "system/lib/libc/musl/src/thread/pthread_mutexattr_init.c",
  "system/lib/libc/musl/src/thread/pthread_mutexattr_setprotocol.c",
  "system/lib/libc/musl/src/thread/pthread_mutexattr_setpshared.c",
  "system/lib/libc/musl/src/thread/pthread_mutexattr_setrobust.c",
  "system/lib/libc/musl/src/thread/pthread_mutexattr_settype.c",
  "system/lib/libc/musl/src/thread/pthread_rwlockattr_destroy.c",
  "system/lib/libc/musl/src/thread/pthread_rwlockattr_init.c",
  "system/lib/libc/musl/src/thread/pthread_rwlockattr_setpshared.c",
  "system/lib/libc/musl/src/thread/pthread_setattr_default_np.c",
  "system/lib/libc/musl/src/thread/pthread_spin_destroy.c",
  "system/lib/libc/musl/src/thread/pthread_spin_init.c",
  "system/lib/libc/musl/src/thread/pthread_spin_lock.c",
  "system/lib/libc/musl/src/thread/pthread_spin_trylock.c",
  "system/lib/libc/musl/src/thread/pthread_spin_unlock.c",
  "system/lib/libc/musl/src/thread/thrd_create.c",
  "system/lib/libc/musl/src/thread/thrd_exit.c",
  "system/lib/libc/musl/src/thread/thrd_join.c",
  "system/lib/libc/musl/src/thread/thrd_sleep.c",
  "system/lib/libc/musl/src/thread/thrd_yield.c",
  "system/lib/libc/musl/src/thread/tss_create.c",
  "system/lib/libc/musl/src/thread/tss_delete.c",
  "system/lib/libc/musl/src/thread/tss_set.c"
]

/-- Basenames of `libc` libcall objects that must never be compiled as LTO bitcode (`tools/system_libs.py:1127-1197`, `#16`). -/
def libcNonLtoBasenames : Std.HashSet String := Std.HashSet.ofList [
  "fmin.c", "fminf.c", "fminl.c", "fmax.c", "fmaxf.c", "fmaxl.c",
  "fmod.c", "fmodf.c", "fmodl.c", "logf.c", "logf_data.c",
  "log2f.c", "log2f_data.c", "log10.c", "log10f.c",
  "exp.c", "exp_data.c", "exp2.c", "exp2f.c", "exp2f_data.c",
  "exp10.c", "exp10f.c", "ldexp.c", "ldexpf.c", "ldexpl.c",
  "scalbn.c", "scalbnf.c", "__fpclassifyl.c",
  "__signbitl.c", "__signbitf.c", "__signbit.c",
  "__math_divzero.c", "__math_divzerof.c",
  "__math_oflow.c", "__math_oflowf.c",
  "__math_uflow.c", "__math_uflowf.c",
  "__math_invalid.c", "__math_invalidf.c", "__math_invalidl.c",
  "pow.c", "pow_data.c", "log.c", "log_data.c", "log2.c", "log2_data.c",
  "atexit.c",
  "emscripten_memcpy.c", "emscripten_memset.c", "emscripten_scan_stack.c",
  "emscripten_get_heap_size.c", "emscripten_memmove.c",
  "__towrite.c", "__overflow.c", "fwrite.c", "fputs.c", "getc.c",
  "fputc.c", "fgets.c", "putc.c", "putc_unlocked.c", "putchar.c",
  "putchar_unlocked.c", "printf.c", "puts.c", "__lockfile.c",
  "strlen.c", "__errno_location.c", "strerror.c"
]

/-- Build the ordered array of all 39 concrete upstream Emscripten system library specs. -/
def usableSystemLibrarySpecs (s : SettingsManager) : Array SysLibSpec := Id.run do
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

  -- Malloc variant filename & flags (exact upstream `tools/system_libs.py:1812-1851`, fixes `#50`)
  let mallocName := s.getStr "MALLOC"
  let mallocIsMemvalidate := strContainsSubstr mallocName "memvalidate"
  let mallocIsVerbose := strContainsSubstr mallocName "verbose"
  let mallocIsDebug := isDebug || mallocIsMemvalidate || mallocIsVerbose
  let mallocIsTracing := s.getBool "EMSCRIPTEN_TRACING"
  let mallocBase :=
    if mallocName == "emmalloc" || mallocName.startsWith "emmalloc-" then "lib" ++ mallocName
    else "libdlmalloc"
  let mallocDbgSuf :=
    if mallocIsDebug && !mallocIsMemvalidate && !mallocIsVerbose then "-debug"
    else ""
  let mallocTraceSuf := if mallocIsTracing then "-tracing" else ""

  -- libGL suffix order: [-mt|-ww][-emu][-webgl2][-ofb][-full_es3][-getprocaddr]
  let glSuf := mtSuf ++
    (if s.getBool "LEGACY_GL_EMULATION" then "-emu" else "") ++
    (if s.getInt "MAX_WEBGL_VERSION" >= 2 then "-webgl2" else "") ++
    (if s.getBool "OFFSCREEN_FRAMEBUFFER" then "-ofb" else "") ++
    (if s.getBool "FULL_ES3" then "-full_es3" else "") ++
    (if s.getBool "GL_ENABLE_GET_PROC_ADDRESS" then "-getprocaddr" else "")

  -- libstandalonewasm flags & suffix order: [-mt|-ww][-nocatch][-memgrow][-pure] (fixes `#50`)
  let saNocatch := s.getInt "DISABLE_EXCEPTION_CATCHING" == 1 && !s.getBool "WASM_EXCEPTIONS"
  let saMemGrow := s.getBool "ALLOW_MEMORY_GROWTH"
  let saIsPure := s.getBool "PURE_WASI" || s.getInt "GROWABLE_ARRAYBUFFERS" == 2
  let saSuf := mtSuf ++
    (if saNocatch then "-nocatch" else "") ++
    (if saMemGrow then "-memgrow" else "") ++
    (if saIsPure then "-pure" else "")

  -- libc++abi debug flag includes EXCEPTION_STACK_TRACES
  let cxxAbiDbg := isDebug || s.getBool "EXCEPTION_STACK_TRACES"
  let cxxAbiDbgSuf := if cxxAbiDbg then "-debug" else ""

  let specs : Array SysLibSpec := #[
    -- 1. libemcc: [-legacysjlj|-wasmsjlj][-mt|-ww]
    { name := "libemcc", fileName := s!"libemcc{sjljSuf}{mtSuf}.a",
      forceObjectFiles := true, includes := #["system/lib/libc"],
      srcFiles := #[
        "system/lib/libemcc/stack_ops.S", "system/lib/libemcc/stack_limits.S",
        "system/lib/libemcc/emscripten_setjmp.c", "system/lib/libemcc/emscripten_exception_builtins.c",
        "system/lib/libemcc/emscripten_tempret.s", "system/lib/libemcc/__c_longjmp.S",
        "system/lib/libemcc/__trap.c"
      ],
      extraCflags := #["-DNDEBUG", "-fno-builtin"] ++ sjljFlags ++ mtFlags },
    -- 2. libclang_rt.builtins: [-mt|-ww] (matches upstream tools/system_libs.py:982-1016)
    { name := "libclang_rt.builtins", fileName := s!"libclang_rt.builtins{mtSuf}.a",
      forceObjectFiles := true, includes := #["system/lib/libc"],
      srcDirs := #["system/lib/compiler-rt/lib/builtins"],
      excludes := #[
        "gcc_personality_v0.c", "emutls.c",
        "extendbfsf2.c", "truncdfbf2.c", "truncxfbf2.c", "truncsfbf2.c", "trunctfbf2.c",
        "crtbegin.c", "crtend.c",
        "divxc3.c", "extendhfxf2.c", "extendxftf2.c", "fixxfdi.c", "fixxfti.c",
        "fixunsxfdi.c", "fixunsxfsi.c", "fixunsxfti.c", "floatdixf.c", "floattixf.c",
        "floatundixf.c", "floatuntixf.c", "mulxc3.c", "powixf2.c", "trunctfxf2.c", "truncxfhf2.c"
      ],
      extraCflags := #["-DNDEBUG", "-fno-builtin", "-fvisibility=hidden"] ++ mtFlags },
    -- 3. libclang_rt.profile: [-mt|-ww]
    { name := "libclang_rt.profile", fileName := s!"libclang_rt.profile{mtSuf}.a",
      neverForce := true, forceObjectFiles := true,
      includes := #["system/lib/libc", "system/lib/compiler-rt/include"],
      srcDirs := #["system/lib/compiler-rt/lib/profile"], extraCflags := mtFlags },
    -- 4. libnoexit
    { name := "libnoexit", fileName := "libnoexit.a",
      srcFiles := #["system/lib/libc/atexit_dummy.c"] },
    -- 5. libllvmlibc
    { name := "libllvmlibc", fileName := s!"libllvmlibc{mtSuf}{asanSuf}{dbgSuf}.a",
      neverForce := true, extraCflags := mtFlags ++ asanFlags ++ dbgFlags },
    -- 6. libc: [-mt|-ww][-asan][-debug] (matches upstream tools/system_libs.py:1096-1435)
    { name := "libc", fileName := s!"libc{mtSuf}{asanSuf}{dbgSuf}.a",
      includes := muslIncludes ++ #["system/lib/libc", "system/lib/pthread"],
      srcDirs := #[
        "system/lib/libc/musl/src/string", "system/lib/libc/musl/src/stdlib",
        "system/lib/libc/musl/src/stdio", "system/lib/libc/musl/src/math",
        "system/lib/libc/musl/src/ctype", "system/lib/libc/musl/src/errno",
        "system/lib/libc/musl/src/unistd", "system/lib/libc/musl/src/fcntl",
        "system/lib/libc/musl/src/stat", "system/lib/libc/musl/src/exit",
        "system/lib/libc/musl/src/env", "system/lib/libc/musl/src/misc",
        "system/lib/libc/musl/src/internal", "system/lib/libc/musl/src/locale",
        "system/lib/libc/musl/src/multibyte", "system/lib/libc/musl/src/network",
        "system/lib/libc/musl/src/mman", "system/lib/libc/musl/src/prng",
        "system/lib/libc/musl/src/regex", "system/lib/libc/musl/src/search",
        "system/lib/libc/musl/src/select", "system/lib/libc/musl/src/termios",
        "system/lib/libc/musl/src/dirent", "system/lib/libc/musl/src/complex",
        "system/lib/libc/musl/src/fenv", "system/lib/libc/musl/src/conf",
        "system/lib/libc/musl/src/crypt", "system/lib/libc/musl/src/process",
        "system/lib/libc/musl/src/temp", "system/lib/libc/compat"
      ] ++ (if s.getBool "PTHREADS" then #["system/lib/libc/musl/src/thread"] else #[]),
      srcFiles := #[
        "system/lib/libc/emscripten_console.c", "system/lib/libc/emscripten_fiber.c",
        "system/lib/libc/emscripten_get_heap_size.c", "system/lib/libc/emscripten_memcpy.c",
        "system/lib/libc/emscripten_memmove.c", "system/lib/libc/emscripten_memset.c",
        "system/lib/libc/emscripten_mmap.c", "system/lib/libc/emscripten_scan_stack.c",
        "system/lib/libc/emscripten_time.c", "system/lib/libc/mktime.c",
        "system/lib/libc/kill.c", "system/lib/libc/lookup_name.c",
        "system/lib/libc/pthread_sigmask.c", "system/lib/libc/raise.c",
        "system/lib/libc/sigaction.c", "system/lib/libc/sigtimedwait.c",
        "system/lib/libc/wasi-helpers.c", "system/lib/libc/system.c",
        "system/lib/libc/musl/src/time/clock_gettime.c", "system/lib/libc/musl/src/time/clock_getres.c",
        "system/lib/libc/musl/src/time/clock_settime.c", "system/lib/libc/musl/src/time/clock.c",
        "system/lib/libc/musl/src/time/clock_nanosleep.c", "system/lib/libc/musl/src/time/nanosleep.c",
        "system/lib/libc/musl/src/time/difftime.c", "system/lib/libc/musl/src/time/gmtime.c",
        "system/lib/libc/musl/src/time/localtime.c", "system/lib/libc/musl/src/time/strftime.c",
        "system/lib/libc/musl/src/time/asctime.c", "system/lib/libc/musl/src/time/asctime_r.c",
        "system/lib/libc/musl/src/time/ctime.c", "system/lib/libc/musl/src/time/ctime_r.c",
        "system/lib/libc/musl/src/time/ftime.c", "system/lib/libc/musl/src/time/timespec_get.c",
        "system/lib/libc/musl/src/time/utime.c", "system/lib/libc/musl/src/time/__map_file.c",
        "system/lib/libc/musl/src/time/__tz.c", "system/lib/libc/musl/src/time/__utc.c",
        "system/lib/libc/musl/src/time/__tm_to_secs.c", "system/lib/libc/musl/src/time/__year_to_secs.c",
        "system/lib/libc/musl/src/time/__month_to_secs.c", "system/lib/libc/musl/src/time/wcsftime.c",
        "system/lib/libc/musl/src/legacy/getpagesize.c", "system/lib/libc/musl/src/legacy/err.c",
        "system/lib/libc/musl/src/legacy/euidaccess.c", "system/lib/libc/musl/src/legacy/getpass.c",
        "system/lib/libc/musl/src/linux/getdents.c", "system/lib/libc/musl/src/linux/gettid.c",
        "system/lib/libc/musl/src/linux/utimes.c", "system/lib/libc/musl/src/linux/statx.c",
        "system/lib/libc/musl/src/linux/wait4.c", "system/lib/libc/musl/src/linux/wait3.c",
        "system/lib/libc/musl/src/linux/epoll.c",
        "system/lib/libc/musl/src/malloc/reallocarray.c",
        "system/lib/libc/musl/src/sched/sched_yield.c",
        "system/lib/libc/musl/src/ldso/dladdr.c", "system/lib/libc/musl/src/ldso/dlerror.c",
        "system/lib/libc/musl/src/ldso/dlsym.c", "system/lib/libc/musl/src/ldso/dlclose.c",
        "system/lib/libc/musl/src/signal/block.c", "system/lib/libc/musl/src/signal/sigemptyset.c",
        "system/lib/libc/musl/src/signal/sigfillset.c", "system/lib/libc/musl/src/signal/sigaddset.c",
        "system/lib/libc/musl/src/signal/sigdelset.c", "system/lib/libc/musl/src/signal/sigismember.c",
        "system/lib/libc/musl/src/signal/sigisemptyset.c", "system/lib/libc/musl/src/signal/sigandset.c",
        "system/lib/libc/musl/src/signal/sigorset.c", "system/lib/libc/musl/src/signal/sigprocmask.c",
        "system/lib/libc/musl/src/signal/signal.c", "system/lib/libc/musl/src/signal/siginterrupt.c",
        "system/lib/libc/musl/src/signal/sigwait.c", "system/lib/libc/musl/src/signal/sigwaitinfo.c",
        "system/lib/libc/musl/src/signal/sigrtmax.c", "system/lib/libc/musl/src/signal/sigrtmin.c",
        "system/lib/libc/musl/src/signal/getitimer.c", "system/lib/libc/musl/src/signal/setitimer.c",
        "system/lib/libc/musl/src/signal/killpg.c"
      ] ++ (if s.getBool "PTHREADS" then #[
          "system/lib/pthread/library_pthread.c", "system/lib/pthread/em_task_queue.c",
          "system/lib/pthread/proxying.c", "system/lib/pthread/proxying_legacy.c",
          "system/lib/pthread/thread_mailbox.c", "system/lib/pthread/pthread_create.c",
          "system/lib/pthread/pthread_kill.c", "system/lib/pthread/emscripten_thread_init.c",
          "system/lib/pthread/emscripten_yield.c", "system/lib/pthread/thread_profiler.c"
        ] else if s.getBool "SHARED_MEMORY" then #[
          "system/lib/libc/emscripten_yield_stub.c",
          "system/lib/libc/musl/src/thread/__lock.c",
          "system/lib/libc/musl/src/thread/__wait.c",
          "system/lib/libc/musl/src/thread/lock_ptc.c"
        ] else #[
          "system/lib/libc/emscripten_yield_stub.c",
          "system/lib/pthread/library_pthread_stub.c", "system/lib/pthread/pthread_self_stub.c",
          "system/lib/pthread/proxying_stub.c"
        ] ++ libcSingleThreadedMuslThreadFiles) ++ (if s.getBool "PTHREADS" || s.getBool "SHARED_MEMORY" then #[
          "system/lib/pthread/emscripten_get_next_tid.c",
          "system/lib/pthread/emscripten_thread_state.S",
          "system/lib/pthread/emscripten_thread_primitives.c",
          "system/lib/pthread/emscripten_futex_wait.c",
          "system/lib/pthread/emscripten_futex_wake.c",
          "system/lib/pthread/emscripten_atomic_wait_suspending.c"
        ] else #[]) ++ (if s.getBool "MAIN_MODULE" || s.getBool "SIDE_MODULE" then #["system/lib/libc/dynlink.c"] else #[]),
      excludes := #[
        "memcpy.c", "memset.c", "memmove.c", "getaddrinfo.c", "getnameinfo.c",
        "res_query.c", "res_querydomain.c", "proto.c", "syscall.c", "popen.c", "pclose.c",
        "getgrouplist.c", "initgroups.c", "wordexp.c", "timer_create.c", "getauxval.c",
        "lookup_name.c", "fork.c", "vfork.c", "posix_spawn.c", "execve.c", "waitid.c",
        "system.c", "_Fork.c", "__reset_tls.c", "__init_tls.c", "__libc_start_main.c",
        "assert.c", "exit.c", "pow_small.c", "log_small.c", "log2_small.c",
        "accept.c", "accept4.c", "bind.c", "connect.c", "getpeername.c", "getsockname.c",
        "getsockopt.c", "listen.c", "recv.c", "recvfrom.c", "recvmsg.c", "send.c",
        "sendmsg.c", "sendto.c", "setsockopt.c", "shutdown.c", "socket.c", "socketpair.c",
        "freeaddrinfo.c", "gethostbyaddr.c", "gethostbyaddr_r.c", "gethostbyname.c",
        "gethostbyname_r.c", "gethostbyname2.c", "gethostbyname2_r.c", "in6addr_any.c",
        "in6addr_loopback.c",
        "clone.c", "pthread_create.c", "pthread_kill.c", "pthread_sigmask.c",
        "__set_thread_area.c", "synccall.c", "__syscall_cp.c", "__tls_get_addr.c",
        "__unmapself.c", "syscall_cp.c", "tls.c", "pthread_setname_np.c", "pthread_getname_np.c"
      ],
      extraCflags := #["-Os", "-fno-inline-functions", "-fno-builtin"] ++ muslFlags ++ mtFlags ++ asanFlags ++ dbgFlags },
    -- 7. libc_optz (matches tools/system_libs.py:1463-1487)
    { name := "libc_optz", fileName := s!"libc_optz{mtSuf}{asanSuf}{dbgSuf}.a",
      includes := muslIncludes,
      srcFiles := #[
        "system/lib/libc/musl/src/math/pow_small.c",
        "system/lib/libc/musl/src/math/log_small.c",
        "system/lib/libc/musl/src/math/log2_small.c",
        "system/lib/libc/musl/src/string/memcmp.c"
      ],
      extraCflags := #["-Os", "-fno-inline-functions", "-fno-builtin", "-DEMSCRIPTEN_OPTIMIZE_FOR_OZ"] ++ muslFlags ++ mtFlags ++ asanFlags ++ dbgFlags },
    -- 8. libprintf_long_double
    { name := "libprintf_long_double", fileName := s!"libprintf_long_double{mtSuf}{asanSuf}{dbgSuf}.a",
      includes := muslIncludes, srcFiles := #["system/lib/libc/musl/src/stdio/vfprintf.c"],
      extraCflags := #["-DEMSCRIPTEN_PRINTF_LONG_DOUBLE"] ++ muslFlags ++ mtFlags ++ asanFlags ++ dbgFlags },
    -- 9. libwasm_workers: [-debug][-mt]
    { name := "libwasm_workers", fileName := s!"libwasm_workers{dbgSuf}{if s.getBool "PTHREADS" then "-mt" else ""}.a",
      wholeArchive := true, includes := muslIncludes ++ #["system/lib/libc"],
      srcFiles := #[
        "system/lib/wasm_worker/library_wasm_worker.c",
        "system/lib/wasm_worker/wasm_worker_initialize.S",
        "system/lib/wasm_worker/audio_worklet.c"
      ],
      extraCflags := muslFlags ++ #[
        "-matomics", "-mbulk-memory", "-D__EMSCRIPTEN_WASM_WORKERS__=1",
        "-Wno-c23-extensions", "-Wno-tautological-pointer-compare"
      ] ++ (if s.getBool "PTHREADS" then #["-pthread"] else #[]) ++ dbgFlags },
    -- 10. libsockets: [-mt|-ww] (matches tools/system_libs.py:30-36, 1569-1577)
    { name := "libsockets", fileName := s!"libsockets{mtSuf}.a",
      includes := muslIncludes,
      srcFiles := #[
        "system/lib/libc/musl/src/network/socket.c",
        "system/lib/libc/musl/src/network/socketpair.c",
        "system/lib/libc/musl/src/network/shutdown.c",
        "system/lib/libc/musl/src/network/bind.c",
        "system/lib/libc/musl/src/network/connect.c",
        "system/lib/libc/musl/src/network/listen.c",
        "system/lib/libc/musl/src/network/accept.c",
        "system/lib/libc/musl/src/network/getsockname.c",
        "system/lib/libc/musl/src/network/getpeername.c",
        "system/lib/libc/musl/src/network/send.c",
        "system/lib/libc/musl/src/network/recv.c",
        "system/lib/libc/musl/src/network/sendto.c",
        "system/lib/libc/musl/src/network/recvfrom.c",
        "system/lib/libc/musl/src/network/sendmsg.c",
        "system/lib/libc/musl/src/network/recvmsg.c",
        "system/lib/libc/musl/src/network/getsockopt.c",
        "system/lib/libc/musl/src/network/setsockopt.c",
        "system/lib/libc/musl/src/network/freeaddrinfo.c",
        "system/lib/libc/musl/src/network/gethostbyaddr.c",
        "system/lib/libc/musl/src/network/gethostbyaddr_r.c",
        "system/lib/libc/musl/src/network/gethostbyname.c",
        "system/lib/libc/musl/src/network/gethostbyname_r.c",
        "system/lib/libc/musl/src/network/gethostbyname2.c",
        "system/lib/libc/musl/src/network/gethostbyname2_r.c",
        "system/lib/libc/musl/src/network/in6addr_any.c",
        "system/lib/libc/musl/src/network/in6addr_loopback.c",
        "system/lib/libc/musl/src/network/accept4.c"
      ],
      extraCflags := #["-Os", "-fno-builtin", "-Wno-shift-op-parentheses"] ++ muslFlags ++ mtFlags },
    -- 11. libsockets_proxy: [-mt|-ww]
    { name := "libsockets_proxy", fileName := s!"libsockets_proxy{mtSuf}.a",
      srcFiles := #["system/lib/websocket/websocket_to_posix_socket.c"], extraCflags := #["-Os"] ++ mtFlags },
    -- 12..15. CRT object files (.o)
    { name := "crt1", fileName := "crt1.o", ext := ".o", forceObjectFiles := true,
      srcFiles := #["system/lib/libc/crt1.c"] },
    { name := "crt1_reactor", fileName := "crt1_reactor.o", ext := ".o", forceObjectFiles := true,
      srcFiles := #["system/lib/libc/crt1_reactor.c"] },
    { name := "crt1_proxy_main", fileName := "crt1_proxy_main.o", ext := ".o", forceObjectFiles := true,
      includes := muslIncludes ++ #["system/lib/libc"],
      srcFiles := #["system/lib/libc/crt1_proxy_main.c"],
      extraCflags := muslFlags ++ #["-pthread"] },
    { name := "crtbegin-mt", fileName := "crtbegin-mt.o", ext := ".o", forceObjectFiles := true,
      includes := muslIncludes ++ #["system/lib/libc"],
      srcFiles := #["system/lib/pthread/emscripten_tls_init.c"],
      extraCflags := muslFlags ++ #["-pthread"] },
    -- 16. libc++abi: [-debug][-mt|-ww][-noexcept|-legacyexcept|-wasmexcept] (matches tools/system_libs.py:1648-1720)
    { name := "libc++abi", fileName := s!"libc++abi{cxxAbiDbgSuf}{mtSuf}{ehSuf}.a",
      isCxx := true,
      includes := #["system/lib/libcxx/src", "system/lib/libunwind/include"],
      srcFiles := #[
        "system/lib/libcxxabi/src/abort_message.cpp", "system/lib/libcxxabi/src/cxa_aux_runtime.cpp",
        "system/lib/libcxxabi/src/cxa_default_handlers.cpp", "system/lib/libcxxabi/src/cxa_demangle.cpp",
        "system/lib/libcxxabi/src/cxa_guard.cpp", "system/lib/libcxxabi/src/cxa_handlers.cpp",
        "system/lib/libcxxabi/src/cxa_virtual.cpp", "system/lib/libcxxabi/src/cxa_thread_atexit.cpp",
        "system/lib/libcxxabi/src/fallback_malloc.cpp", "system/lib/libcxxabi/src/stdlib_new_delete.cpp",
        "system/lib/libcxxabi/src/stdlib_exception.cpp", "system/lib/libcxxabi/src/stdlib_stdexcept.cpp",
        "system/lib/libcxxabi/src/stdlib_typeinfo.cpp", "system/lib/libcxxabi/src/private_typeinfo.cpp",
        "system/lib/libcxxabi/src/cxa_exception_js_utils.cpp"
      ] ++ (if s.getBool "WASM_EXCEPTIONS" then #[
          "system/lib/libcxxabi/src/cxa_exception_storage.cpp",
          "system/lib/libcxxabi/src/cxa_exception.cpp",
          "system/lib/libcxxabi/src/cxa_personality.cpp"
        ] else if s.getInt "DISABLE_EXCEPTION_CATCHING" == 1 then #[
          "system/lib/libcxxabi/src/cxa_noexception.cpp"
        ] else #[
          "system/lib/libcxxabi/src/cxa_exception_emscripten.cpp"
        ]),
      extraCflags := #[
        "-Oz", "-D_LIBCXXABI_USE_FUTEX", "-D_LIBCPP_BUILDING_LIBRARY",
        "-D_LIBCPP_AVAILABILITY_MINIMUM_HEADER_VERSION=23", "-D_LIBCXXABI_BUILDING_LIBRARY",
        "-DLIBCXXABI_NON_DEMANGLING_TERMINATE", "-std=c++23"
      ] ++ ehFlags ++ mtFlags ++
        (if !s.getBool "PTHREADS" && !s.getBool "SHARED_MEMORY" then #["-D_LIBCXXABI_HAS_NO_THREADS"] else #[]) ++
        (if s.getBool "WASM_EXCEPTIONS" then #[]
         else if s.getInt "DISABLE_EXCEPTION_CATCHING" == 1 then #["-D_LIBCXXABI_NO_EXCEPTIONS"]
         else #["-D__EMSCRIPTEN_EXCEPTIONS__", "-DLIBCXXABI_SILENT_TERMINATE"]) ++
        (if cxxAbiDbg then #[] else #["-DNDEBUG"]) },
    -- 17. libc++: [-debug][-mt|-ww][-noexcept|-legacyexcept|-wasmexcept] (matches tools/system_libs.py:1722-1765)
    { name := "libc++", fileName := s!"libc++{dbgSuf}{mtSuf}{ehSuf}.a",
      isCxx := true,
      srcDirs := #["system/lib/libcxx/src", "system/lib/libcxx/src/filesystem", "system/lib/libcxx/src/ryu", "system/lib/libcxx/src/experimental"],
      excludes := #[
        "xlocale_zos.cpp", "mbsnrtowcs.cpp", "wcsnrtombs.cpp", "int128_builtins.cpp", "libdispatch.cpp",
        "locale_win32.cpp", "thread_win32.cpp", "support.cpp", "compiler_rt_shims.cpp",
        "time_zone.cpp", "tzdb.cpp", "tzdb_list.cpp"
      ],
      includes := #["system/lib/libcxx/src", "system/lib/llvm-libc"],
      extraCflags := #[
        "-std=c++26", "-Oz", "-DLIBCXX_BUILDING_LIBCXXABI=1", "-D_LIBCPP_BUILDING_LIBRARY",
        "-D_LIBCPP_AVAILABILITY_MINIMUM_HEADER_VERSION=23", "-D_LIBCPP_DISABLE_VISIBILITY_ANNOTATIONS",
        "-D_LIBCPP_HAS_NO_PRAGMA_SYSTEM_HEADER", "-DLIBC_NAMESPACE=__llvm_libc"
      ] ++ ehFlags ++ mtFlags ++ dbgFlags },
    -- 18. libunwind: [-mt|-ww][-noexcept|-legacyexcept|-wasmexcept] (matches tools/system_libs.py:1766-1795)
    { name := "libunwind", fileName := s!"libunwind{mtSuf}{ehSuf}.a",
      forceObjectFiles := true, srcFiles := #["system/lib/libunwind/src/Unwind-wasm.c"],
      includes := #["system/lib/libunwind/include"],
      extraCflags := #["-Oz", "-D_LIBUNWIND_HIDE_SYMBOLS", "-DNDEBUG"] ++ ehFlags ++ mtFlags ++
        (if !s.getBool "PTHREADS" && !s.getBool "SHARED_MEMORY" then #["-D_LIBUNWIND_HAS_NO_THREADS"] else #[]) },
    -- 19. libmalloc (dlmalloc vs emmalloc[-debug|-memvalidate|-verbose], exact upstream `tools/system_libs.py:1800-1851`)
    { name := "libmalloc", fileName := s!"{mallocBase}{mtSuf}{mallocDbgSuf}{mallocTraceSuf}.a",
      forceObjectFiles := true, includes := #["system/lib/libc"],
      srcFiles := #[
        if mallocName == "emmalloc" || mallocName.startsWith "emmalloc-" then "system/lib/emmalloc.c" else "system/lib/dlmalloc.c",
        "system/lib/libc/sbrk.c"
      ],
      extraCflags := #["-fno-builtin", "-Wno-unused-function", "-Wno-unused-but-set-variable", "-Wno-unused-variable"] ++
        (if mallocIsMemvalidate then #["-DEMMALLOC_MEMVALIDATE"] else #[]) ++
        (if mallocIsVerbose then #["-DEMMALLOC_VERBOSE"] else #[]) ++
        (if mallocIsDebug then #["-UNDEBUG", "-DDLMALLOC_DEBUG"] else #["-DNDEBUG"]) ++
        (if mallocIsDebug && (mallocName == "emmalloc" || mallocName.startsWith "emmalloc-") then #["-DEMMALLOC_DEBUG"] else #[]) ++
        (if mallocIsTracing then #["-D__EMSCRIPTEN_TRACING__=1"] else #[]) ++
        mtFlags },
    -- 20. libmimalloc (exact upstream tools/system_libs.py:1881-1950; distinct archive when MIMALLOC_NEW_THROWS=1)
    { name := "libmimalloc",
      fileName := s!"libmimalloc{mtSuf}{if s.getBool "MIMALLOC_NEW_THROWS" then "-newthrows" else ""}.a",
      forceObjectFiles := true,
      includes := #["system/lib/mimalloc/include", "system/lib/libc"],
      srcDirs := #[
        "system/lib/mimalloc/src/alloc",
        "system/lib/mimalloc/src/arena",
        "system/lib/mimalloc/src/heap",
        "system/lib/mimalloc/src/profile",
        "system/lib/mimalloc/src/util"
      ],
      excludes := #["alloc-override.c", "free.c"],
      srcFiles := #[
        "system/lib/mimalloc/src/prim/os.c",
        "system/lib/mimalloc/src/prim/prim.c",
        "system/lib/mimalloc/src/prim/prim-tls.c",
        "system/lib/emmalloc.c",
        "system/lib/libc/sbrk.c"
      ],
      extraCflags := #[
        "-fno-builtin",
        "-Wno-unused-function",
        "-Wno-unused-but-set-variable",
        "-Wno-unused-variable",
        "-Wno-deprecated-pragma",
        "-DEMMALLOC_NO_STD_EXPORTS",
        "-DMI_ENABLE_LARGE_PAGES=0",
        "-DMI_ARENA_SLICE_SHIFT=(12+MI_SIZE_SHIFT)",
        "-DMI_MAX_ALIGN_SIZE=8",
        "-DMI_DEFAULT_ARENA_RESERVE=65536",
        "-DMI_MALLOC_OVERRIDE",
        "-DMI_DEBUG=0",
        "-DNDEBUG",
        "-DMI_LIBC_MUSL",
        "-DMI_USE_BUILTIN_THREAD_POINTER",
        "-DMI_FREE_USE_PAGEMAP=1",
        "-DMI_NO_GETENV",
        "-DMI_PROFILE=0",
        "-DMI_STATS=0"
      ] ++ mtFlags },
    -- 21. libal
    { name := "libal", fileName := "libal.a", srcFiles := #["system/lib/al.c"] },
    -- 22. libGL
    { name := "libGL", fileName := s!"libGL{glSuf}.a",
      srcFiles := #["system/lib/gl/gl.c", "system/lib/gl/webgl1.c", "system/lib/gl/libprocaddr.c", "system/lib/gl/webgl2.c"],
      extraCflags := #["-Oz", s!"-DMAX_WEBGL_VERSION={if s.getInt "MAX_WEBGL_VERSION" >= 2 then 2 else 1}"] ++
        (if s.getBool "LEGACY_GL_EMULATION" then #["-DLEGACY_GL_EMULATION=1"] else #[]) ++
        (if s.getBool "OFFSCREEN_FRAMEBUFFER" then #["-D__EMSCRIPTEN_OFFSCREEN_FRAMEBUFFER__"] else #[]) ++
        (if s.getBool "FULL_ES3" then #["-D__EMSCRIPTEN_FULL_ES3__"] else #[]) ++
        (if s.getBool "GL_ENABLE_GET_PROC_ADDRESS" then #["-DGL_ENABLE_GET_PROC_ADDRESS=1"] else #[]) ++
        mtFlags },
    -- 23. libembind (exact upstream `tools/system_libs.py:2022-2053`, fixes `#50`)
    { name := "libembind", fileName := s!"libembind{mtSuf}{if s.getBool "USE_RTTI" then "-rtti" else ""}.a",
      neverForce := true, isCxx := true, srcFiles := #["system/lib/embind/bind.cpp"],
      extraCflags := libembindExtraCflags (s.getBool "USE_RTTI") mtFlags },
    -- 24. libfetch
    { name := "libfetch", fileName := s!"libfetch{mtSuf}.a",
      neverForce := true, includes := #["system/lib/libc"],
      srcFiles := #["system/lib/fetch/emscripten_fetch.c"], extraCflags := mtFlags },
    -- 25. libstb_image
    { name := "libstb_image", fileName := "libstb_image.a",
      neverForce := true, includes := #["third_party"],
      srcFiles := #["system/lib/stb_image.c"] },
    -- 26..28. libwasmfs family (exact tools/system_libs.py:2073-2155)
    { name := "libwasmfs", fileName := s!"libwasmfs{mtSuf}{asanSuf}{dbgSuf}{if s.getBool "CASE_INSENSITIVE_FS" then "-icase" else ""}.a",
      isCxx := true, includes := #["system/lib/wasmfs", "system/lib/pthread"],
      srcFiles := #[
        "system/lib/wasmfs/backends/fetch_backend.cpp",
        "system/lib/wasmfs/backends/ignore_case_backend.cpp",
        "system/lib/wasmfs/backends/js_file_backend.cpp",
        "system/lib/wasmfs/backends/memory_backend.cpp",
        "system/lib/wasmfs/backends/node_backend.cpp",
        "system/lib/wasmfs/backends/opfs_backend.cpp",
        "system/lib/wasmfs/file.cpp",
        "system/lib/wasmfs/file_table.cpp",
        "system/lib/wasmfs/js_api.cpp",
        "system/lib/wasmfs/emscripten.cpp",
        "system/lib/wasmfs/paths.cpp",
        "system/lib/wasmfs/special_files.cpp",
        "system/lib/wasmfs/support.cpp",
        "system/lib/wasmfs/syscalls.cpp",
        "system/lib/wasmfs/wasmfs.cpp"
      ],
      extraCflags := #["-fno-exceptions", "-std=c++17"] ++ mtFlags ++ asanFlags ++ dbgFlags ++
        (if s.getBool "CASE_INSENSITIVE_FS" then #["-DWASMFS_CASE_INSENSITIVE"] else #[]) },
    { name := "libwasmfs_no_fs", fileName := "libwasmfs_no_fs.a",
      isCxx := false, srcFiles := #["system/lib/wasmfs/no_fs.c"] },
    { name := "libwasmfs_noderawfs", fileName := "libwasmfs_noderawfs.a",
      isCxx := true, includes := #["system/lib/wasmfs"],
      srcFiles := #["system/lib/wasmfs/backends/noderawfs_root.cpp"],
      extraCflags := #["-fno-exceptions", "-std=c++17"] },
    -- 29. libhtml5
    { name := "libhtml5", fileName := "libhtml5.a",
      includes := #["system/lib/libc"], srcDirs := #["system/lib/html5"],
      extraCflags := #["-Oz"] },
    -- 30..35. Sanitizer libraries (exact tools/system_libs.py:2168-2232)
    { name := "libclang_rt.ubsan_minimal", fileName := s!"libclang_rt.ubsan_minimal{mtSuf}.a",
      neverForce := true, forceObjectFiles := true, isCxx := true,
      includes := #["system/lib/compiler-rt/lib"],
      srcFiles := #["system/lib/compiler-rt/lib/ubsan_minimal/ubsan_minimal_handlers.cpp"],
      extraCflags := #["-fno-builtin", "-fno-exceptions"] ++ mtFlags },
    { name := "libclang_rt.sanitizer_common", fileName := s!"libclang_rt.sanitizer_common{mtSuf}.a",
      neverForce := true, forceObjectFiles := true, isCxx := true,
      includes := #["system/lib/compiler-rt/lib", "system/lib/libc"],
      srcDirs := #["system/lib/compiler-rt/lib/sanitizer_common"],
      excludes := #["sanitizer_common_nolibc.cpp"],
      extraCflags := #["-fno-builtin", "-fno-exceptions", "-D_LARGEFILE64_SOURCE", "-Wno-format"] ++ mtFlags },
    { name := "libclang_rt.ubsan", fileName := s!"libclang_rt.ubsan{mtSuf}.a",
      neverForce := true, forceObjectFiles := true, isCxx := true,
      includes := #["system/lib/compiler-rt/lib", "system/lib/libc"],
      srcDirs := #["system/lib/compiler-rt/lib/ubsan"],
      excludes := #["ubsan_diag_standalone.cpp"],
      extraCflags := #["-fno-builtin", "-fno-exceptions", "-DUBSAN_CAN_USE_CXXABI"] ++ mtFlags },
    { name := "libclang_rt.lsan_common", fileName := s!"libclang_rt.lsan_common{mtSuf}.a",
      neverForce := true, forceObjectFiles := true, isCxx := true,
      includes := #["system/lib/compiler-rt/lib", "system/lib/libc"],
      srcFiles := #[
        "system/lib/compiler-rt/lib/lsan/lsan_common.cpp",
        "system/lib/compiler-rt/lib/lsan/lsan_common_emscripten.cpp",
        "system/lib/compiler-rt/lib/lsan/lsan_common_linux.cpp",
        "system/lib/compiler-rt/lib/lsan/lsan_common_mac.cpp"
      ],
      extraCflags := #["-fno-builtin", "-fno-exceptions"] ++ mtFlags },
    { name := "libclang_rt.lsan", fileName := s!"libclang_rt.lsan{mtSuf}.a",
      neverForce := true, forceObjectFiles := true, isCxx := true,
      includes := #["system/lib/compiler-rt/lib", "system/lib/libc"],
      srcDirs := #["system/lib/compiler-rt/lib/lsan"],
      excludes := #["lsan_common.cpp", "lsan_common_mac.cpp", "lsan_common_linux.cpp", "lsan_common_emscripten.cpp"],
      extraCflags := #["-fno-builtin", "-fno-exceptions"] ++ mtFlags },
    { name := "libclang_rt.asan", fileName := s!"libclang_rt.asan{mtSuf}.a",
      neverForce := true, forceObjectFiles := true, isCxx := true,
      includes := #["system/lib/compiler-rt/lib", "system/lib/libc"],
      srcDirs := #["system/lib/compiler-rt/lib/asan"],
      extraCflags := #["-fno-builtin", "-fno-exceptions"] ++ mtFlags },
    -- 36. libstandalonewasm (exact upstream `tools/system_libs.py:2240-2315`, fixes `#50`)
    { name := "libstandalonewasm", fileName := s!"libstandalonewasm{saSuf}.a",
      forceObjectFiles := true, includes := muslIncludes ++ #["system/lib/libc"],
      srcFiles := #[
        "system/lib/standalone/standalone.c",
        "system/lib/standalone/standalone_wasm_stdio.c",
        "system/lib/standalone/__main_void.c",
        "system/lib/libc/musl/src/time/__secs_to_tm.c",
        "system/lib/libc/musl/src/time/__tz.c",
        "system/lib/libc/musl/src/time/__utc.c",
        "system/lib/libc/musl/src/time/gettimeofday.c",
        "system/lib/libc/musl/src/time/localtime_r.c",
        "system/lib/libc/musl/src/time/gmtime_r.c",
        "system/lib/libc/musl/src/time/mktime.c",
        "system/lib/libc/musl/src/time/strptime.c",
        "system/lib/libc/musl/src/time/timegm.c",
        "system/lib/libc/musl/src/time/time.c",
        "system/lib/libc/musl/src/exit/assert.c",
        "system/lib/libc/musl/src/exit/exit.c"
      ],
      extraCflags := libstandalonewasmExtraCflags saMemGrow saIsPure saNocatch muslFlags mtFlags },
    -- 37. libjsmath (matches tools/system_libs.py:2318-2326)
    { name := "libjsmath", fileName := "libjsmath.a",
      srcFiles := #["system/lib/jsmath.c"], extraCflags := #["-Os"] },
    -- 38. libstubs
    { name := "libstubs", fileName := s!"libstubs{dbgSuf}.a",
      includes := #["system/lib/libc/musl/src/include"],
      srcFiles := #["system/lib/libc/emscripten_syscall_stubs.c", "system/lib/libc/emscripten_libc_stubs.c"],
      extraCflags := dbgFlags },
    -- 39. libopenmp (matches tools/system_libs.py:2335-2371)
    { name := "libopenmp", fileName := "libopenmp.a",
      neverForce := true, isCxx := true,
      includes := #[
        "system/lib/openmp/src",
        "system/lib/openmp/src/i18n",
        "system/lib/openmp/src/thirdparty/ittnotify",
        "system/lib/openmp/prebuilt"
      ],
      srcFiles := #[
        "system/lib/openmp/src/kmp_adt.cpp", "system/lib/openmp/src/kmp_alloc.cpp",
        "system/lib/openmp/src/kmp_atomic.cpp", "system/lib/openmp/src/kmp_csupport.cpp",
        "system/lib/openmp/src/kmp_debug.cpp", "system/lib/openmp/src/kmp_device_env.cpp",
        "system/lib/openmp/src/kmp_itt.cpp", "system/lib/openmp/src/kmp_invoke_microtask.cpp",
        "system/lib/openmp/src/kmp_environment.cpp", "system/lib/openmp/src/kmp_error.cpp",
        "system/lib/openmp/src/kmp_global.cpp", "system/lib/openmp/src/kmp_i18n.cpp",
        "system/lib/openmp/src/kmp_io.cpp", "system/lib/openmp/src/kmp_runtime.cpp",
        "system/lib/openmp/src/kmp_settings.cpp", "system/lib/openmp/src/kmp_str.cpp",
        "system/lib/openmp/src/kmp_tasking.cpp", "system/lib/openmp/src/kmp_threadprivate.cpp",
        "system/lib/openmp/src/kmp_traits.cpp", "system/lib/openmp/src/kmp_utility.cpp",
        "system/lib/openmp/src/kmp_barrier.cpp", "system/lib/openmp/src/kmp_wait_release.cpp",
        "system/lib/openmp/src/kmp_affinity.cpp", "system/lib/openmp/src/kmp_dispatch.cpp",
        "system/lib/openmp/src/kmp_lock.cpp", "system/lib/openmp/src/kmp_sched.cpp",
        "system/lib/openmp/src/kmp_collapse.cpp", "system/lib/openmp/src/z_Linux_util.cpp",
        "system/lib/openmp/src/kmp_gsupport.cpp", "system/lib/openmp/src/kmp_taskdeps.cpp",
        "system/lib/openmp/src/kmp_cancel.cpp", "system/lib/openmp/src/kmp_ftn_cdecl.cpp",
        "system/lib/openmp/src/kmp_ftn_extra.cpp", "system/lib/openmp/src/kmp_version.cpp",
        "system/lib/openmp/src/z_Linux_asm.S"
      ],
      extraCflags := #[
        "-O3", "-DNDEBUG", "-pthread", "-D_GNU_SOURCE",
        "-U_GLIBCXX_ASSERTIONS", "-D_GLIBCXX_NO_ASSERTIONS",
        "-fno-exceptions", "-fno-rtti"
      ] }
  ]

  return specs

/-- Build the exact resolved `SysLibSpec` table for all 39 concrete upstream Emscripten system libraries! -/
def getUsableSystemLibraries (s : SettingsManager) : Std.HashMap String SysLibSpec := Id.run do
  let mut m : Std.HashMap String SysLibSpec := {}
  for sp in usableSystemLibrarySpecs s do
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

/-- Collect C/C++ source files for a `SysLibSpec` relative to `emscriptenRoot`, failing closed on missing files/dirs. -/
private def collectSourceFiles (cfg : Config) (spec : SysLibSpec) : IO (Array System.FilePath) := do
  let exclSet := Std.HashSet.ofList spec.excludes.toList
  let mut out : Array System.FilePath := #[]
  for f in spec.srcFiles do
    let p := cfg.pathFromRoot f
    if ← isRegularFile p then
      out := out.push p
    else
      throw (IO.userError s!"missing source file '{f}' for system library '{spec.name}' (expected at {p})")
  for d in spec.srcDirs do
    let dp := cfg.pathFromRoot d
    if !(← dp.pathExists) then
      throw (IO.userError s!"missing source directory '{d}' for system library '{spec.name}' (expected at {dp})")
    let entries ← dp.readDir
    for e in entries do
      if (← isRegularFile e.path) && !exclSet.contains e.fileName then
        let ext := getFileSuffix e.fileName
        if ext == ".c" || ext == ".S" || ext == ".s" || (spec.isCxx && (ext == ".cpp" || ext == ".cc")) then
          out := out.push e.path
  return out

/-- Strip C line (`//...`) and block (`/*...`) comment tails from a single line and trim trailing
ASCII whitespace (`' '`, `'\t'`, `'\r'`). Pure `List Char` for kernel-level proof reduction. -/
def stripCCommentsAndTrimEnd (cs : List Char) : List Char :=
  let rec strip : List Char → List Char
    | '/' :: '/' :: _ => []
    | '/' :: '*' :: _ => []
    | c :: rest => c :: strip rest
    | [] => []
  let rec dropEndWs : List Char → List Char
    | c :: rest =>
      if c == ' ' || c == '\t' || c == '\r' then dropEndWs rest else c :: rest
    | [] => []
  (dropEndWs (strip cs).reverse).reverse

/-- Check a single `List Char` line of `pthread_impl.h` for a pointer-typed `mailbox;` field
declaration (Emscripten ≤ 7.0.1, e.g. `em_task_queue* mailbox;`). Returns `false` for embedded
value-struct declarations (Emscripten ≥ 7.0.2, e.g. `em_thread_mailbox mailbox;`), comments,
and unrelated fields. -/
def pthreadMailboxCharsIsPointer (cs : List Char) : Bool :=
  let cleaned := stripCCommentsAndTrimEnd cs
  let r := cleaned.reverse
  let endsMailbox :=
    ";xobliam ".toList.isPrefixOf r || ";xobliam*".toList.isPrefixOf r
  endsMailbox && cleaned.contains '*'

/-- String wrapper around `pthreadMailboxCharsIsPointer`. -/
def pthreadMailboxLineIsPointer (rawLine : String) : Bool :=
  pthreadMailboxCharsIsPointer rawLine.toList

/-- Returns `true` iff `pthread_impl.h` declares `struct pthread`'s `mailbox` field as a pointer
rather than an embedded `em_thread_mailbox` struct by value. -/
def pthreadMailboxIsPointer (pthreadImplTxt : String) : Bool :=
  (pthreadImplTxt.toList.splitOn '\n').any pthreadMailboxCharsIsPointer

/-- Pure QED64 Patch 0049 / emscripten#28402 backport helper for `pthread_create.c`.
- Injects `if (!block) { return EAGAIN; }` only when the unchecked `emscripten_builtin_malloc` +
  `memset` sequence is present (Emscripten ≤ 7.0.1). On Emscripten ≥ 7.0.2 `if (!block)` is already
  upstream, so no patch or warning is emitted.
- Injects `if (!new->mailbox) { emscripten_builtin_free(block); return EAGAIN; }` ONLY when
  `pthreadImplTxt` positively declares `mailbox` as a pointer (`pthreadMailboxIsPointer`). On
  Emscripten ≥ 7.0.2 `struct pthread::mailbox` is an embedded `em_thread_mailbox` struct by value,
  so `!new->mailbox` is a hard C compile error (`invalid argument type 'em_thread_mailbox'`). -/
def patchPthreadCreate (rawTxt : String) (pthreadImplTxt : Option String := none)
    : String × Array String :=
  let blockAnchor :=
    "  unsigned char* block = emscripten_builtin_malloc(size);\n  memset(block, 0, zero_size);"
  let (afterBlock, w1) :=
    if strContainsSubstr rawTxt blockAnchor then
      (rawTxt.replace blockAnchor
        "  unsigned char* block = emscripten_builtin_malloc(size);\n  if (!block) {\n    return EAGAIN;\n  }\n  memset(block, 0, zero_size);",
       #[])
    else if !strContainsSubstr rawTxt "if (!block)" then
      (rawTxt, #["emcc: warning: built-in NULL-block patch anchor did not match"])
    else
      (rawTxt, #[])
  let mboxIsPtr := match pthreadImplTxt with
    | some hdr => pthreadMailboxIsPointer hdr
    | none => false
  if !mboxIsPtr then
    (afterBlock, w1)
  else
    let mboxAnchor := "  _emscripten_thread_mailbox_init(new);\n"
    if strContainsSubstr afterBlock mboxAnchor && !strContainsSubstr afterBlock "if (!new->mailbox)" then
      (afterBlock.replace mboxAnchor
        "  _emscripten_thread_mailbox_init(new);\n  if (!new->mailbox) {\n    emscripten_builtin_free(block);\n    return EAGAIN;\n  }\n",
       w1)
    else if !strContainsSubstr afterBlock "if (!new->mailbox)" then
      (afterBlock, w1.push "emcc: warning: built-in NULL-mailbox patch anchor did not match")
    else
      (afterBlock, w1)

/--
Pure helper for `-sMIMALLOC_NEW_THROWS=1` patching `mimalloc/src/alloc/alloc-override.c`.
Upstream Emscripten compiles `mimalloc` as plain C, so `alloc-override.c`'s `#elif (defined(__GNUC__) || defined(__clang__))`
block defines strong mangled C++ `operator new` symbols (`_Znwm`/`_Znam`/aligned) that call `mi_new` → `abort()` on OOM,
shadowing `libc++abi`'s standard throwing `operator new` (`std::bad_alloc`).
Disabling ONLY that C-mode C++ override block preserves every C allocator override (`malloc`, `calloc`, `realloc`, `free`,
`posix_memalign`, `aligned_alloc`) while letting `libc++abi`'s `stdlib_new_delete.cpp` invoke `std::get_new_handler()` and
throw `std::bad_alloc` on OOM.
-/
def patchMimallocAllocOverride (rawTxt : String) : Except String String :=
  let marker := "/* MIMALLOC_NEW_THROWS:"
  if strContainsSubstr rawTxt marker then
    .ok rawTxt
  else
    let anchor :=
      "#elif (defined(__GNUC__) || defined(__clang__))\n  // ------------------------------------------------------\n  // Override by defining the mangled C++ names of the operators (as"
    let replacement :=
      "#elif 0 /* MIMALLOC_NEW_THROWS: defer C++ operator new/delete to libc++abi so OOM throws std::bad_alloc */\n  // ------------------------------------------------------\n  // Override by defining the mangled C++ names of the operators (as"
    if strContainsSubstr rawTxt anchor then
      .ok (rawTxt.replace anchor replacement)
    else
      .error "MIMALLOC_NEW_THROWS=1: expected C++ operator new override anchor not found in mimalloc alloc-override.c"

/--
Canonical compiler flags ensuring byte-for-byte reproducible system-library objects and LTO
bitcode across differing host working directories, SDK paths, secondary caches, and temp dirs
(fixes upstream `emscripten#28305`). Directly proved in `Proofs/ConfigAndPorts.lean`.
-/
def syslibReproducibleFlags (emscriptenRoot cacheRoot : System.FilePath)
    (tmpDir? : Option System.FilePath := none) : Array String :=
  #[
    "-fdebug-compilation-dir=/emsdk/emscripten",
    s!"-ffile-prefix-map={emscriptenRoot}=/emsdk/emscripten",
    s!"-ffile-prefix-map={cacheRoot}=/emsdk/cache"
  ] ++
  match tmpDir? with
  | some td => #[s!"-ffile-prefix-map={td}=/emsdk/emscripten"]
  | none => #[]

/-- Strip a leading `root/` prefix from `path` so Clang receives canonical relative source paths
    when invoked with `cwd := some root` (keeping LTO bitcode `ModuleID` host-independent). -/
def relativizeUnderRoot (root path : String) : String :=
  let pfx := if root.endsWith "/" then root else root ++ "/"
  if path.startsWith pfx then strDrop path pfx.length else path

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
      throw (IO.userError s!"no source files found for system library '{spec.name}' under {cfg.emscriptenRoot}")

    let targetTriple := if s.getBool "MEMORY64" then "wasm64-unknown-emscripten" else "wasm32-unknown-emscripten"
    let mut baseFlags : Array String := #[
      "-target", targetTriple,
      "--sysroot=" ++ cache.getSysroot.toString
    ] ++ syslibReproducibleFlags cfg.emscriptenRoot cache.rootDir ++ #[
      "-DEMSCRIPTEN", "-D__EMSCRIPTEN__",
      "-Xclang", "-iwithsysroot/include/compat",
      "-mllvm", "-disable-lsr",
      "-O2", "-g", "-fno-unroll-loops", "-Wno-everything"
    ]
    if let some lto := opts.lto then
      if !spec.forceObjectFiles then
        baseFlags := baseFlags.push ("-flto=" ++ lto)
    if s.getBool "MAIN_MODULE" || s.getBool "SIDE_MODULE" || s.getBool "RELOCATABLE" then
      baseFlags := baseFlags ++ #["-fPIC", "-fvisibility=default", "-DEMSCRIPTEN_DYNAMIC_LINKING"]
    for inc in spec.includes do
      baseFlags := baseFlags.push ("-I" ++ (cfg.pathFromRoot inc).toString)
    baseFlags := baseFlags ++ spec.extraCflags

    if spec.ext == ".o" then
      let some src := sources[0]?
        | throw (IO.userError s!"no source file found for system object '{spec.name}'")
      let compiler := cfg.clangTool spec.isCxx
      let srcArg := relativizeUnderRoot cfg.emscriptenRoot.toString src.toString
      checkCall cfg compiler (baseFlags ++ #["-c", srcArg, "-o", outPath.toString]) (some cfg.emscriptenRoot) cleanBuildEnv
    else
      let tmpDir ← IO.FS.createTempDir
      try
        let tmpReproFlag := s!"-ffile-prefix-map={tmpDir}=/emsdk/emscripten"
        let baseFlagsWithTmp := baseFlags.push tmpReproFlag
        let mut jobs : Array SubprocJob := Array.mkEmpty sources.size
        let mut objs : Array String := Array.mkEmpty sources.size
        let mut idx : Nat := 0
        for src in sources do
          let ext := getFileSuffix src.toString
          let useCxx := spec.isCxx || ext == ".cpp" || ext == ".cc"
          let compiler := cfg.clangTool useCxx
          let stem := unsuffixedBasename src.toString
          let objPath := tmpDir / s!"{stem}_{idx}.o"
          -- Apply upstream emscripten#28402 / QED64 Patch 0049 NULL-block & NULL-mailbox guards on a temp copy
          -- (only when required by the installed Emscripten source; Emscripten >= 7.0.2 already has
          -- `if (!block)` and embeds `em_thread_mailbox mailbox;` by value rather than as a pointer).
          let mut actualSrc := src
          let mut perFileFlags : Array String := #[]
          let baseName := pathBasename src.toString
          -- Upstream `tools/system_libs.py:1124-1197`: libc libcall objects must never be LTO bitcode and compile at -O2 (#16)
          if (spec.name == "libc" || spec.name == "libc_optz") && libcNonLtoBasenames.contains baseName then
            perFileFlags := perFileFlags ++ #["-fno-lto", "-O2"]
          if baseName == "pthread_create.c" then
            let rawTxt ← IO.FS.readFile src
            let pthreadImplPath := cfg.pathFromRoot "system/lib/libc/musl/src/internal/pthread_impl.h"
            let pthreadImplTxt? ←
              if ← isRegularFile pthreadImplPath then
                pure (some (← IO.FS.readFile pthreadImplPath))
              else
                pure none
            let (patched, warnings) := patchPthreadCreate rawTxt pthreadImplTxt?
            for w in warnings do
              IO.eprintln s!"{w} in {src}"
            if patched != rawTxt then
              let patchedFile := tmpDir / s!"{stem}_{idx}_patched.c"
              IO.FS.writeFile patchedFile patched
              actualSrc := patchedFile
              if let some origDir := src.parent then
                perFileFlags := perFileFlags.push ("-I" ++ origDir.toString)
          else if spec.name == "libmimalloc" && s.getBool "MIMALLOC_NEW_THROWS" && baseName == "alloc.c" then
            let some origDir := src.parent
              | throw (IO.userError s!"emcc: error: MIMALLOC_NEW_THROWS=1: cannot resolve mimalloc directory for {src}")
            let ovPath := origDir / "alloc-override.c"
            let freePath := origDir / "free.c"
            if !(← isRegularFile ovPath) || !(← isRegularFile freePath) then
              throw (IO.userError s!"emcc: error: MIMALLOC_NEW_THROWS=1: missing alloc-override.c or free.c beside {src}")
            let rawOv ← IO.FS.readFile ovPath
            match patchMimallocAllocOverride rawOv with
            | .error msg =>
              throw (IO.userError s!"emcc: error: {msg} ({ovPath}); refusing to cache unpatched {spec.fileName}")
            | .ok patchedOv =>
              let patchDir := tmpDir / s!"mimalloc_newthrows_{idx}"
              IO.FS.createDirAll patchDir
              IO.FS.writeFile (patchDir / "alloc.c") (← IO.FS.readFile src)
              IO.FS.writeFile (patchDir / "alloc-override.c") patchedOv
              IO.FS.writeFile (patchDir / "free.c") (← IO.FS.readFile freePath)
              actualSrc := patchDir / "alloc.c"
              perFileFlags := perFileFlags.push ("-I" ++ origDir.toString)
          idx := idx + 1
          let srcArg := relativizeUnderRoot cfg.emscriptenRoot.toString actualSrc.toString
          jobs := jobs.push {
            cmd := compiler
            args := baseFlagsWithTmp ++ perFileFlags ++ #["-c", srcArg, "-o", objPath.toString]
            cwd := some cfg.emscriptenRoot
            env := cleanBuildEnv
          }
          objs := objs.push objPath.toString
        runCommandsParallel cfg jobs (← getNumCores)
        -- Sort object files deterministically by basename with `vmlock` first (matching upstream `objectfile_sort_key`!)
        let sortedObjs := objs.qsort fun a b =>
          let ba := pathBasename a
          let bb := pathBasename b
          let ka := if ba.startsWith "vmlock" then "AAA_" ++ ba else ba
          let kb := if bb.startsWith "vmlock" then "AAA_" ++ bb else bb
          ka < kb
        checkCall cfg (cfg.llvmTool "llvm-ar") (#["crsD", outPath.toString] ++ sortedObjs) none cleanBuildEnv
      finally
        removeRecursive tmpDir

/-- Weak fallback C stub sources for Elastic Linear Stack introspection intrinsics (`() -> i32`). -/
def elasticStackIntrinsicsSources : Array (String × String) := #[
  ("bytes", "__attribute__((weak, noinline)) unsigned int __lean_emscripten_elastic_stack_bytes(void) { return 0u; }\n"),
  ("limit", "__attribute__((weak, noinline)) unsigned int __lean_emscripten_elastic_stack_limit(void) { return 0u; }\n"),
  ("depth", "__attribute__((weak, noinline)) unsigned int __lean_emscripten_elastic_stack_depth(void) { return 0u; }\n")
]

/--
Ensure the cached `libelastic_stack_intrinsics{mtSuf}.a` archive exists in `cache`, sharing
`SystemLibs.lean`'s target triple, `mtSuffixAndFlags`, PIC, `cleanBuildEnv`, parallel clang
invocation, `cache.get` (`FROZEN_CACHE` + `cache.lock`), and atomic `.tmp.<pid>` rename.
-/
def ensureElasticStackIntrinsicsLib (cfg : Config) (cache : Cache) (s : SettingsManager) (opts : EmccOptions)
    : IO System.FilePath := do
  let (mtSuf, mtFlags) := mtSuffixAndFlags s
  let fileName := s!"libelastic_stack_intrinsics{mtSuf}.a"
  let libRel := Cache.getLibDirRelative s opts ++ "/" ++ fileName
  cache.get libRel (what := s!"system library: {fileName}") fun outPath => do
    let targetTriple := if s.getBool "MEMORY64" then "wasm64-unknown-emscripten" else "wasm32-unknown-emscripten"
    let tmpDir ← IO.FS.createTempDir
    try
      let mut baseFlags : Array String :=
        #["-target", targetTriple, "-O2", "-fno-lto"] ++
        syslibReproducibleFlags cfg.emscriptenRoot cache.rootDir (some tmpDir) ++ mtFlags
      if s.getBool "MAIN_MODULE" || s.getBool "SIDE_MODULE" || s.getBool "RELOCATABLE" || s.getBool "PIC" then
        baseFlags := baseFlags.push "-fPIC"
      let mut jobs : Array SubprocJob := Array.mkEmpty elasticStackIntrinsicsSources.size
      let mut objs : Array String := Array.mkEmpty elasticStackIntrinsicsSources.size
      for (stem, src) in elasticStackIntrinsicsSources do
        let cPath := tmpDir / s!"elastic_{stem}.c"
        let oPath := tmpDir / s!"elastic_{stem}.o"
        IO.FS.writeFile cPath src
        jobs := jobs.push {
          cmd := cfg.clangTool false
          args := baseFlags ++ #["-c", s!"elastic_{stem}.c", "-o", oPath.toString]
          cwd := some tmpDir
          env := cleanBuildEnv
        }
        objs := objs.push oPath.toString
      runCommandsParallel cfg jobs (← getNumCores)
      let tmpArc := tmpDir / fileName
      checkCall cfg (cfg.llvmTool "llvm-ar") (#["crsD", tmpArc.toString] ++ objs) none cleanBuildEnv
      let arcBytes ← IO.FS.readBinFile tmpArc
      let stagePath := System.FilePath.mk (outPath.toString ++ s!".tmp.{← IO.Process.getPID}")
      IO.FS.writeBinFile stagePath arcBytes
      IO.FS.rename stagePath outPath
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
    if s.getBool "FETCH" then
      selected := addLib "libfetch" false selected
    if s.getBool "WASMFS" then
      if s.getBool "NODERAWFS" then
        selected := addLib "libwasmfs_noderawfs" true selected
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

  -- Opt-in Elastic Linear Stack introspection stubs (`-sELASTIC_STACK=1` or `-sELASTIC_STACK_INTRINSICS=1`):
  -- zero disk reads, zero cache touches, and zero overhead on normal `-sELASTIC_STACK=0` links.
  if !opts.nodefaultlibs && !s.getBool "SIDE_MODULE" && !cfg.skipSubprocs &&
     (s.getBool "ELASTIC_STACK" || s.getBool "ELASTIC_STACK_INTRINSICS") then
    let intrPath ← ensureElasticStackIntrinsicsLib cfg cache s opts
    flags := flags.push intrPath.toString

  return flags

end LeanEmscripten
