import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Encoding.Base64
import LeanEmscripten.Encoding.Hash
import LeanEmscripten.Config
import LeanEmscripten.Diagnostics
import LeanEmscripten.Process
import LeanEmscripten.TempFiles
import LeanEmscripten.Settings
import LeanEmscripten.FeatureMatrix
import LeanEmscripten.Cmdline
import LeanEmscripten.Cache
import LeanEmscripten.SystemLibs
import LeanEmscripten.Ports
import LeanEmscripten.Compile
import LeanEmscripten.Building
import LeanEmscripten.Emscript
import LeanEmscripten.Html
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Spec.Validate
import LeanEmscripten.Wasm.Parser
import LeanEmscripten.Wasm.Encoder
import LeanEmscripten.Wasm.Metadata
import LeanEmscripten.Wasm.Optimize
import LeanEmscripten.Wasm.MetaDce
import LeanEmscripten.Wasm.CtorEval
import LeanEmscripten.Wasm.Wasm2Js
import LeanEmscripten.Wasm.Split
import LeanEmscripten.Js.Manipulation
import LeanEmscripten.Js.Eval
import LeanEmscripten.Js.Preprocessor
import LeanEmscripten.Js.ParseTools
import LeanEmscripten.Js.Jsifier
import LeanEmscripten.Js.Optimizer
import LeanEmscripten.Tools.FilePackager
import LeanEmscripten.Tools.WasmSourceMap

namespace LeanEmscripten

/--
Fail-closed retirement guard for legacy `-sWASM=0` / `-sWASM2JS=1` (`#26`, Track B+).
Rejects legacy unverified Wasm2Js emission by default unless `ALLOW_UNVERIFIED_WASM2JS=1`
is explicitly passed; directly proved in `Proofs/WasmPassValidators.lean`.
-/
def checkRetiredWasm2Js (s : SettingsManager) : Except String Unit :=
  if (!s.getBool "WASM" || s.getBool "WASM2JS") && !s.getBool "ALLOW_UNVERIFIED_WASM2JS" then
    .error (
      "error: -sWASM=0 / -sWASM2JS=1 is retired in Track B+ Verified Core (fail-closed, #26). " ++
      "Target WebAssembly directly (-sWASM=1), use an external Binaryen `wasm2js`, " ++
      "or pass -sALLOW_UNVERIFIED_WASM2JS=1 to explicitly opt into legacy unverified Wasm2Js emission.")
  else
    .ok ()

/--
Fail-closed retirement guard for custom pure-Lean `--closure 2` property mangling (`#48`, Track B+).
`--closure 1` warns and runs verified safe AST minification + JSDCE for drop-in build parity;
`--closure 2` fails closed unless `ALLOW_UNVERIFIED_CLOSURE=1` is explicitly passed.
Directly proved in `Proofs/JsCoreAndTools.lean`.
-/
def checkRetiredClosure (s : SettingsManager) : Except String Unit :=
  if s.getInt "USE_CLOSURE_COMPILER" >= 2 && !s.getBool "ALLOW_UNVERIFIED_CLOSURE" then
    .error (
      "error: --closure 2 custom pure-Lean property mangler is retired in Track B+ Verified Core (fail-closed, #48). " ++
      "Use --closure 1 / -O2 / -O3 verified AST minification, an external Closure Compiler via --js-transform, " ++
      "or pass -sALLOW_UNVERIFIED_CLOSURE=1 to explicitly opt into the legacy unverified Closure pass.")
  else
    .ok ()

/--
Configure and normalize all linker settings based on CLI options, output format,
target browser/Node versions, and feature flags (port of `tools/link.py:phase_linker_setup`).
Runs `FeatureMatrix.applyMinBrowserVersions` and `SettingsManager.checkIncompatible` (`#54`).
-/
def phaseLinkerSetup (s : SettingsManager) (fm : FeatureMatrix) (opts : EmccOptions)
    (target : System.FilePath) (oformat : OFormat) (userRequestedExports : Std.HashSet String)
    (diag : DiagnosticsState := default)
    : IO SettingsManager := do
  let mut cur := s
  let optLevel := cur.getInt "OPT_LEVEL"
  let shrinkLevel := cur.getInt "SHRINK_LEVEL"

  -- Apply port linker settings
  cur := portsLinkerSetup cur opts.usePorts

  -- Default ASSERTIONS based on OPT_LEVEL if not explicitly set
  if !cur.userSettings.contains "ASSERTIONS" then
    cur := cur.setRaw "ASSERTIONS" (.int (if optLevel == 0 && shrinkLevel == 0 then 1 else 0))

  -- STACK_OVERFLOW_CHECK defaults to 1 when ASSERTIONS >= 1
  if !cur.userSettings.contains "STACK_OVERFLOW_CHECK" then
    if cur.getInt "ASSERTIONS" >= 1 then
      cur := cur.setRaw "STACK_OVERFLOW_CHECK" (.int 1)

  -- SAFE_HEAP and USE_ASAN already trap null reads/writes; disable stack cookie's addr-0 canary
  if cur.getBool "SAFE_HEAP" || cur.getBool "USE_ASAN" then
    cur := cur.setRaw "CHECK_NULL_WRITES" (.int 0)

  -- --no-entry disables EXPECT_MAIN (selects crt1_reactor.o for STANDALONE_WASM)
  if opts.noEntry then
    cur := cur.setRaw "EXPECT_MAIN" (.int 0)

  -- Output format implications
  if oformat == .mjs then
    if !cur.userSettings.contains "EXPORT_ES6" then
      cur := cur.setRaw "EXPORT_ES6" (.int 1)
  if oformat == .wasm then
    if !cur.userSettings.contains "STANDALONE_WASM" && !cur.getBool "SIDE_MODULE" then
      cur := cur.setRaw "STANDALONE_WASM" (.int 1)
  if oformat == .html && opts.shellHtml.isNone && !cur.getBool "MINIMAL_RUNTIME" then
    let rtm := cur.getList "EXPORTED_RUNTIME_METHODS"
    if !rtm.contains "requestFullscreen" then
      cur := cur.setRaw "EXPORTED_RUNTIME_METHODS" (.list (rtm.push "requestFullscreen"))

  -- Opting out of WARN_ON_UNDEFINED_SYMBOLS implies ERROR_ON_UNDEFINED_SYMBOLS=0 (`tools/link.py:1148-1149`)
  if cur.userSettings.contains "WARN_ON_UNDEFINED_SYMBOLS" && !cur.getBool "WARN_ON_UNDEFINED_SYMBOLS" then
    if !cur.userSettings.contains "ERROR_ON_UNDEFINED_SYMBOLS" then
      cur := cur.setRaw "ERROR_ON_UNDEFINED_SYMBOLS" (.int 0)

  -- MODULARIZE=instance implies EXPORT_ES6=1 (tools/link.py:935)
  if cur.getStr "MODULARIZE" == "instance" && !cur.userSettings.contains "EXPORT_ES6" then
    cur := cur.setRaw "EXPORT_ES6" (.int 1)

  -- EXPORT_ES6 implies MODULARIZE unless MODULARIZE=0 explicitly
  if cur.getBool "EXPORT_ES6" && !cur.userSettings.contains "MODULARIZE" then
    cur := cur.setRaw "MODULARIZE" (.int 1)

  -- Pthreads implies SHARED_MEMORY + IMPORTED_MEMORY + full `setup_pthreads()` runtime hooks
  if cur.getBool "PTHREADS" then
    cur := cur.setRaw "SHARED_MEMORY" (.int 1)
    if !cur.userSettings.contains "DEFAULT_PTHREAD_STACK_SIZE" then
      cur := cur.setRaw "DEFAULT_PTHREAD_STACK_SIZE" (.int (cur.getInt "STACK_SIZE"))
    let mut ptReqExps := cur.getList "REQUIRED_EXPORTS" ++ #[
      "_emscripten_thread_free_data", "_emscripten_thread_crashed", "_emscripten_tls_init",
      "_emscripten_thread_init", "_emscripten_thread_exit", "_emscripten_thread_mailbox_await",
      "emscripten_stack_set_limits"
    ]
    if cur.getBool "MAIN_MODULE" then
      ptReqExps := ptReqExps ++ #[
        "_emscripten_dlsync_self", "_emscripten_dlsync_self_async",
        "_emscripten_proxy_dlsync", "_emscripten_proxy_dlsync_async", "__dl_seterr"
      ]
    cur := cur.setRaw "REQUIRED_EXPORTS" (.list (dedupPreserveOrder ptReqExps))
    let ptLibDeps := cur.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" ++ #[
      "$PThread", "$establishStackSpace", "$invokeEntryPoint", "$registerTLSInit",
      "$CMD_LOAD", "$CMD_LOADED", "$CMD_CALL_HANDLER", "$CMD_RUN", "$CMD_CHECK_MAILBOX"
    ]
    cur := cur.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" (.list (dedupPreserveOrder ptLibDeps))
    if cur.getBool "PROXY_TO_PTHREAD" then
      cur := cur.setRaw "PTHREAD_POOL_SIZE_STRICT" (.int 0)
      cur := cur.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE"
        (.list (dedupPreserveOrder (cur.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" |>.push "$runtimeKeepalivePush")))
      cur := cur.setRaw "REQUIRED_EXPORTS"
        (.list (dedupPreserveOrder (cur.getList "REQUIRED_EXPORTS" |>.push "_emscripten_proxy_main")))
  if cur.getBool "AUDIO_WORKLET" then
    cur := cur.setRaw "WASM_WORKERS" (.int 1)
    cur := cur.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE"
      (.list (dedupPreserveOrder (cur.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" ++ #["$getWasmTableEntry", "$STACK_ALIGN"])))
  if cur.getBool "WASM_WORKERS" then
    cur := cur.setRaw "SHARED_MEMORY" (.int 1)
    cur := cur.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE"
      (.list (dedupPreserveOrder (cur.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" |>.push "$_wasmWorkerInitializeRuntime")))
    cur := cur.setRaw "REQUIRED_EXPORTS"
      (.list (dedupPreserveOrder (cur.getList "REQUIRED_EXPORTS" |>.push "_emscripten_wasm_worker_initialize")))
  if cur.getBool "SHARED_MEMORY" then
    cur := cur.setRaw "IMPORTED_MEMORY" (.int 1)

  -- WASMFS setup (tools/link.py:1426-1460, 1772-1774)
  if cur.getBool "WASMFS" then
    cur := cur.setRaw "FILESYSTEM" (.int 1)
    cur := cur.setRaw "SYSCALLS_REQUIRE_FILESYSTEM" (.int 0)
    cur := cur.setRaw "LINK_AS_CXX" (.int 1)
    if cur.getBool "ASSERTIONS" then
      cur := cur.setRaw "REQUIRED_EXPORTS"
        (.list (dedupPreserveOrder (cur.getList "REQUIRED_EXPORTS" |>.push "wasmfs_flush")))
    if cur.getBool "FORCE_FILESYSTEM" || cur.getBool "INCLUDE_FULL_LIBRARY" then
      let wfsExps := #[
        "emscripten_builtin_memalign", "wasmfs_create_file", "wasmfs_unmount",
        "_wasmfs_mount", "_wasmfs_read_file", "_wasmfs_write_file", "_wasmfs_open",
        "_wasmfs_close", "_wasmfs_write", "_wasmfs_pwrite", "_wasmfs_rename",
        "_wasmfs_mkdir", "_wasmfs_unlink", "_wasmfs_chdir", "_wasmfs_mknod"
      ]
      cur := cur.setRaw "REQUIRED_EXPORTS"
        (.list (dedupPreserveOrder (cur.getList "REQUIRED_EXPORTS" ++ wfsExps)))

  -- Sanitizers (`-fsanitize=address`, `-fsanitize=undefined`, `-fsanitize=leak`: tools/link.py:640-738)
  if !opts.sanitize.isEmpty then
    let hasAsan := opts.sanitize.contains "address"
    let hasLsan := opts.sanitize.contains "leak"
    let hasUbsan := opts.sanitize.toList.any fun x => x != "address" && x != "leak"
    if hasUbsan then
      cur := cur.setRaw "UBSAN_RUNTIME" (.int (if opts.sanitizeMinimalRuntime then 1 else 2))
    if hasLsan then
      cur := cur.setRaw "USE_LSAN" (.int 1)
      if !cur.userSettings.contains "EXIT_RUNTIME" then
        cur := cur.setRaw "EXIT_RUNTIME" (.int 1)
    if hasAsan then
      cur := cur.setRaw "USE_ASAN" (.int 1)
      cur := cur.setRaw "CHECK_NULL_WRITES" (.int 0)
      cur := cur.setRaw "STACK_FIRST" (.int 0)
      if !cur.userSettings.contains "EXIT_RUNTIME" then
        cur := cur.setRaw "EXIT_RUNTIME" (.int 1)
      if cur.getInt "UBSAN_RUNTIME" == 0 then
        cur := cur.setRaw "UBSAN_RUNTIME" (.int 2)
      cur := cur.setRaw "REQUIRED_EXPORTS"
        (.list (dedupPreserveOrder (cur.getList "REQUIRED_EXPORTS" ++ #["__asan_loadN", "__asan_storeN", "__lsan_disable", "__lsan_enable"])))
    else if hasLsan then
      cur := cur.setRaw "REQUIRED_EXPORTS"
        (.list (dedupPreserveOrder (cur.getList "REQUIRED_EXPORTS" ++ #["__lsan_disable", "__lsan_enable"])))

  -- EXIT_RUNTIME calls `___funcs_on_exit()` in `exitRuntime()` (`src/preamble.js`)
  if cur.getBool "EXIT_RUNTIME" then
    let exDefs := cur.getList "EXPORT_IF_DEFINED" |>.push "__funcs_on_exit"
    cur := cur.setRaw "EXPORT_IF_DEFINED" (.list (dedupPreserveOrder exDefs))

  -- MAIN_MODULE / SIDE_MODULE implies RELOCATABLE + LINKABLE + full dylink runtime hooks (tools/link.py:1273-1313)
  if cur.getBool "MAIN_MODULE" || cur.getBool "SIDE_MODULE" then
    cur := cur.setRaw "RELOCATABLE" (.int 1)
    cur := cur.setRaw "IMPORTED_MEMORY" (.int 1)
    cur := cur.setRaw "ALLOW_TABLE_GROWTH" (.int 1)
  if cur.getInt "MAIN_MODULE" == 1 || cur.getInt "SIDE_MODULE" == 1 then
    cur := cur.setRaw "LINKABLE" (.int 1)
  if cur.getBool "MAIN_MODULE" then
    if cur.getInt "MAIN_MODULE" == 1 then
      cur := cur.setRaw "INCLUDE_FULL_LIBRARY" (.int 1)
    let mut dlDeps := cur.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" ++ #[
      "$loadDylibs", "$getDylinkMetadata", "$mergeLibSymbols",
      "$reportUndefinedSymbols", "$relocateExports", "$GOTHandler"
    ]
    if cur.getBool "PTHREADS" then
      dlDeps := dlDeps.push "$initFunctionsInTableMap"
    cur := cur.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" (.list (dedupPreserveOrder dlDeps))
    let dlExps := cur.getList "REQUIRED_EXPORTS" ++ #["__stack_pointer", "__heap_base"]
    cur := cur.setRaw "REQUIRED_EXPORTS" (.list (dedupPreserveOrder dlExps))

  -- ASYNCIFY=1 (Asyncify) & ASYNCIFY=2 (JSPI) setup (exact port of tools/link.py:1722-1740)
  if cur.getBool "ASYNCIFY" then
    let mut aDeps := cur.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" |>.push "$Asyncify"
    cur := cur.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" (.list (dedupPreserveOrder aDeps))
    let mut aImps := cur.getList "ASYNCIFY_IMPORTS"
    if !cur.getBool "ASYNCIFY_IGNORE_INDIRECT" then
      aImps := aImps.push "invoke_*"
    aImps := aImps.push "__asyncjs__*"
    let normImps := dedupPreserveOrder (aImps.map fun x => if x.contains '.' then x else "env." ++ x)
    cur := cur.setRaw "ASYNCIFY_IMPORTS" (.list normImps)
    cur := cur.setRaw "ASYNCIFY_IMPORTS_EXCEPT_JS_LIBS" (.list normImps)
    let aExps := dedupPreserveOrder (cur.getList "ASYNCIFY_EXPORTS" ++ #["main", "__main_argc_argv"])
    cur := cur.setRaw "ASYNCIFY_EXPORTS" (.list aExps)
    if cur.getBool "USE_ASAN" && (cur.getList "ASYNCIFY_ONLY").isEmpty then
      cur := cur.setRaw "ASYNCIFY_REMOVE" (.list (dedupPreserveOrder (cur.getList "ASYNCIFY_REMOVE" |>.push "__asan_*")))

  -- Apply minimum browser/Node version requirements for enabled features (`#54`), then auto-enable compatible features
  let (fm', curAfterMin) ← fm.applyMinBrowserVersions cur diag
  cur := fm'.autoEnableFeatures curAfterMin

  -- WASM=0 (Wasm2Js) sets WASM2JS=1 and disables WASM_BIGINT (except MEMORY64=1 which requires BigInt pointers)
  if !cur.getBool "WASM" then
    cur := cur.setRaw "WASM2JS" (.int 1)
    if cur.getInt "MEMORY64" != 1 then
      cur := cur.setRaw "WASM_BIGINT" (.int 0)
    cur := cur.setRaw "IMPORTED_MEMORY" (.int 0)

  -- SUPPORT_BIG_ENDIAN pulls in liblittle_endian_heap.js helpers (`tools/link.py:1348-1380`)
  if cur.getBool "SUPPORT_BIG_ENDIAN" then
    let leSyms := #[
      "$LE_HEAP_STORE_U16", "$LE_HEAP_STORE_I16", "$LE_HEAP_STORE_U32", "$LE_HEAP_STORE_I32",
      "$LE_HEAP_STORE_U64", "$LE_HEAP_STORE_I64", "$LE_HEAP_STORE_F32", "$LE_HEAP_STORE_F64",
      "$LE_HEAP_LOAD_U16", "$LE_HEAP_LOAD_I16", "$LE_HEAP_LOAD_U32", "$LE_HEAP_LOAD_I32",
      "$LE_HEAP_LOAD_U64", "$LE_HEAP_LOAD_I64", "$LE_HEAP_LOAD_F32", "$LE_HEAP_LOAD_F64",
      "$LE_ATOMICS_NATIVE_BYTE_ORDER", "$LE_ATOMICS_ADD", "$LE_ATOMICS_AND",
      "$LE_ATOMICS_COMPAREEXCHANGE", "$LE_ATOMICS_EXCHANGE", "$LE_ATOMICS_ISLOCKFREE",
      "$LE_ATOMICS_LOAD", "$LE_ATOMICS_NOTIFY", "$LE_ATOMICS_OR", "$LE_ATOMICS_STORE",
      "$LE_ATOMICS_SUB", "$LE_ATOMICS_WAIT", "$LE_ATOMICS_WAITASYNC", "$LE_ATOMICS_XOR"
    ]
    cur := cur.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE"
      (.list (dedupPreserveOrder (cur.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" ++ leSyms)))

  if cur.getBool "ASSERTIONS" &&
     (cur.getBool "WASM_EXCEPTIONS" || cur.getInt "DISABLE_EXCEPTION_CATCHING" != 1) then
    cur := cur.setRaw "EXCEPTION_STACK_TRACES" (.int 1)

  if !cur.getBool "PURE_WASI" && !opts.nostdlib && !opts.nodefaultlibs &&
     !cur.userSettings.contains "STACK_OVERFLOW_CHECK" then
    let effChk := max (cur.getInt "ASSERTIONS") (cur.getInt "STACK_OVERFLOW_CHECK")
    if effChk > 0 then
      cur := cur.setRaw "STACK_OVERFLOW_CHECK" (.int effChk)

  if cur.getBool "RUNTIME_DEBUG" || cur.getBool "ASSERTIONS" || cur.getBool "STACK_OVERFLOW_CHECK" ||
     cur.getBool "PTHREADS_PROFILING" || cur.getBool "GL_ASSERTIONS" then
    cur := cur.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE"
      (.list (dedupPreserveOrder (cur.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" |>.push "$ptrToString")))

  if cur.getBool "STACK_OVERFLOW_CHECK" then
    let stackExps := #[
      "emscripten_stack_get_end", "emscripten_stack_get_free",
      "emscripten_stack_get_base", "emscripten_stack_get_current", "emscripten_stack_init"
    ]
    cur := cur.setRaw "REQUIRED_EXPORTS"
      (.list (dedupPreserveOrder (cur.getList "REQUIRED_EXPORTS" ++ stackExps)))
  if cur.getInt "STACK_OVERFLOW_CHECK" >= 2 then
    cur := cur.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE"
      (.list (dedupPreserveOrder (cur.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" |>.push "$setStackLimits")))

  -- Match upstream tools/link.py:1487-1489: make_invoke & EM_ASM stack helpers need $stackSave/$stackRestore
  if !cur.getBool "SIDE_MODULE" && !cur.getBool "STANDALONE_WASM" &&
     (cur.getStr "SUPPORT_LONGJMP" == "emscripten" || cur.getInt "DISABLE_EXCEPTION_CATCHING" != 1) then
    cur := cur.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE"
      (.list (dedupPreserveOrder (cur.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" ++ #["$stackSave", "$stackRestore"])))

  if cur.getBool "STB_IMAGE" then
    cur := cur.setRaw "EXPORTED_FUNCTIONS"
      (.list (dedupPreserveOrder (cur.getList "EXPORTED_FUNCTIONS" ++ #["_stbi_load", "_stbi_load_from_memory", "_stbi_image_free"])))

  -- SINGLE_FILE without binary encoding needs $base64Decode
  if cur.getBool "SINGLE_FILE" && cur.getBool "WASM" && !cur.getBool "SINGLE_FILE_BINARY_ENCODE" then
    cur := cur.setRaw "SUPPORT_BASE64_EMBEDDING" (.int 1)
    cur := cur.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE"
      (.list (dedupPreserveOrder (cur.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" |>.push "$base64Decode")))

  -- Memory page alignment (64KB); default INITIAL_MEMORY = -1 -> 16MB (link.py:515)
  let rawInitMem := cur.getInt "INITIAL_MEMORY"
  let mut effInitMem := if rawInitMem <= 0 then 16777216 else alignMemory rawInitMem.toNat 65536
  if (cur.getBool "USE_ASAN" || cur.getBool "USE_LSAN") && !cur.getBool "ALLOW_MEMORY_GROWTH" then
    let extra := 50 * 1024 * 1024 + (if cur.getBool "PTHREADS" then 50 * 1024 * 1024 else 0)
    effInitMem := alignMemory (effInitMem + extra) 65536
  cur := cur.setRaw "INITIAL_MEMORY" (.int (Int.ofNat (max effInitMem 65536)))
  if cur.getBool "ALLOW_MEMORY_GROWTH" then
    -- Match upstream tools/link.py:1516-1521: ALLOW_MEMORY_GROWTH defaults ABORTING_MALLOC to 0
    cur := cur.defaultSetting "ABORTING_MALLOC" (.bool false)
  if cur.getBool "ALLOW_MEMORY_GROWTH" || cur.getBool "SHARED_MEMORY" then
    let maxMem := cur.getInt "MAXIMUM_MEMORY"
    if maxMem <= 0 then
      cur := cur.setRaw "MAXIMUM_MEMORY" (.int 2147483648)
  -- ASan shadow region at address 0: GLOBAL_BASE = shadow_size = total_mem / 8 (tools/link.py:699-733)
  if cur.getBool "USE_ASAN" then
    let allowGrow := cur.getBool "ALLOW_MEMORY_GROWTH"
    let userMem : Nat :=
      if !allowGrow then effInitMem
      else
        let mm := cur.getInt "MAXIMUM_MEMORY"
        if mm > 0 then mm.toNat else 2147483648
    let totalMem := alignMemory ((userMem * 8 + 6) / 7) 65536
    let shadowSize := totalMem / 8
    cur := cur.setRaw "GLOBAL_BASE" (.int (Int.ofNat shadowSize))
    let asanInitMem :=
      if allowGrow then effInitMem + alignMemory shadowSize 65536
      else totalMem
    cur := cur.setRaw "INITIAL_MEMORY" (.int (Int.ofNat (max asanInitMem 65536)))
    if cur.getInt "MAXIMUM_MEMORY" > 0 && cur.getInt "MAXIMUM_MEMORY" < Int.ofNat asanInitMem then
      cur := cur.setRaw "MAXIMUM_MEMORY" (.int (Int.ofNat (alignMemory asanInitMem 65536)))

  -- Pre/post JS files from CLI
  if !opts.preJs.isEmpty then
    cur := cur.setRaw "PRE_JS_FILES" (.list (dedupPreserveOrder (cur.getList "PRE_JS_FILES" ++ opts.preJs)))
  if !opts.postJs.isEmpty then
    cur := cur.setRaw "POST_JS_FILES" (.list (dedupPreserveOrder (cur.getList "POST_JS_FILES" ++ opts.postJs)))

  -- Environment flags (`ENVIRONMENT_MAY_BE_*`, exact match to `tools/link.py:173-191`)
  let mut envs : Array String := cur.getList "ENVIRONMENT"
  if envs.isEmpty then
    let envStr := cur.getStr "ENVIRONMENT"
    if !envStr.isEmpty then
      envs := ((envStr.splitOn ",").map strTrim |>.filter (!·.isEmpty)).toArray
  if cur.getBool "SHARED_MEMORY" && !envs.isEmpty && !envs.contains "worker" then
    envs := envs.push "worker"
  if cur.getBool "AUDIO_WORKLET" && !envs.isEmpty && !envs.contains "worklet" then
    envs := envs.push "worklet"
  let anyEnv := envs.isEmpty
  cur := cur.setRaw "ENVIRONMENT_MAY_BE_WEB" (.int (if anyEnv || envs.contains "web" then 1 else 0))
  cur := cur.setRaw "ENVIRONMENT_MAY_BE_WEBVIEW" (.int (if anyEnv || envs.contains "webview" then 1 else 0))
  cur := cur.setRaw "ENVIRONMENT_MAY_BE_WORKER" (.int (if anyEnv || envs.contains "worker" then 1 else 0))
  cur := cur.setRaw "ENVIRONMENT_MAY_BE_NODE" (.int (if anyEnv || envs.contains "node" then 1 else 0))
  cur := cur.setRaw "ENVIRONMENT_MAY_BE_SHELL" (.int (if anyEnv || envs.contains "shell" then 1 else 0))
  cur := cur.setRaw "ENVIRONMENT_MAY_BE_AUDIO_WORKLET" (.int (if anyEnv || envs.contains "worklet" then 1 else 0))

  -- Target filenames
  cur := cur.setRaw "TARGET_BASENAME" (.str (unsuffixedBasename target.toString))

  -- Merge user-requested exports into EXPORTED_FUNCTIONS
  let mut ef := cur.getList "EXPORTED_FUNCTIONS"
  for req in userRequestedExports.toList do
    if !ef.contains req then ef := ef.push req
  cur := cur.setRaw "EXPORTED_FUNCTIONS" (.list ef)

  -- Fail-closed compatibility checks for Elastic Linear Stack (requires Multi-Memory, incompatible with
  -- Asyncify, WASM2JS, dynamic linking, split modules, JS exceptions, and JS longjmp)
  if cur.getBool "ELASTIC_STACK" then
    if cur.getInt "ASYNCIFY" != 0 then
      throw (IO.userError "ELASTIC_STACK=1 cannot be combined with ASYNCIFY")
    if !cur.getBool "WASM" then
      throw (IO.userError "ELASTIC_STACK=1 requires WebAssembly Multi-Memory and cannot be combined with WASM=0 (WASM2JS)")
    if cur.getBool "SIDE_MODULE" then
      throw (IO.userError "ELASTIC_STACK=1 is not supported with SIDE_MODULE")
    if cur.getBool "MAIN_MODULE" then
      throw (IO.userError "ELASTIC_STACK=1 is not supported with MAIN_MODULE")
    if cur.getBool "SPLIT_MODULE" then
      throw (IO.userError "ELASTIC_STACK=1 is not supported with SPLIT_MODULE")
    if !cur.getBool "WASM_EXCEPTIONS" && (cur.getInt "DISABLE_EXCEPTION_CATCHING" == 0 || !(cur.getList "EXCEPTION_CATCHING_ALLOWED").isEmpty) then
      throw (IO.userError "ELASTIC_STACK=1 cannot be combined with Emscripten JS exceptions (-fexceptions / DISABLE_EXCEPTION_CATCHING=0); use -fwasm-exceptions instead")
    if cur.getStr "SUPPORT_LONGJMP" == "emscripten" && cur.userSettings.contains "SUPPORT_LONGJMP" then
      throw (IO.userError "ELASTIC_STACK=1 cannot be combined with JS longjmp (-sSUPPORT_LONGJMP=emscripten); use -sSUPPORT_LONGJMP=wasm instead")

  -- Enforce all 36 upstream `INCOMPATIBLE_SETTINGS` rules (`#54`)
  cur.checkIncompatible diag
  return cur

/--
Encode a Wasm binary as a JS string literal matching `tools/link.py:binary_encode`
for `SINGLE_FILE && SINGLE_FILE_BINARY_ENCODE` (decoded by `src/binaryDecode.js`).
Uses `\x00` for NUL bytes so the JS source remains NUL-free while preserving exact `.length`.
-/
def binaryEncodeJsString (data : ByteArray) : String := Id.run do
  let mut singleQuotes : Nat := 0
  let mut doubleQuotes : Nat := 0
  for b in data.data do
    if b == 0x27 then singleQuotes := singleQuotes + 1
    else if b == 0x22 then doubleQuotes := doubleQuotes + 1
  let quoteByte : UInt8 := if singleQuotes < doubleQuotes then 0x27 else 0x22
  let quoteChar : Char := Char.ofNat quoteByte.toNat
  let mut out := String.singleton quoteChar
  for b in data.data do
    if b == quoteByte then
      out := out.push '\\'
      out := out.push quoteChar
    else if b == 0x00 then
      out := out ++ "\\x00"
    else if b == 0x0d then
      out := out ++ "\\r"
    else if b == 0x0a then
      out := out ++ "\\n"
    else if b == 0x5c then
      out := out ++ "\\\\"
    else
      out := out.push (Char.ofNat b.toNat)
  out := out.push quoteChar
  return out

/--
Wrap generated JS in upstream `src/modularize.js` factory function (`tools/link.py:modularize`)
supporting `MODULARIZE=1`, `EXPORT_ES6=1`, CJS/AMD UMD exports, pthreads, and wasm workers.
-/
def modularizeJs (cfg : Config) (s : SettingsManager) (innerJs : String) : IO String := do
  let srcDir := cfg.pathFromRoot "src"
  let modTemplatePath := srcDir / "modularize.js"
  if !(← isRegularFile modTemplatePath) then
    let exportName := s.getStr "EXPORT_NAME"
    let expLine :=
      if s.getBool "EXPORT_ES6" then s!"export default {exportName};"
      else s!"if (typeof exports === 'object' && typeof module === 'object') \{ module.exports = {exportName}; module.exports.default = {exportName}; }"
    return s!"async function {exportName}(moduleArg = \{}) \{\n  var Module = moduleArg;\n{innerJs}\n  return Module;\n}\n{expLine}\n"
  let env ← Js.JsScope.mkRoot
  Js.installStdJsBuiltins env
  let cts ← Js.CompileTimeState.init srcDir s
  Js.hydrateSettingsIntoEnv env s
  Js.installParseTools env cts
  let pre ← Js.preprocessFile env srcDir modTemplatePath
  let modSrc ← Js.processMacros env s pre modTemplatePath.toString
  return modSrc.replace "\"<<< INNER_JS_CODE >>>\"" innerJs

/--
Pure Lean replacement for `tools/link.py:phase_binaryen` + `phase_source_transforms`.
Runs ALL Wasm optimizations, ctor-eval, MetaDCE, import/export minification, Wasm2Js,
symbol map emission, separate-DWARF, SINGLE_FILE embedding, and MODULARIZE wrapping 100% natively in Lean 4!
-/
def phasePostLinkOptimize (cfg : Config) (s : SettingsManager) (opts : EmccOptions)
    (wasmTarget : System.FilePath) (jsTarget : Option System.FilePath)
    (md : Wasm.Metadata) (asyncFuncs : Array String) : IO Wasm.Metadata := do
  let rawBytes ← IO.FS.readBinFile wasmTarget
  let mut wasmMod ←
    match Wasm.parseModule rawBytes with
    | .ok m => pure m
    | .error e => throw (IO.userError s!"phasePostLinkOptimize: failed to parse '{wasmTarget}': {e}")
  let mut curMd := md

  let optLevel := (s.getInt "OPT_LEVEL").toNat
  let shrinkLevel := (s.getInt "SHRINK_LEVEL").toNat
  let debugLevel := (s.getInt "DEBUG_LEVEL").toNat
  let hasSourceMap := s.getBool "GENERATE_SOURCE_MAP"
  let sepDwarfRaw := s.getStr "SEPARATE_DWARF"
  let hasSepDwarf := !sepDwarfRaw.isEmpty && sepDwarfRaw != "0" && sepDwarfRaw != "false"
  let sepDwarfUrl := s.getStr "SEPARATE_DWARF_URL"

  let minMapFile := s.getStr "MINIFICATION_MAP"
  let canMinifyNames :=
    !s.getBool "MAIN_MODULE" && !s.getBool "SIDE_MODULE" &&
    !s.getBool "STANDALONE_WASM" && s.getBool "WASM" &&
    jsTarget.isSome && s.getInt "ASYNCIFY" != 2 &&
    !s.getBool "AUTODEBUG" && s.getBool "MINIFY_WASM_EXPORT_NAMES"
  let doMinifyNames :=
    canMinifyNames &&
    (s.getBool "MINIFY_WASM_IMPORTS_AND_EXPORTS" || !minMapFile.isEmpty)
  let doMinifyMods := doMinifyNames && s.getBool "MINIFY_WASM_IMPORTED_MODULES"

  let keepNameForMap := opts.emitSymbolMap || s.getBool "EMIT_NAME_SECTION"
  -- 1. Pure Lean Wasm optimization + instrumentation passes (replaces `wasm-opt`!)
  let needOpt := optLevel >= 1 || shrinkLevel >= 1 ||
    s.getBool "SAFE_HEAP" || s.getInt "ASYNCIFY" == 1 ||
    s.getBool "ELASTIC_STACK" || s.getBool "WASM_TAIL_CALL" || s.getBool "WASM_TAIL_CALL_HOIST_SP" ||
    s.getInt "MEMORY64" == 2 || s.getBool "EMULATE_FUNCTION_POINTER_CASTS" ||
    (debugLevel == 0 && !hasSourceMap && !hasSepDwarf)

  if needOpt then
    let optOpts : Wasm.WasmOptOptions := {
      optLevel := optLevel
      shrinkLevel := shrinkLevel
      stripDebug := debugLevel == 0 && !hasSourceMap && !hasSepDwarf && !keepNameForMap
      stripDwarf := debugLevel < 3 && !hasSourceMap && !hasSepDwarf
      stripProducers := optLevel >= 2 || shrinkLevel >= 1
      stripTargetFeatures := !s.getBool "MAIN_MODULE" && !s.getBool "SIDE_MODULE" && debugLevel == 0 && (optLevel >= 2 || shrinkLevel >= 1)
      zeroFilledMemory := !s.getBool "IMPORTED_MEMORY" && !s.getBool "SIDE_MODULE"
      lowMemoryUnused := s.getInt "GLOBAL_BASE" >= 1024 && !s.getBool "SIDE_MODULE" && !s.getBool "STANDALONE_WASM"
      safeHeap := s.getBool "SAFE_HEAP"
      fpcastEmu := s.getBool "EMULATE_FUNCTION_POINTER_CASTS"
      asyncify := s.getInt "ASYNCIFY" == 1
      asyncifyImports := s.getList "ASYNCIFY_IMPORTS" ++ asyncFuncs
      asyncifyAddList := s.getList "ASYNCIFY_ADD"
      asyncifyRemoveList := s.getList "ASYNCIFY_REMOVE"
      asyncifyOnlyList := s.getList "ASYNCIFY_ONLY"
      asyncifyIgnoreIndirect := s.getBool "ASYNCIFY_IGNORE_INDIRECT"
      asyncifyExportGlobals := s.getBool "MAIN_MODULE"
      memory64Lowering := s.getInt "MEMORY64" == 2
      localColoring := s.getInt "WASM_LOCAL_COLORING" != 0
      tailCallOpt := s.getBool "WASM_TAIL_CALL"
      tailCallHoistSp := s.getBool "WASM_TAIL_CALL_HOIST_SP"
      elasticStack := s.getBool "ELASTIC_STACK"
      elasticStackConfig := {
        segmentDepth := max 1 (s.getNat "ELASTIC_STACK_SEGMENT_DEPTH")
        slabBytes := max 65536 (s.getNat "ELASTIC_STACK_SLAB_BYTES")
        maxBytes := max 65536 (s.getNat "ELASTIC_STACK_MAX_BYTES")
        onlyList := s.getList "ELASTIC_STACK_ONLY"
        excludeList := s.getList "ELASTIC_STACK_EXCLUDE"
        ignoreIndirect := s.getBool "ELASTIC_STACK_IGNORE_INDIRECT"
        maxTargets := s.getNat "ELASTIC_STACK_MAX_TARGETS"
        validate := s.getBool "ELASTIC_STACK_VALIDATE"
        useLegacyExceptions := some (s.getBool "WASM_LEGACY_EXCEPTIONS")
      }
      noInlineFuncs := s.getList "WASM_NO_INLINE_FUNCS"
      minifyImports := false
      minifyExports := false
      minifyImportedModules := false
    }
    match Wasm.optimizeWasmModuleChecked wasmMod optOpts with
    | .ok (optMod, _, stats?) =>
      wasmMod := optMod
      if s.getBool "ELASTIC_STACK_STATS" then
        if let some msg := stats? then
          IO.eprintln msg
    | .error err =>
      let msg := if err.startsWith "emcc: error:" then err else s!"emcc: error: {err}"
      throw (IO.userError msg)

  -- 2. Pure Lean `wasm-ctor-eval` (when `-sEVAL_CTORS`)
  if s.getBool "EVAL_CTORS" && !s.getBool "SIDE_MODULE" then
    let ctorRes := Wasm.evalCtors wasmMod #[wasmCallCtorsName]
    wasmMod := ctorRes.wasmModule

  -- 3. Pure Lean `wasm-metadce` + JS heap transforms + import/export minification + `--js-transform`!
  -- Every AST pass fails closed on JS parse errors (matching upstream acorn stopping the link!).
  let unwrapJsPass {α : Type} (res : Except String α) : IO α :=
    match res with
    | .ok v => pure v
    | .error e => throw (IO.userError s!"JS optimizer error: {e}")
  if let some jsPath := jsTarget then
    let mut jsCode ← IO.FS.readFile jsPath
    if s.getBool "SHARED_MEMORY" && s.getBool "ALLOW_MEMORY_GROWTH" && s.getInt "GROWABLE_ARRAYBUFFERS" != 2 then
      jsCode ← unwrapJsPass (Js.runHeapTransformChecked jsCode .growableHeap)
    if s.getBool "CAN_ADDRESS_2GB" then
      jsCode ← unwrapJsPass (Js.runHeapTransformChecked jsCode .unsignPointers)
    if s.getBool "SAFE_HEAP" then
      jsCode ← unwrapJsPass (Js.runHeapTransformChecked jsCode .safeHeap)
    if s.getBool "USE_ASAN" then
      jsCode ← unwrapJsPass (Js.runHeapTransformChecked jsCode .asanify)
    if s.getBool "SUPPORT_BIG_ENDIAN" then
      jsCode ← unwrapJsPass (Js.runHeapTransformChecked jsCode .littleEndianHeap)
    if (optLevel >= 3 || shrinkLevel >= 1) && !s.getBool "MAIN_MODULE" && !s.getBool "LINKABLE" then
      let wasmExports := wasmMod.exports.map (·.name)
      let wasmImports := wasmMod.imports.map fun imp => (imp.module, imp.field)
      let rootExports := Std.HashSet.ofList (s.getList "EXPORTED_FUNCTIONS").toList
      let graph ← unwrapJsPass (Js.emitDceGraphChecked jsCode wasmExports wasmImports rootExports)
      let dceRes := Wasm.runMetaDce wasmMod graph
      wasmMod := dceRes.wasmModule
      jsCode ← unwrapJsPass (Js.applyDceGraphRemovalsChecked jsCode dceRes.unusedNodes)
      jsCode ← unwrapJsPass (Js.runJsDceChecked jsCode false)

    -- 3b. Import/export minification AFTER MetaDCE so DCE sees real names!
    if doMinifyNames then
      let (minMod, minifyMap) := Wasm.minifyImportsAndExports wasmMod true true doMinifyMods
      wasmMod := minMod
      jsCode := Js.applyImportAndExportNameChanges jsCode minifyMap
      if !minMapFile.isEmpty then
        let mut mapLines : Array String := #[]
        for (_, oldImp, newImp) in minifyMap.imports do
          mapLines := mapLines.push s!"{newImp}:{oldImp}"
        for (oldExp, newExp) in minifyMap.exports do
          mapLines := mapLines.push s!"{newExp}:{oldExp}"
        for (oldMod, newMod) in minifyMap.modules do
          mapLines := mapLines.push s!"{newMod}:{oldMod}"
        IO.FS.writeFile minMapFile ("\n".intercalate mapLines.toList ++ (if mapLines.isEmpty then "" else "\n"))

    let closureLevel := s.getInt "USE_CLOSURE_COMPILER"
    if closureLevel >= 1 then
      if closureLevel >= 2 && !s.getBool "ALLOW_UNVERIFIED_CLOSURE" then
        match checkRetiredClosure s with
        | .ok () => pure ()
        | .error msg => throw (IO.userError msg)
      if !s.getBool "ALLOW_UNVERIFIED_CLOSURE" then
        -- Drop-in parity (#48): warn and run verified safe AST minification + JSDCE (zero unsafe custom mangling!)
        IO.eprintln "emcc: warning: --closure 1 uses verified AST minification + JSDCE instead of Google Closure Compiler; use --js-transform to run an external Closure Compiler"
        jsCode ← unwrapJsPass (Js.runJsDceChecked jsCode true)
        jsCode ← unwrapJsPass (Js.minifyJsAstChecked jsCode)
      else
        -- Opt-in legacy `--closure 1/2` via `-sALLOW_UNVERIFIED_CLOSURE=1`
        let mut externPaths : Array System.FilePath := #[]
        let builtinExterns := cfg.pathFromRoot "src/closure-externs/closure-externs.js"
        if ← isRegularFile builtinExterns then
          externPaths := externPaths.push builtinExterns
        let mut ci := 0
        while h : ci < opts.closureArgs.size do
          let ca := opts.closureArgs[ci]
          if ca.startsWith "--externs=" then
            externPaths := externPaths.push (System.FilePath.mk (strDrop ca 10))
            ci := ci + 1
          else if ca == "--externs" then
            match opts.closureArgs[ci + 1]? with
            | some nxt =>
              externPaths := externPaths.push (System.FilePath.mk nxt)
              ci := ci + 2
            | none =>
              ci := ci + 1
          else
            ci := ci + 1
        let mut externSources : Array String := #[]
        for ep in externPaths do
          if ← isRegularFile ep then
            externSources := externSources.push (← IO.FS.readFile ep)
          else
            throw (IO.userError s!"Closure externs file not found: {ep}")
        let externNames := Js.parseClosureExterns externSources
        jsCode ← unwrapJsPass (Js.runClosureOptimizeChecked jsCode (closureLevel >= 2) externNames)
    else if (optLevel >= 2 || shrinkLevel >= 1) && debugLevel == 0 && !opts.noMinify then
      -- Track B+ (#47/#48): AST-based simplification + compact AST printer with round-trip verification
      jsCode ← unwrapJsPass (Js.minifyJsAstChecked jsCode)
    IO.FS.writeFile jsPath jsCode

    -- 3c. Run user `--js-transform <cmd>` in place on `jsPath` if requested
    if let some transformCmd := opts.jsTransform then
      let parts := match shlexSplit transformCmd with
        | .ok toks => toks
        | .error _ => (transformCmd.splitOn " ").filter (fun (s : String) => !s.isEmpty) |>.toArray
      if h : parts.size > 0 then
        let prog := parts[0]
        let tArgs := (parts.extract 1 parts.size).push jsPath.toString
        checkCall cfg prog tArgs

  -- 4. Emit symbol map (`--emit-symbol-map`) from Wasm `name` section (BEFORE stripping `name`!)
  if opts.emitSymbolMap then
    let nameSec := Wasm.parseNameSection wasmMod
    let mut symLines : Array String := #[]
    let sorted := nameSec.funcNames.toList.toArray.qsort fun a b => a.1 < b.1
    for (idx, nm) in sorted do
      symLines := symLines.push s!"{idx}:{nm}"
    let mapPath :=
      match jsTarget with
      | some jp => System.FilePath.mk (jp.toString ++ ".symbols")
      | none => System.FilePath.mk (wasmTarget.toString ++ ".symbols")
    IO.FS.writeFile mapPath ("\n".intercalate symLines.toList ++ (if symLines.isEmpty then "" else "\n"))
  -- Now strip `name` section if `-g0` and `--profiling-funcs` (`EMIT_NAME_SECTION`) was not requested
  if debugLevel == 0 && !hasSourceMap && !hasSepDwarf && !s.getBool "EMIT_NAME_SECTION" && opts.emitSymbolMap then
    wasmMod := Wasm.stripOptSections wasmMod { stripDebug := true }

  -- 5. Separate DWARF (`-gseparate-dwarf[=file]`)
  if hasSepDwarf then
    if s.getBool "WASM" && s.getBool "VALIDATE_WASM" then
      match Wasm.Spec.validateWasmModule wasmMod with
      | .ok () => pure ()
      | .error err =>
        throw (IO.userError s!"internal compiler error: post-link Wasm validation failed: {err}")
    let dwarfPath :=
      if sepDwarfRaw == "1" || sepDwarfRaw == "true" then System.FilePath.mk (wasmTarget.toString ++ ".debug.wasm")
      else System.FilePath.mk sepDwarfRaw
    let encoded := Wasm.encodeModule wasmMod
    IO.FS.writeBinFile dwarfPath encoded
    let stripped := (Wasm.stripDebugSectionsRaw encoded).toOption.getD encoded
    let url := if sepDwarfUrl.isEmpty then pathBasename dwarfPath.toString else sepDwarfUrl
    let urlBytes := url.toUTF8
    let payload := Encoding.encodeUleb urlBytes.size ++ urlBytes
    let withExt := (Wasm.replaceOrAppendCustomSectionRaw stripped "external_debug_info" payload).toOption.getD stripped
    IO.FS.writeBinFile wasmTarget withExt
  else
    -- 6. Split instrumentation (`--split-module` / `SPLIT_MODULE`)
    if s.getBool "SPLIT_MODULE" then
      wasmMod := Wasm.instrumentForSplit wasmMod
    -- 7. Write updated Wasm binary (or fail closed on retired legacy WASM2JS `#26`)
    if !s.getBool "WASM" || s.getBool "WASM2JS" then
      if let .error err := checkRetiredWasm2Js s then
        throw (IO.userError err)
      if let some jsPath := jsTarget then
        let w2jsCode := Wasm.compileWasm2Js wasmMod
        let jsCode ← IO.FS.readFile jsPath
        let injected :=
          w2jsCode ++ "\n" ++
          "if (typeof Module === 'undefined') var Module = {};\n" ++
          "Module['instantiateWasm'] = (imports, cb) => {\n" ++
          "  var exp = __wasm2jsInstantiate__(imports);\n" ++
          "  cb({ exports: exp }, {});\n" ++
          "  return exp;\n" ++
          "};\n" ++ jsCode
        IO.FS.writeFile jsPath injected
        removeRecursive wasmTarget
    else
      let mut finalMod := wasmMod
      if s.getBool "WASM_ESM_INTEGRATION" then
        if let some jp := jsTarget then
          let jsName := "./" ++ pathBasename jp.toString
          finalMod := Wasm.rewriteImportModules wasmMod (fun m => if m == "env" || m == "wasi_snapshot_preview1" then jsName else m)
      -- Opt-in certified Wasm 3.0 validation gate (`-sVALIDATE_WASM=1`), after ALL Wasm passes (`#9`)
      if s.getBool "VALIDATE_WASM" then
        match Wasm.Spec.validateWasmModule finalMod with
        | .ok () => pure ()
        | .error err =>
          throw (IO.userError s!"internal compiler error: post-link Wasm validation failed: {err}")
      let outBytes := Wasm.encodeModule finalMod
      IO.FS.writeBinFile wasmTarget outBytes
      -- 7b. Post-optimization DWARF Source Map v3 extraction (`-gsource-map`, `#53`):
      -- Runs AFTER Phase 8 Wasm passes rewrite code offsets and BEFORE stripping DWARF!
      if hasSourceMap && (← isRegularFile wasmTarget) then
        let (srcs, ents) ← Tools.extractDwarfMappings cfg wasmTarget
        let mapJson ← Tools.buildSourceMapV3Json srcs ents (s.getInt "GENERATE_SOURCE_MAP" >= 2)
        IO.FS.writeFile (wasmTarget.toString ++ ".map") mapJson
        if debugLevel < 3 then
          let strippedMod := Wasm.stripOptSections wasmMod { stripDwarf := true }
          IO.FS.writeBinFile wasmTarget (Wasm.encodeModule strippedMod)

  -- 8. SINGLE_FILE=1: substitute upstream `<<< WASM_BINARY_DATA >>>` placeholder directly inside JS!
  if s.getBool "SINGLE_FILE" && s.getBool "WASM" then
    if let some jsPath := jsTarget then
      if ← isRegularFile wasmTarget then
        let wBytes ← IO.FS.readBinFile wasmTarget
        let mut jsCode ← IO.FS.readFile jsPath
        if s.getBool "SINGLE_FILE_BINARY_ENCODE" then
          let binLit := binaryEncodeJsString wBytes
          jsCode := jsCode.replace "\"<<< WASM_BINARY_DATA >>>\"" binLit
          jsCode := jsCode.replace "\"<<< WASM_BINARY_SIZE >>>\"" (toString wBytes.size)
        else
          let b64 := Encoding.base64Encode wBytes
          jsCode := jsCode.replace "<<< WASM_BINARY_DATA >>>" b64
        IO.FS.writeFile jsPath jsCode
        removeRecursive wasmTarget

  -- 9. MODULARIZE=1 / EXPORT_ES6=1: wrap generated JS using upstream `src/modularize.js`!
  if s.getBool "MODULARIZE" && s.getStr "MODULARIZE" != "instance" then
    if let some jsPath := jsTarget then
      if ← isRegularFile jsPath then
        let innerJs ← IO.FS.readFile jsPath
        let wrapped ← modularizeJs cfg s innerJs
        IO.FS.writeFile jsPath wrapped

  curMd := Wasm.updateMetadata wasmMod curMd
  return curMd

/--
Final JS/HTML emitting stage (port of `tools/link.py:phase_final_emitting`):
`fixJsMangling`, `--extern-pre-js`/`--extern-post-js`, license header, EOL normalization,
HTML shell generation, and executable shebang.
-/
def phaseFinalEmitting (cfg : Config) (s : SettingsManager) (opts : EmccOptions)
    (target : System.FilePath) (oformat : OFormat)
    (jsTarget : Option System.FilePath) (wasmTarget : System.FilePath) : IO Unit := do
  if let some jp := jsTarget then
    if ← isRegularFile jp then
      let mut js ← IO.FS.readFile jp
      js := Js.fixJsMangling js
      let mut preExt := ""
      for f in opts.externPreJs do
        if ← isRegularFile f then preExt := preExt ++ (← IO.FS.readFile f) ++ "\n"
      let mut postExt := ""
      for f in opts.externPostJs do
        if ← isRegularFile f then postExt := postExt ++ "\n" ++ (← IO.FS.readFile f)
      js := preExt ++ js ++ postExt
      js := Js.handleLicense js (s.getBool "EMIT_EMSCRIPTEN_LICENSE")
      if opts.outputEol != "\n" then js := Js.convertLineEndings js opts.outputEol
      if opts.executable || oformat == .bare then
        let nodeCmd := cfg.nodeJs[0]?.getD "/usr/bin/env node"
        js := s!"#!{nodeCmd}\n" ++ js
      IO.FS.writeFile jp js

  if oformat == .html then
    if let some jp := jsTarget then
      if s.getBool "MINIMAL_RUNTIME" then
        generateMinimalRuntimeHtml cfg.emscriptenRoot s opts.shellHtml jp wasmTarget target
      else
        generateTraditionalHtml cfg.emscriptenRoot s opts.shellHtml jp target

/-- Pure predicate checking whether raw bytes represent a Wasm `dylink.0` side module (`#53`). -/
def isDylinkWasmModule (bytes : ByteArray) : Bool :=
  match Wasm.parseModule bytes with
  | .ok m => m.customSections.any fun cs => cs.name == "dylink.0"
  | .error _ => false

/--
Execute the full 10-phase Emscripten link pipeline (100% Pure Lean 4 + LLVM `wasm-ld` ONLY!).
-/
def runLink (cfg : Config) (cache : Cache) (tf : TempFiles) (s0 : SettingsManager)
    (fm : FeatureMatrix) (opts : EmccOptions) (linkerInputs : Array String)
    (extraLinkerFlags : Array String) (target : System.FilePath) (oformat : OFormat)
    (userRequestedExports : Std.HashSet String) (diag : DiagnosticsState := default) : IO Unit := do
  -- Phase 1: Linker setup, browser min-version matrix & incompatible-settings validation (`#54`)
  let mut s ← phaseLinkerSetup s0 fm opts target oformat userRequestedExports diag

  -- Determine target output filenames (`.wasm`, `.js`/`.mjs`, `.html`)
  let baseStem := unsuffixed target.toString
  let (wasmTarget, jsTarget) : System.FilePath × Option System.FilePath :=
    match oformat with
    | .wasm => (target, none)
    | .html => (System.FilePath.mk (baseStem ++ ".wasm"), some (System.FilePath.mk (baseStem ++ ".js")))
    | .mjs => (System.FilePath.mk (baseStem ++ ".wasm"), some target)
    | .js | .bare => (System.FilePath.mk (baseStem ++ ".wasm"), some target)
    | .object => (target, none)

  -- Phase 1b: For `MAIN_MODULE`, detect Wasm `dylink.0` side modules passed on the command line (`#53`)
  -- and record them in `RUNTIME_LINKED_LIBS` instead of passing shared modules to `wasm-ld` as static objects.
  let mut allLinkerInputs : Array String := #[]
  if s.getBool "MAIN_MODULE" then
    let mut rtLibs := s.getList "RUNTIME_LINKED_LIBS"
    for inp in linkerInputs do
      if !inp.startsWith "-" && (← isRegularFile inp) then
        let bytes ← IO.FS.readBinFile inp
        if isDylinkWasmModule bytes then
          let libName := pathBasename inp
          if !rtLibs.contains libName then
            rtLibs := rtLibs.push libName
        else
          allLinkerInputs := allLinkerInputs.push inp
      else
        allLinkerInputs := allLinkerInputs.push inp
    if !rtLibs.isEmpty then
      s := s.setRaw "RUNTIME_LINKED_LIBS" (.list rtLibs)
  else
    allLinkerInputs := linkerInputs

  -- Phase 2: Package `--preload-file` and `--embed-file` in-process via Pure Lean FilePackager!
  if !opts.preloadFiles.isEmpty || !opts.embedFiles.isEmpty then
    let dataTarget := baseStem ++ ".data"
    let pkgJsPath ← tf.get ".js" "file_packager"
    let embedObjPath ←
      if !opts.embedFiles.isEmpty && opts.preloadFiles.isEmpty then
        some <$> tf.get ".o" "embedded_files"
      else pure none
    let fpOpts : Tools.FilePackagerOptions := {
      dataTarget := dataTarget
      preloadSpecs := opts.preloadFiles
      embedSpecs := opts.embedFiles
      excludes := opts.excludeFiles
      jsOutput := some pkgJsPath.toString
      objOutput := embedObjPath.map (·.toString)
      usePreloadCache := opts.usePreloadCache
      usePreloadPlugins := opts.usePreloadPlugins
      lz4 := s.getBool "LZ4"
      exportEs6 := s.getBool "EXPORT_ES6"
      wasm64 := s.getBool "MEMORY64"
      fromEmcc := true
    }
    let _ ← Tools.runFilePackager cfg fpOpts
    if let some objP := embedObjPath then
      allLinkerInputs := allLinkerInputs.push objP.toString
    if ← isRegularFile pkgJsPath then
      let sz := (← pkgJsPath.metadata).byteSize
      if sz > 0 then
        s := s.setRaw "PRE_JS_FILES" (.list (s.getList "PRE_JS_FILES" ++ #[pkgJsPath.toString]))
    s := s.setRaw "FORCE_FILESYSTEM" (.int 1)

  -- Phase 3: Compute JS library symbol table (`--symbols-only`) in Pure Lean!
  let srcDir := cfg.pathFromRoot "src"
  let symInfo ←
    if s.getBool "SIDE_MODULE" then pure ({} : Js.JsSymInfo)
    else Js.runJsSymbolsOnly s srcDir

  let jsStubPath ←
    if s.getBool "SIDE_MODULE" then pure none
    else do
      let sp ← tf.get ".so" "libemscripten_js_symbols"
      writeJsSymbolsStub sp symInfo
      pure (some sp)

  if !symInfo.extraLibraryFuncs.isEmpty then
    s := s.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE"
      (.list (dedupPreserveOrder (s.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" ++ symInfo.extraLibraryFuncs)))

  -- Propagate native C/Wasm dependencies of DEFAULT_LIBRARY_FUNCS_TO_INCLUDE into EXPORT_IF_DEFINED
  -- so JS runtime hooks (pthreads, dylink, embind, etc.) always receive the Wasm exports they call!
  if !s.getBool "SIDE_MODULE" then
    let mut expIfDef := s.getList "EXPORT_IF_DEFINED"
    for libSym in s.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" do
      if let some nativeDeps := symInfo.deps.get? libSym then
        for nd in nativeDeps do
          expIfDef := expIfDef.push nd
    s := s.setRaw "EXPORT_IF_DEFINED" (.list (dedupPreserveOrder expIfDef))

  -- Phase 4: Port libraries + System libraries (`SystemLibs.lean`)
  let portLibs ← portsGetLibs cfg cache s opts opts.usePorts
  let sysLibFlags ← calculateSystemLibs cfg cache s opts
  let mut linkInputsWithPorts := allLinkerInputs ++ portLibs

  if s.getBool "EMBIND" && !opts.nostdlib && !opts.nodefaultlibs then
    let usable := getUsableSystemLibraries s
    if let some embSpec := usable.get? "libembind" then
      let embPath := cache.getLibName s opts embSpec.fileName
      if !(← isRegularFile embPath) then
        let _ ← buildSystemLib cfg cache s opts embSpec
      linkInputsWithPorts := linkInputsWithPorts.push (embSpec.getLinkFlag cache s opts)

  -- Phase 5: Link with LLVM `wasm-ld` ONLY!
  let tempWasm ← tf.get ".wasm" "linked"
  let ldFlags := buildWasmLdFlags cfg cache s opts linkInputsWithPorts tempWasm sysLibFlags jsStubPath extraLinkerFlags
  runWasmLd cfg tf ldFlags
  if cfg.skipSubprocs then
    return ()

  -- Phase 6: Pure Lean Emscript (checks `-sERROR_ON_SIGNATURE_MISMATCH=1` on the parsed module
  -- without re-reading `tempWasm`, then finalizes Wasm + metadata + Pure Lean JS compiler!)
  let sourceMapUrl : Option String :=
    if s.getBool "GENERATE_SOURCE_MAP" then
      some (opts.sourceMapBase ++ pathBasename wasmTarget.toString ++ ".map")
    else none
  let (sAfter, md, fwd) ← runEmscript cfg cache s tempWasm wasmTarget jsTarget userRequestedExports true sourceMapUrl symInfo.deps opts.jsEvalMode
  s := sAfter

  -- Phase 7: Emit TypeScript `.d.ts` if requested (`--emit-tsd` / `--embind-emit-tsd`)
  if !opts.emitTsd.isEmpty then
    let wasmModOpt : Option Wasm.WasmModule ←
      if ← isRegularFile wasmTarget then
        let raw ← IO.FS.readBinFile wasmTarget
        pure (Wasm.parseModule raw).toOption
      else pure none
    IO.FS.writeFile opts.emitTsd (createTsd s md wasmModOpt)

  -- Phase 8: Pure Lean Wasm/JS post-link optimizations + post-opt `-gsource-map` extraction (`#53`)!
  let allAsyncFuncs := dedupPreserveOrder (symInfo.asyncFuncs ++ fwd.asyncFuncs)
  let _ ← phasePostLinkOptimize cfg s opts wasmTarget jsTarget md allAsyncFuncs

  -- Phase 9: Final JS & HTML emitting
  phaseFinalEmitting cfg s opts target oformat jsTarget wasmTarget

end LeanEmscripten
