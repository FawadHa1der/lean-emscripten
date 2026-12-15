import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Config
import LeanEmscripten.Process
import LeanEmscripten.ResponseFile
import LeanEmscripten.TempFiles
import LeanEmscripten.Settings
import LeanEmscripten.Cmdline
import LeanEmscripten.Cache
import LeanEmscripten.Compile
import LeanEmscripten.Js.Jsifier

namespace LeanEmscripten

/-- Standard Wasm constructor function symbol name (`__wasm_call_ctors`). -/
def wasmCallCtorsName : String := "__wasm_call_ctors"

/--
Build the cross-compilation environment overlay used by `emconfigure`, `emmake`, and `emcmake`
(exact port of `tools/building.py:get_building_env`).
-/
def getBuildingEnv (cfg : Config) (cache : Cache) (toolDir : System.FilePath)
    (native : Bool := false) : IO EnvOverlay := do
  let emcc := (toolDir / ("emcc" ++ wrapperSuffix)).toString
  let emxx := (toolDir / ("em++" ++ wrapperSuffix)).toString
  let emar := (toolDir / ("emar" ++ wrapperSuffix)).toString
  let emranlib := (toolDir / ("emranlib" ++ wrapperSuffix)).toString
  let emnm := (toolDir / ("emnm" ++ wrapperSuffix)).toString
  let sysroot := cache.getSysroot.toString
  let pkgConfigDir := (cache.getSysroot / "lib" / "pkgconfig").toString
  let curPath := (← IO.getEnv "PATH").getD ""
  let pathSep := System.SearchPath.separator.toString
  let newPath := if curPath.isEmpty then toolDir.toString else toolDir.toString ++ pathSep ++ curPath
  if native then
    return #[
      ("EMMAKEN_JUST_CONFIGURE", none)
    ]
  return #[
    ("CC", some emcc),
    ("CXX", some emxx),
    ("AR", some emar),
    ("RANLIB", some emranlib),
    ("NM", some emnm),
    ("LDSHARED", some emcc),
    ("LD", some emcc),
    ("PKG_CONFIG_LIBDIR", some pkgConfigDir),
    ("PKG_CONFIG_PATH", some pkgConfigDir),
    ("EMSCRIPTEN", some cfg.emscriptenRoot.toString),
    ("EMSCRIPTEN_SYSROOT", some sysroot),
    ("CROSS_COMPILE", some (toolDir.toString ++ "/em")),
    ("HOST_CC", some (cfg.clangTool false)),
    ("HOST_CXX", some (cfg.clangTool true)),
    ("PATH", some newPath)
  ]

/--
Generate the `#STUB` symbol library (`libemscripten_js_symbols.so`) consumed by LLVM `wasm-ld`
so the linker knows every symbol provided by Emscripten's JS libraries and pulls in any native
C/C++ symbols they transitively depend on (exact port of `tools/link.py:generate_js_symbols_stub`).
-/
def writeJsSymbolsStub (outPath : System.FilePath) (symInfo : Js.JsSymInfo) : IO Unit := do
  let mut lines : Array String := #["#STUB"]
  let keys := symInfo.deps.toList.toArray.qsort fun a b => a.1 < b.1
  for (sym, nativeDeps) in keys do
    -- Only non-`$` (Wasm-callable) symbols belong in the wasm-ld stub file
    if !sym.startsWith "$" && !sym.isEmpty then
      if nativeDeps.isEmpty then
        lines := lines.push (sym ++ ":")
      else
        let depStr := ", ".intercalate nativeDeps.toList
        lines := lines.push s!"{sym}: {depStr}"
  IO.FS.writeFile outPath ("\n".intercalate lines.toList ++ "\n")

/-- Pure undefined-symbol flag selector for `wasm-ld` (`tools/building.py:180-181`):
never emits `--allow-undefined`; uses `--import-undefined` only when `errorOnUndef = false`
and `--unresolved-symbols=import-dynamic` is not already active. -/
def wasmLdUndefSymbolFlags (errorOnUndef hasImportDynamic : Bool) : Array String :=
  if !errorOnUndef && !hasImportDynamic then #["--import-undefined"] else #[]

/-- Pure export selector for `__cxa_demangle`: gated strictly on `DEMANGLE_SUPPORT`. -/
def demangleExportSyms (demangleSupport : Bool) : Array String :=
  if demangleSupport then #["__cxa_demangle"] else #[]

/--
Compute full `wasm-ld` command-line flags for linking an executable or side module
(complete port of `tools/building.py:lld_flags` & `link_lld`).
-/
def buildWasmLdFlags (cfg : Config) (cache : Cache) (s : SettingsManager) (opts : EmccOptions)
    (inputFiles : Array String) (outWasm : System.FilePath)
    (systemLibFlags : Array String) (jsStubFile : Option System.FilePath)
    (extraLinkerFlags : Array String) : Array String := Id.run do
  let mut flags : Array String := #["-o", outWasm.toString]

  -- Add user inputs and `-L` / `-l` / `-Wl,...` flags
  flags := flags ++ inputFiles

  -- Library search path for sysroot target variant
  let libDir := cache.getLibDir s opts
  flags := flags.push ("-L" ++ libDir.toString)

  -- System libraries (`-lc`, `-lcompiler_rt`, `-lc++`, `crt1.o`, etc.)
  flags := flags ++ systemLibFlags

  -- JS symbols `#STUB` file (unless SIDE_MODULE or STANDALONE_WASM without JS)
  if let some stub := jsStubFile then
    if !s.getBool "SIDE_MODULE" then
      flags := flags.push stub.toString

  -- LLVM backend flags (`-mllvm ...`)
  flags := flags ++ getLlvmBackendFlags s

  -- LTO optimization level in wasm-ld
  if opts.lto.isSome then
    let optLv := s.getInt "OPT_LEVEL"
    let ltoO := if optLv >= 2 then 2 else optLv
    flags := flags.push s!"--lto-O{ltoO}"

  -- 64-bit memory mode
  if s.getBool "MEMORY64" then
    flags := flags.push "-mwasm64"

  -- Stack configuration (always explicit since LLVM 24 defaults --stack-first)
  let stackSize := s.getInt "STACK_SIZE"
  if stackSize > 0 then
    flags := flags ++ #["-z", s!"stack-size={stackSize}"]
  if s.getBool "STACK_FIRST" then
    flags := flags.push "--stack-first"
  else
    flags := flags.push "--no-stack-first"
  let globalBase := s.getInt "GLOBAL_BASE"
  if globalBase > 0 && !s.getBool "SIDE_MODULE" && !s.getBool "STACK_FIRST" then
    flags := flags.push s!"--global-base={globalBase}"

  -- Memory configuration
  if !s.getBool "SIDE_MODULE" then
    let initMem := s.getInt "INITIAL_MEMORY"
    if initMem > 0 then
      flags := flags.push s!"--initial-memory={initMem}"
    if s.getBool "IMPORTED_MEMORY" then
      flags := flags.push "--import-memory"
    if s.getBool "SHARED_MEMORY" then
      flags := flags.push "--shared-memory"
      let maxMem := s.getInt "MAXIMUM_MEMORY"
      if maxMem > 0 then
        flags := flags.push s!"--max-memory={maxMem}"
    else if s.getBool "ALLOW_MEMORY_GROWTH" then
      let maxMem := s.getInt "MAXIMUM_MEMORY"
      if maxMem > 0 then
        flags := flags.push s!"--max-memory={maxMem}"
    else
      flags := flags.push "--no-growable-memory"

  -- Function table configuration
  if s.getBool "MAIN_MODULE" || s.getBool "SIDE_MODULE" then
    flags := flags.push "--experimental-pic"
    if s.getBool "SIDE_MODULE" then
      flags := flags.push "--shared"
      if s.getInt "SIDE_MODULE" == 1 then
        flags := flags.push "--export-all"
    else
      flags := flags.push "--export-dynamic"
      flags := flags.push "--unresolved-symbols=import-dynamic"
      flags := flags.push "--growable-table"
      if s.getInt "MAIN_MODULE" == 1 then
        flags := flags.push "--export-all"
  else
    flags := flags.push "--table-base=1"
    if s.getBool "ALLOW_TABLE_GROWTH" then
      flags := flags.push "--growable-table"

  if !s.getBool "SIDE_MODULE" then
    flags := flags.push "--export-table"

  -- Entry point
  if s.getBool "STANDALONE_WASM" && !s.getBool "SIDE_MODULE" then
    if s.getBool "EXPECT_MAIN" then
      flags := flags.push "--entry=_start"
    else
      flags := flags.push "--no-entry"
      flags := flags.push "--export-if-defined=_initialize"
  else if s.getBool "PROXY_TO_PTHREAD" && !s.getBool "SIDE_MODULE" then
    flags := flags.push "--entry=_emscripten_proxy_main"
  else
    flags := flags.push "--no-entry"

  -- Exports
  let mut exported : Std.HashSet String := {}
  let addExport (nm : String) (mandatory : Bool) (fl : Array String) (ex : Std.HashSet String) : Array String × Std.HashSet String :=
    if nm.isEmpty || ex.contains nm then (fl, ex)
    else
      let flag := if mandatory then s!"--export={nm}" else s!"--export-if-defined={nm}"
      (fl.push flag, ex.insert nm)

  -- Mandatory core runtime exports (matching upstream `tools/link.py`)
  if !s.getBool "SIDE_MODULE" then
    for reqExp in #[
      "__wasm_call_ctors", "emscripten_stack_init", "emscripten_stack_get_current",
      "emscripten_stack_get_free", "emscripten_stack_get_base", "emscripten_stack_get_end",
      "_emscripten_stack_restore", "_emscripten_stack_alloc", "stackSave", "stackRestore", "stackAlloc",
      "_emscripten_tempret_set", "_emscripten_tempret_get"
    ] do
      let (fl', ex') := addExport reqExp false flags exported
      flags := fl'; exported := ex'
    -- Always export main / __main_argc_argv if defined!
    for mainSym in #["main", "__main_argc_argv", "__original_main", "__errno_location", "malloc", "free", "setThrew", "fflush"] do
      let (fl', ex') := addExport mainSym false flags exported
      flags := fl'; exported := ex'
    if s.getBool "DEMANGLE_SUPPORT" then
      for dmSym in demangleExportSyms true do
        let (fl', ex') := addExport dmSym false flags exported
        flags := fl'; exported := ex'
    if s.getBool "PTHREADS" then
      for ptSym in #["_emscripten_thread_init", "_emscripten_thread_exit", "_emscripten_thread_crashed",
                     "_emscripten_tls_init", "pthread_self", "__pthread_tsd_run_dtors",
                     "_emscripten_check_mailbox", "_emscripten_proxy_main", "emscripten_main_runtime_thread_id"] do
        let (fl', ex') := addExport ptSym false flags exported
        flags := fl'; exported := ex'
    if s.getBool "WASM_EXCEPTIONS" then
      if !s.getBool "STANDALONE_WASM" then
        flags := flags.push "-u__trap"
      for ehSym in #["__cpp_exception", "__c_longjmp", "__trap"] do
        let (fl', ex') := addExport ehSym false flags exported
        flags := fl'; exported := ex'
    else if s.getInt "DISABLE_EXCEPTION_CATCHING" != 1 then
      flags := flags ++ #["-u__cxa_can_catch", "-u_emscripten_tempret_set", "-u_emscripten_tempret_get"]
      for ehSym in #[
        "__cxa_can_catch", "__cxa_increment_exception_refcount",
        "__cxa_decrement_exception_refcount", "__cxa_is_pointer_type",
        "__cxa_free_exception", "__get_exception_message"
      ] do
        let (fl', ex') := addExport ehSym false flags exported
        flags := fl'; exported := ex'

  -- SAFE_HEAP JS runtime (`SAFE_HEAP_INDEX`) calls `_sbrk(0)` and `_emscripten_stack_get_base()`
  if s.getBool "SAFE_HEAP" then
    for shSym in #["sbrk", "emscripten_stack_get_base"] do
      let (fl', ex') := addExport shSym false flags exported
      flags := fl'; exported := ex'

  -- ASan JS runtime (`_asan_js_check_index`) calls `___asan_loadN` / `___asan_storeN`
  if s.getBool "USE_ASAN" then
    for asanSym in #["__asan_loadN", "__asan_storeN"] do
      let (fl', ex') := addExport asanSym false flags exported
      flags := fl'; exported := ex'

  -- Export `EXPORT_IF_DEFINED` and `REQUIRED_EXPORTS` from `settings_internal.js`
  -- (includes `__start_em_asm`, `__stop_em_asm`, `__start_em_js`, `__stop_em_js`,
  --  `__start_em_lib_deps`, `__stop_em_lib_deps`, `__start_em_embind`, `__stop_em_embind`)
  for eid in s.getList "EXPORT_IF_DEFINED" do
    let (fl', ex') := addExport eid false flags exported
    flags := fl'; exported := ex'
  for req in s.getList "REQUIRED_EXPORTS" do
    let (fl', ex') := addExport req false flags exported
    flags := fl'; exported := ex'

  -- User-requested EXPORTED_FUNCTIONS
  for ef in s.getList "EXPORTED_FUNCTIONS" do
    let raw := demangleCSymbol ef
    if raw == "main" then
      let (fl1, ex1) := addExport "main" false flags exported
      let (fl2, ex2) := addExport "__main_argc_argv" false fl1 ex1
      flags := fl2; exported := ex2
    else
      let (fl', ex') := addExport raw false flags exported
      flags := fl'; exported := ex'

  -- Always export `memory` unless IMPORTED_MEMORY or SIDE_MODULE
  if !s.getBool "IMPORTED_MEMORY" && !s.getBool "SIDE_MODULE" then
    flags := flags.push "--export-memory"

  -- Undefined symbols policy (matches upstream `tools/building.py:180-181`:
  -- `--import-undefined` imports undefined functions while keeping undefined data a hard link error!)
  flags := flags ++ wasmLdUndefSymbolFlags (s.getBool "ERROR_ON_UNDEFINED_SYMBOLS") (flags.contains "--unresolved-symbols=import-dynamic")

  -- Debug info stripping when -g0 (keep `name` section if `--emit-symbol-map`, `--profiling-funcs`,
  -- or opt-in post-link passes need function/global names; `stripOptSections` still strips it afterward when `-g0`!)
  let debugLv := s.getInt "DEBUG_LEVEL"
  let hasSourceMap := s.getBool "GENERATE_SOURCE_MAP"
  let sepDwarfRaw := s.getStr "SEPARATE_DWARF"
  let hasSepDwarf := !sepDwarfRaw.isEmpty && sepDwarfRaw != "0" && sepDwarfRaw != "false"
  let keepNameSec := opts.emitSymbolMap || s.getBool "EMIT_NAME_SECTION" ||
    s.getBool "ELASTIC_STACK" || s.getBool "WASM_TAIL_CALL_HOIST_SP" ||
    s.getBool "ERROR_ON_SIGNATURE_MISMATCH" ||
    !(s.getList "WASM_NO_INLINE_FUNCS").isEmpty
  if debugLv == 0 && !hasSourceMap && !hasSepDwarf && !keepNameSec then
    flags := flags.push "--strip-debug"

  -- Relocatable / `-r`
  if opts.relocatable then
    flags := flags.push "-r"

  -- User `-Wl,...` / `-Xlinker` flags
  flags := flags ++ extraLinkerFlags

  let _ := cfg
  return flags

/--
Invoke LLVM `wasm-ld` with automatic response-file wrapping when command line exceeds 7000 chars.
-/
def runWasmLd (cfg : Config) (tf : TempFiles) (flags : Array String) : IO Unit := do
  let totalLen := flags.foldl (fun acc f => acc + f.length + 1) 0
  let actualFlags ←
    if totalLen > 7000 then
      let rsp ← tf.get ".rsp" "wasm_ld_"
      writeResponseFile rsp flags
      pure #[s!"@{rsp}"]
    else
      pure flags
  checkCall cfg (cfg.llvmTool "wasm-ld") actualFlags

end LeanEmscripten
