import Std.Data.HashMap
import Std.Data.HashSet
import Lean.Data.Json
import LeanEmscripten.Utils
import LeanEmscripten.Encoding.Hash
import LeanEmscripten.Config
import LeanEmscripten.Diagnostics
import LeanEmscripten.Settings
import LeanEmscripten.Cmdline
import LeanEmscripten.Cache
import LeanEmscripten.TempFiles
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser
import LeanEmscripten.Wasm.Encoder
import LeanEmscripten.Wasm.Metadata
import LeanEmscripten.Wasm.Finalize
import LeanEmscripten.Wasm.CtorEval
import LeanEmscripten.Wasm.Optimize
import LeanEmscripten.Js.Manipulation
import LeanEmscripten.Js.Jsifier

namespace LeanEmscripten

/-- Check if a symbol is an internal Wasm global excluded from JS exports. -/
def isInternalGlobal (name : String) : Bool :=
  name == "__stack_pointer" || name == "__tls_base" || name == "__tls_size" || name == "__tls_align" ||
  name == "__memory_base" || name == "__table_base"

/-- Standard Wasm constructor function name. -/
private def wasmCallCtorsStr : String := "__wasm_call_ctors"

/-- Check if a symbol is a mangled C symbol (`_foo`). -/
private def isCSym (sym : String) : Bool := sym.startsWith "_"

/-- Check whether opening bracket at index 0 matches closing bracket at index `len-1` (ignoring JS strings). -/
private def outerBracketsMatch (s : String) (openCh closeCh : Char) : Bool := Id.run do
  let cs := s.toList.toArray
  if cs.size < 2 || cs[0]! != openCh || cs[cs.size - 1]! != closeCh then return false
  let mut depth : Int := 0
  let mut i : Nat := 0
  while i < cs.size - 1 do
    let c := cs[i]!
    if c == '\'' || c == '"' || c == '`' then
      let q := c
      i := i + 1
      while i < cs.size - 1 && cs[i]! != q do
        if cs[i]! == '\\' && i + 1 < cs.size - 1 then i := i + 2
        else i := i + 1
      i := i + 1
    else
      if c == openCh then depth := depth + 1
      else if c == closeCh then
        depth := depth - 1
        if depth == 0 then return false
      i := i + 1
  return depth == 1

/-- Trim redundant outer quotes/braces/parens from an `EM_ASM` body (`tools/emscripten.py:trim_asm_const_body`). -/
def trimAsmConstBody (body : String) : String := Id.run do
  let mut b := strTrim body
  for _ in [:64] do
    let orig := b
    if b.length > 1 && b.startsWith "\"" && b.endsWith "\"" then
      b := strTrim ((strDropEnd (strDrop b 1) 1).replace "\\\"" "\"")
    if outerBracketsMatch b '{' '}' then
      b := strTrim (strDropEnd (strDrop b 1) 1)
    if outerBracketsMatch b '(' ')' then
      b := strTrim (strDropEnd (strDrop b 1) 1)
    if b == orig then break
  return b

/-- Generate `ASM_CONSTS` entries from extracted `Wasm.Metadata`. -/
def createAsmConsts (md : Wasm.Metadata) : Array (Nat × String) := Id.run do
  let pairs := md.emAsmConsts.toList.toArray.qsort fun a b => a.1 < b.1
  let mut out : Array (Nat × String) := #[]
  for (addr, rawBody) in pairs do
    let body := trimAsmConstBody rawBody
    let mut arity : Nat := 0
    for i in [:16] do
      if strContainsSubstr rawBody s!"${i}" then arity := i + 1
    let argNames := (List.range arity).map fun i => s!"${i}"
    let argsStr := ", ".intercalate argNames
    let fnStr :=
      if strContainsSubstr body "arguments" then s!"function({argsStr}) \{ {body} }"
      else s!"({argsStr}) => \{ {body} }"
    out := out.push (addr, fnStr)
  return out

private def wasmValTypeToSig : Wasm.ValType → String
  | .i32 => "i"
  | .i64 => "j"
  | .f32 => "f"
  | .f64 => "d"
  | .externref | .funcref => "e"
  | _ => "i"

private def wasmValTypeToTs : Wasm.ValType → String
  | .i32 | .f32 | .f64 => "number"
  | .i64 => "bigint"
  | _ => "any"

private def wasmFuncTypeToSig (ft : Wasm.FuncType) : String :=
  let ret := match ft.results[0]? with | some t => wasmValTypeToSig t | none => "v"
  let params := String.join (ft.params.map wasmValTypeToSig).toList
  ret ++ params

/-- Extract the C parameter identifier from a single `EM_JS` parameter declaration (`#49`),
    handling compact pointer syntax (`int*p`, `void**pp`, `const char *const s`) and
    trailing array declarators (`int buf[16]`). Directly proved in `Proofs/JsCoreAndTools.lean`. -/
def extractEmJsParamName (decl : String) : Option String :=
  let isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'
  let trimCs (cs : List Char) : List Char := (cs.dropWhile isWs).reverse.dropWhile isWs |>.reverse
  let s0 := String.ofList (trimCs decl.toList)
  if s0.isEmpty || s0 == "void" then none
  else
    -- Strip trailing `[...]` array declarators (e.g. `int buf[16]` -> `int buf`)
    let rec stripBrackets (fuel : Nat) (cs : List Char) : List Char :=
      match fuel with
      | 0 => cs
      | fuel + 1 =>
        let trimmed := cs.reverse.dropWhile isWs
        match trimmed with
        | ']' :: rest =>
          let afterOpen := (rest.dropWhile (· != '[')).drop 1
          stripBrackets fuel afterOpen.reverse
        | _ => trimmed.reverse
    let cleaned := stripBrackets 8 s0.toList
    let isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$'
    let revIdent := cleaned.reverse.takeWhile isIdentChar
    if revIdent.isEmpty then none
    else some (String.ofList revIdent.reverse)

/-- Generate `EM_JS` JS function declarations from extracted `Wasm.Metadata`. -/
def createEmJs (s : SettingsManager) (md : Wasm.Metadata) : Array String := Id.run do
  let pairs := md.emJsFuncs.toList.toArray.qsort fun a b => a.1 < b.1
  let mut out : Array String := #[]
  for (name, raw) in pairs do
    match raw.splitOn "<::>" with
    | argsRaw :: bodyParts =>
      let body := "<::>".intercalate bodyParts
      let trimmedArgs := strTrim argsRaw
      let innerArgs :=
        if trimmedArgs.startsWith "(" && trimmedArgs.endsWith ")" then
          strTrim (strDropEnd (strDrop trimmedArgs 1) 1)
        else trimmedArgs
      let argNames : List String :=
        if innerArgs.isEmpty || innerArgs == "void" then []
        else
          (innerArgs.splitOn ",").filterMap extractEmJsParamName
      let fnDecl := s!"function {name}({",".intercalate argNames}) {body}"
      let fullDecl := if s.getBool "WASM_ESM_INTEGRATION" then "export " ++ fnDecl else fnDecl
      out := out.push fullDecl
      if s.getBool "MAIN_MODULE" || s.getInt "ASYNCIFY" == 2 then
        if let some ft := md.emJsFuncTypes.get? name then
          out := out.push s!"{name}.sig = '{wasmFuncTypeToSig ft}';"
    | [] => pure ()
  return out

/-- Generate asm.js-style `invoke_<sig>` JS exception/longjmp wrapper (`js_manipulation.py:make_invoke`). -/
def makeInvokeWrapper (sig : String) : String := Id.run do
  let chars := sig.toList
  let retChar := chars.headD 'v'
  let paramChars := chars.tailD []
  let args := (List.range paramChars.length).map fun i => s!"a{i + 1}"
  let allArgs := "index" :: args
  let callArgs := ", ".intercalate args
  let retPrefix := if retChar == 'v' then "" else "return "
  let defaultRet :=
    if retChar == 'v' then ""
    else if retChar == 'j' then "\n    return 0n;"
    else "\n    return 0;"
  s!"function invoke_{sig}({", ".intercalate allArgs}) \{\n" ++
  "  var sp = stackSave();\n" ++
  "  try {\n" ++
  s!"    {retPrefix}getWasmTableEntry(index)({callArgs});\n" ++
  "  } catch(e) {\n" ++
  "    stackRestore(sp);\n" ++
  "    if (!(e instanceof EmscriptenEH)) throw e;\n" ++
  s!"    _setThrew(1, 0);{defaultRet}\n" ++
  "  }\n" ++
  "}"

/-- Disable `SYSCALLS_REQUIRE_FILESYSTEM` if no filesystem syscalls are imported & `!FORCE_FILESYSTEM`. -/
def maybeDisableFilesystem (s : SettingsManager) (imports : Array String) : SettingsManager := Id.run do
  if !s.getBool "FILESYSTEM" || s.getBool "FORCE_FILESYSTEM" || s.getBool "MAIN_MODULE" || s.getBool "WASMFS" then
    return s
  if (s.getList "EXPORTED_RUNTIME_METHODS").contains "FS" then
    return s
  let fsSyscalls : Array String := #[
    "__syscall_openat", "__syscall_stat64", "__syscall_lstat64", "__syscall_fstat64",
    "__syscall_newfstatat", "__syscall_unlinkat", "__syscall_mkdirat", "__syscall_rmdir",
    "__syscall_renameat", "__syscall_chmod", "__syscall_fchmod", "__syscall_faccessat",
    "__syscall_chdir", "__syscall_getcwd", "__syscall_getdents64", "__syscall_readlinkat",
    "__syscall_symlink", "__syscall_symlinkat", "__syscall_truncate64", "__syscall_ftruncate64",
    "__syscall_ioctl", "__syscall_fcntl64", "__syscall_dup", "__syscall_dup3",
    "__syscall_umask",
    "fd_read", "fd_pread", "fd_pwrite", "fd_seek", "fd_close", "fd_sync"
  ]
  let needsFs := imports.any fun imp => fsSyscalls.contains imp
  if !needsFs then
    return s.setRaw "SYSCALLS_REQUIRE_FILESYSTEM" (.int 0)
  return s

/-- Shared link-time check for `-sERROR_ON_SIGNATURE_MISMATCH=1` on an already-parsed `WasmModule`. -/
def checkSignatureMismatchStubs (s : SettingsManager) (m : Wasm.WasmModule) : IO Unit := do
  if s.getBool "ERROR_ON_SIGNATURE_MISMATCH" then
    let stubs := Wasm.findSignatureMismatchStubs m
    if !stubs.isEmpty then
      let preview := String.intercalate ", " (stubs.extract 0 (min stubs.size 10)).toList
      let more := if stubs.size > 10 then s!" (+{stubs.size - 10} more)" else ""
      throw (IO.userError s!"wasm-ld generated {stubs.size} signature_mismatch stub(s) (calls to these trap with `unreachable` at runtime): {preview}{more}")

/--
Finalize Wasm binary using 100% Pure Lean `Wasm.Parser` + `Wasm.Finalize` + `Wasm.Metadata` + `Wasm.Encoder`
(replaces `wasm-emscripten-finalize` + `tools/extract_metadata.py`!).
-/
def finalizeWasmPure (s : SettingsManager) (inWasm outWasm : System.FilePath)
    (sourceMapUrl : Option String := none) : IO Wasm.Metadata := do
  let raw ← IO.FS.readBinFile inWasm
  match Wasm.parseModule raw with
  | .error e => throw (IO.userError s!"failed to parse linked Wasm '{inWasm}': {e}")
  | .ok m =>
    checkSignatureMismatchStubs s m
    let finOpts : Wasm.FinalizeOptions := {
      bigint := s.getBool "WASM_BIGINT"
      dyncallsAll := s.getBool "DYNCALLS"
      dyncallsI64 := !s.getBool "WASM_BIGINT"
      checkStackOverflow := s.getInt "STACK_OVERFLOW_CHECK" >= 2
      sideModule := s.getBool "SIDE_MODULE"
      standaloneWasm := s.getBool "STANDALONE_WASM"
      sourceMapUrl := sourceMapUrl
    }
    let finalized := Wasm.finalizeWasmModule m finOpts
    let md := Wasm.extractMetadata finalized (s.getBool "STANDALONE_WASM")
    IO.FS.writeBinFile outWasm (Wasm.encodeModule finalized)
    return md

/-- Exact match of upstream `tools/shared.py:is_internal_symbol`. -/
private def isInternalSymbol (name : String) : Bool :=
  name == "__start_em_asm" || name == "__stop_em_asm" ||
  name == "__start_em_js" || name == "__stop_em_js" ||
  name == "__start_em_lib_deps" || name == "__stop_em_lib_deps" ||
  name == "__start_em_embind" || name == "__stop_em_embind" ||
  name == "__rodata_start" || name == "__rodata_end" ||
  name == "__em_lib_deps" ||
  name.startsWith "__em_js__" || name.startsWith "__em_lib_deps" ||
  name == "__asyncify_data" || name == "__asyncify_state" ||
  name == "__indirect_function_table" || name == "memory" ||
  name.startsWith "dynCall_" || name.startsWith "orig$"

/-- Runtime-internal `--export-if-defined` symbols added by `Building.lean` that are NOT user `EMSCRIPTEN_KEEPALIVE`. -/
private def runtimeInternalExports : Array String := #[
  "__wasm_call_ctors", "emscripten_stack_init", "emscripten_stack_get_current",
  "emscripten_stack_get_free", "emscripten_stack_get_base", "emscripten_stack_get_end",
  "_emscripten_stack_restore", "_emscripten_stack_alloc", "stackSave", "stackRestore", "stackAlloc",
  "_emscripten_tempret_set", "_emscripten_tempret_get",
  "main", "__main_argc_argv", "__original_main", "__errno_location", "malloc", "free", "setThrew", "fflush", "__cxa_demangle",
  "_emscripten_thread_init", "_emscripten_thread_exit", "_emscripten_thread_crashed",
  "_emscripten_tls_init", "pthread_self", "__pthread_tsd_run_dtors",
  "_emscripten_check_mailbox", "_emscripten_proxy_main", "emscripten_main_runtime_thread_id",
  "__cpp_exception", "__c_longjmp", "__trap", "__cxa_can_catch", "__cxa_increment_exception_refcount",
  "__cxa_decrement_exception_refcount", "__cxa_is_pointer_type", "__cxa_free_exception", "__get_exception_message",
  "sbrk", "emscripten_get_sbrk_ptr", "__set_stack_limits", "__funcs_on_exit",
  "__stack_pointer", "__heap_base", "__data_end", "__global_base", "__memory_base", "__table_base",
  "__wasm_apply_data_relocs", "__wasm_init_tls", "__tls_size", "__tls_align", "__tls_base",
  "_start", "_initialize", "asyncify_start_unwind", "asyncify_stop_unwind",
  "asyncify_start_rewind", "asyncify_stop_rewind", "asyncify_get_state"
]

/-- Update settings from extracted Wasm metadata (exact port of `tools/emscripten.py:update_settings_glue`). -/
def updateSettingsGlue (s : SettingsManager) (md : Wasm.Metadata)
    (userRequestedExports : Std.HashSet String)
    (jsSymDeps : Std.HashMap String (Array String) := {}) : SettingsManager := Id.run do
  let mut cur := maybeDisableFilesystem s md.imports
  if cur.getBool "SIDE_MODULE" then
    cur := cur.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" (.list #[])
  else
    let exportSet := Std.HashSet.ofList md.allExports.toList
    let mut syms := cur.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" ++ md.imports
    syms := dedupPreserveOrder (syms.filter fun sym => !exportSet.contains sym)
    cur := cur.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" (.list syms)

  -- Calculate `unexpected_exports` (symbols explicitly marked `EMSCRIPTEN_KEEPALIVE` / `llvm.used`)
  -- and append them to `EXPORTED_FUNCTIONS` (exact port of `tools/emscripten.py:651-686`).
  if !cur.getBool "SIDE_MODULE" && cur.getInt "MAIN_MODULE" != 1 then
    let mut expected : Std.HashSet String := Std.HashSet.ofList (cur.getList "EXPORTED_FUNCTIONS").toList
    for r in cur.getList "REQUIRED_EXPORTS" do expected := expected.insert (asmjsMangle r)
    for r in cur.getList "EXPORT_IF_DEFINED" do expected := expected.insert (asmjsMangle r)
    for r in runtimeInternalExports do expected := expected.insert (asmjsMangle r)
    for (_, deps) in jsSymDeps.toList do
      for d in deps do expected := expected.insert (asmjsMangle d)
    let mut keepalives : Array String := #[]
    for e in md.allExports do
      if !isInternalSymbol e then
        let m := asmjsMangle e
        if !expected.contains m then
          keepalives := keepalives.push m
    if !keepalives.isEmpty then
      cur := cur.setRaw "EXPORTED_FUNCTIONS"
        (.list (dedupPreserveOrder (cur.getList "EXPORTED_FUNCTIONS" ++ keepalives)))

  let mut wasmExports := md.allExports
  if md.emptyCtors && !cur.getBool "EVAL_CTORS" then
    if !userRequestedExports.contains ("_" ++ wasmCallCtorsStr) then
      wasmExports := wasmExports.filter (· != wasmCallCtorsStr)
  cur := cur.setRaw "WASM_EXPORTS" (.list wasmExports)
  cur := cur.setRaw "RODATA_START" (.int (Int.ofNat md.rodataStart))
  cur := cur.setRaw "RODATA_END" (.int (Int.ofNat md.rodataEnd))
  cur := cur.setRaw "HAVE_EM_ASM" (.bool (cur.getBool "MAIN_MODULE" || !md.emAsmConsts.isEmpty))

  -- Expand Embind / Emval AOT invoker signatures (exact port of `tools/emscripten.py:109-130`)
  let tf (b : Bool) : String := if b then "t" else "f"
  if !md.embindInvokers.isEmpty then
    let impSet := Std.HashSet.ofList md.imports.toList
    let hasValueTypes := impSet.contains "_embind_register_value_object" || impSet.contains "_embind_register_value_array"
    let hasSmartPtr := impSet.contains "_embind_register_smart_ptr"
    let mut expanded : Std.HashSet String := {}
    for inv in md.embindInvokers do
      let pfx := s!"{tf inv.isMethod}{tf inv.returns}{tf inv.isAsync}"
      expanded := expanded.insert s!"{pfx}n{inv.argCount}"
      if hasValueTypes && inv.argCount > 0 && !inv.isAsync && cur.getInt "ASYNCIFY" != 1 then
        expanded := expanded.insert s!"{pfx}s{inv.argCount}"
      if (hasValueTypes && inv.argCount > 0) || (hasSmartPtr && (inv.argCount > 0 || inv.isMethod)) then
        expanded := expanded.insert s!"{pfx}d{inv.argCount}"
    let sortedInv := expanded.toList.toArray.qsort (· < ·)
    cur := cur.setRaw "EMBIND_INVOKERS" (.list sortedInv)
  if !md.emvalInvokers.isEmpty then
    let mut emvalSet : Std.HashSet String := {}
    for inv in md.emvalInvokers do
      emvalSet := emvalSet.insert s!"{inv.kind}{tf inv.returns}{inv.argCount}"
    let sortedEmval := emvalSet.toList.toArray.qsort (· < ·)
    cur := cur.setRaw "EMVAL_INVOKERS" (.list sortedEmval)

  let hasMain := cur.getBool "MAIN_MODULE" || cur.getBool "PROXY_TO_PTHREAD" || cur.getBool "STANDALONE_WASM" ||
    wasmExports.contains "main" || wasmExports.contains "__main_argc_argv"
  cur := cur.setRaw "HAS_MAIN" (.bool hasMain)

  let mut defInc := cur.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE"
  if hasMain && !cur.getBool "MINIMAL_RUNTIME" then
    defInc := defInc ++ #["$exitJS", "$handleException"]
  let mainReadsParams := md.mainReadsParams || cur.getBool "MAIN_MODULE" || cur.getBool "PROXY_TO_PTHREAD"
  cur := cur.setRaw "MAIN_READS_PARAMS" (.bool mainReadsParams)
  if mainReadsParams && !cur.getBool "STANDALONE_WASM" then
    defInc := defInc.push "$stringToUTF8OnStack"
  if hasMain && mainReadsParams then
    defInc := defInc.push (if cur.getBool "MEMORY64" then "$HEAPU64" else "$HEAPU32")
  -- Match upstream `tools/link.py:add_implicit_heap_deps`: runtime scaffolding files
  -- (`runtime_stack_check.js`, `runtime_common.js`, `memoryprofiler.js`) access heap views directly.
  if cur.getBool "MAIN_MODULE" || cur.getBool "EXPORT_ALL" || cur.getBool "SAFE_HEAP" then
    defInc := defInc ++ #["$getValue", "$setValue", "$HEAP8", "$HEAPU8", "$HEAP16", "$HEAPU16",
      "$HEAP32", "$HEAPU32", "$HEAPF32", "$HEAPF64"]
    if cur.getBool "WASM_BIGINT" || cur.getBool "MEMORY64" then
      defInc := defInc ++ #["$HEAP64", "$HEAPU64"]
  else
    if cur.getInt "STACK_OVERFLOW_CHECK" != 0 then
      defInc := defInc ++ #["$HEAP32", "$HEAPU32"]
    if cur.getBool "MEMORYPROFILER" || cur.getBool "ALLOW_MEMORY_GROWTH" ||
       cur.getBool "RUNTIME_DEBUG" || cur.getInt "ASSERTIONS" != 0 then
      defInc := defInc.push "$HEAP8"
  if !md.invokeFuncs.isEmpty then
    defInc := defInc ++ #["$getWasmTableEntry", "$stackSave", "$stackRestore"]
  for depStr in md.jsDeps do
    for d in depStr.splitOn "," do
      let td := strTrim d
      if !td.isEmpty then defInc := defInc.push td
  cur := cur.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" (.list (dedupPreserveOrder defInc))
  return cur

/-- Generate `wasmImports` object literal (or ESM `export { ... }`) for `create_sending`. -/
def createSending (s : SettingsManager) (md : Wasm.Metadata) (librarySymbols : Array String) : String := Id.run do
  let mut sendMap : Std.HashMap String String := {}
  for inv in md.invokeFuncs do
    sendMap := sendMap.insert inv inv
  for imp in md.imports do
    if md.emJsFuncs.contains imp then
      if !s.getBool "WASM_ESM_INTEGRATION" then
        sendMap := sendMap.insert imp imp
    else
      sendMap := sendMap.insert imp (asmjsMangle imp)
  if s.getBool "SAFE_HEAP" then
    sendMap := sendMap.insert "segfault" "segfault"
    sendMap := sendMap.insert "alignfault" "alignfault"
  if s.getBool "IMPORTED_MEMORY" then
    sendMap := sendMap.insert "memory" "wasmMemory"
  if s.getBool "MAIN_MODULE" then
    for sym in librarySymbols do
      if isCSym sym then
        let dem := demangleCSymbol sym
        if !md.functionExports.contains dem then
          sendMap := sendMap.insert dem sym

  let sorted := sendMap.toList.toArray.qsort fun a b => a.1 < b.1
  if s.getBool "WASM_ESM_INTEGRATION" then
    if sorted.isEmpty then return "// Export JS functions to the wasm module.\n"
    let elems := sorted.map fun (k, v) => s!"  {v} as {k}"
    return "// Export JS functions to the wasm module.\nexport {\n" ++ ",\n".intercalate elems.toList ++ "\n};"
  else
    let elems := sorted.map fun (k, v) =>
      if k == v then s!"  {k}" else s!"  {k}: {v}"
    return "{\n" ++ ",\n".intercalate elems.toList ++ "\n}"

private def installDebugWrapper (s : SettingsManager) (sym : String) : Bool :=
  if s.getBool "MINIMAL_RUNTIME" || !s.getBool "ASSERTIONS" then false
  else if sym.startsWith "__asan_" || sym.startsWith "__lsan_" ||
          sym.startsWith "emscripten_stack_" || sym.startsWith "_emscripten_stack_" ||
          sym.startsWith "asyncify_" then false
  else sym != "__trap" && sym != "emscripten_get_sbrk_ptr" && sym != "pthread_self"

/-- Generate `assignWasmExports(wasmExports)` receiving bindings (`tools/emscripten.py:create_receiving`). -/
def createReceiving (s : SettingsManager) (md : Wasm.Metadata)
    (librarySymbols extraJsExports : Array String)
    (nativeAliases : Std.HashMap String String) : String := Id.run do
  let extraSet := Std.HashSet.ofList extraJsExports.toList
  let exportedFuncsSet := Std.HashSet.ofList (s.getList "EXPORTED_FUNCTIONS").toList
  let exportedRtSet := Std.HashSet.ofList (s.getList "EXPORTED_RUNTIME_METHODS").toList
  let shouldExport (sym : String) : Bool :=
    s.getBool "EXPORT_ALL" || extraSet.contains sym ||
      (s.getBool "EXPORT_KEEPALIVE" && exportedFuncsSet.contains sym)

  let genDynCall := librarySymbols.contains "dynCalls"
  let mut lines : Array String := #["\n// Imports from the Wasm binary."]

  -- Build combined export list (excluding `__wasm_call_ctors` and internal globals)
  let wasmExportsSet := Std.HashSet.ofList (s.getList "WASM_EXPORTS").toList
  let mut funcList : Array (String × Wasm.FuncType) := #[]
  for (nm, ft) in md.functionExports.toList do
    if nm != wasmCallCtorsStr && (wasmExportsSet.isEmpty || wasmExportsSet.contains nm) then
      funcList := funcList.push (nm, ft)
  -- Asyncify pass (phasePostLinkOptimize) adds these 5 ABI exports after Emscript!
  if s.getInt "ASYNCIFY" == 1 then
    let ptrT : Wasm.ValType := if s.getBool "MEMORY64" then .i64 else .i32
    let asyncExports : Array (String × Wasm.FuncType) := #[
      ("asyncify_start_unwind", { params := #[ptrT], results := #[] }),
      ("asyncify_stop_unwind",  { params := #[], results := #[] }),
      ("asyncify_start_rewind", { params := #[ptrT], results := #[] }),
      ("asyncify_stop_rewind",  { params := #[], results := #[] }),
      ("asyncify_get_state",    { params := #[], results := #[.i32] })
    ]
    for (anm, aft) in asyncExports do
      if !funcList.any (fun p => p.1 == anm) then
        funcList := funcList.push (anm, aft)
  funcList := funcList.qsort fun a b => a.1 < b.1

  let mut otherList : Array (Wasm.Export × Option Wasm.GlobalDef) := #[]
  for (ex, gOpt) in md.otherExports do
    if !isInternalGlobal ex.name then
      otherList := otherList.push (ex, gOpt)

  let allExportNames : Array String :=
    (funcList.map (·.1)) ++ (otherList.map fun p => p.1.name)

  if s.getBool "WASM_ESM_INTEGRATION" then
    let mut esmImps : Array String := #[]
    for sym in allExportNames do
      let mangled := asmjsMangle sym
      esmImps := esmImps.push (if mangled != sym then s!"  {sym} as {mangled}" else s!"  {sym}")
    for (al, tgt) in nativeAliases.toList do
      esmImps := esmImps.push s!"  {tgt} as {al}"
    lines := lines.push "import {"
    lines := lines.push (",\n".intercalate esmImps.toList)
    lines := lines.push s!"} from './{s.getStr "WASM_BINARY_FILE"}';"
    return "\n".intercalate lines.toList

  if !s.getBool "DECLARE_ASM_MODULE_EXPORTS" then return ""

  let aliasNames := nativeAliases.toList.toArray.map (·.1)
  let mangledAll := dedupPreserveOrder ((allExportNames.map asmjsMangle) ++ aliasNames)
  let decls := mangledAll.filter Js.isJsIdentifier
  let doModExports := (s.getBool "MODULARIZE" || !s.getBool "MINIMAL_RUNTIME") && s.getStr "MODULARIZE" != "instance"

  if s.getBool "ASSERTIONS" then
    for sym in mangledAll do
      let isId := Js.isJsIdentifier sym
      let modExp := doModExports && shouldExport sym
      if !isId && !modExp then continue
      let lhs :=
        if isId && modExp then s!"var {sym} = Module['{sym}']"
        else if isId then s!"var {sym}"
        else s!"Module['{sym}']"
      lines := lines.push s!"{lhs} = makeInvalidEarlyAccess('{sym}');"
  else if !decls.isEmpty then
    lines := lines.push ("var " ++ ",\n  ".intercalate decls.toList ++ ";\n")

  if s.getStr "MODULARIZE" == "instance" then
    let esmExps := mangledAll.filter shouldExport
    if !esmExps.isEmpty then
      lines := lines.push ("export { " ++ ", ".intercalate esmExps.toList ++ " };")

  let mut aliasInverse : Std.HashMap String (Array String) := {}
  for (al, tgt) in nativeAliases.toList do
    let cur := aliasInverse.getD tgt #[]
    aliasInverse := aliasInverse.insert tgt (cur.push al)

  lines := lines.push "\nfunction assignWasmExports(wasmExports) {"
  if s.getBool "ASSERTIONS" then
    for sym in allExportNames do
      lines := lines.push s!"  assert(typeof wasmExports['{sym}'] !== 'undefined', 'missing Wasm export: {sym}');"

  for (sym, ft) in funcList do
    let mangled := asmjsMangle sym
    let isId := Js.isJsIdentifier mangled
    let mut lhs := if isId then mangled else s!"Module['{mangled}']"
    if genDynCall && sym.startsWith "dynCall_" then
      lhs := lhs ++ s!" = dynCalls['{strDrop sym 8}']"
    if doModExports && shouldExport mangled && isId then
      lhs := lhs ++ s!" = Module['{mangled}']"
    else if !isId && !(doModExports && shouldExport mangled) then
      continue
    if let some aliases := aliasInverse.get? sym then
      for al in aliases do
        lhs := lhs ++ s!" = {al}"
        if doModExports && exportedRtSet.contains al then
          lhs := lhs ++ s!" = Module['{al}']"
    if installDebugWrapper s sym then
      lines := lines.push s!"  {lhs} = createExportWrapper('{sym}', wasmExports['{sym}'], {ft.params.size});"
    else
      lines := lines.push s!"  {lhs} = wasmExports['{sym}'];"

  for (ex, gOpt) in otherList do
    let sym := ex.name
    let mangled := asmjsMangle sym
    let isId := Js.isJsIdentifier mangled
    let mut lhs := if isId then mangled else s!"Module['{mangled}']"
    if doModExports && shouldExport mangled && isId then
      lhs := lhs ++ s!" = Module['{mangled}']"
    else if !isId && !(doModExports && shouldExport mangled) then
      continue
    if let some aliases := aliasInverse.get? sym then
      for al in aliases do
        lhs := lhs ++ s!" = {al}"
        if doModExports && exportedRtSet.contains al then
          lhs := lhs ++ s!" = Module['{al}']"
    let rhs :=
      match ex.kind, gOpt with
      | .global, some gd =>
        if !gd.mutable then
          let base := s!"wasmExports['{sym}'].value"
          if s.getBool "MEMORY64" then s!"Number({base})"
          else if s.getBool "CAN_ADDRESS_2GB" then s!"({base}) >>> 0"
          else base
        else s!"wasmExports['{sym}']"
      | _, _ => s!"wasmExports['{sym}']"
    lines := lines.push s!"  {lhs} = {rhs};"

  lines := lines.push "}"
  return "\n".intercalate lines.toList

/-- Apply all 7 static code hooks (`ATMODULES`, `ATPRERUNS`, `ATINITS`, `ATPOSTCTORS`, `ATMAINS`, `ATPOSTRUNS`, `ATEXITS`). -/
def applyStaticCodeHooks (fwd : Js.ForwardedData) (code : String) : String := Id.run do
  let hooks : Array (String × String) := #[
    ("ATMODULES", fwd.atModules),
    ("ATPRERUNS", fwd.atPreRuns),
    ("ATINITS", fwd.atInits),
    ("ATPOSTCTORS", fwd.atPostCtors),
    ("ATMAINS", fwd.atMains),
    ("ATPOSTRUNS", fwd.atPostRuns),
    ("ATEXITS", fwd.atExits)
  ]
  let mut out := code
  for (name, body) in hooks do
    let repl :=
      if body.isEmpty then s!"// No {name} hooks"
      else s!"// Begin {name} hooks\n  {body}\n  // End {name} hooks"
    out := out.replace s!"<<< {name} >>>" repl
  return out

/-- Generate TypeScript `.d.ts` declarations (`--emit-tsd` / `--embind-emit-tsd`) in 100% Pure Lean. -/
def createTsd (s : SettingsManager) (md : Wasm.Metadata)
    (wasmMod : Option Wasm.WasmModule := none) : String := Id.run do
  let embind : Wasm.EmbindTsdInfo := match wasmMod with
    | some m => Wasm.extractEmbindBindings m
    | none => {}
  let resolveTsType (tid : Nat) : String :=
    match embind.typeNames.get? tid with
    | some nm => nm
    | none => "any"
  let formatParams (argTids : Array Nat) : String :=
    let ps := (List.range argTids.size).map fun i => s!"_a{i}: {resolveTsType argTids[i]!}"
    ", ".intercalate ps

  let mut lines : Array String := #[
    "// TypeScript bindings for emscripten-generated code (emitted by lean-emscripten)."
  ]

  -- Emit ClassHandle base interface if Embind classes are present
  if !embind.classes.isEmpty then
    lines := lines ++ #[
      "export interface ClassHandle {",
      "  isAliasOf(other: ClassHandle): boolean;",
      "  delete(): void;",
      "  deleteLater(): this;",
      "  isDeleted(): boolean;",
      "  clone(): this;",
      "}"
    ]

  -- Emit Embind enums
  for en in embind.enums do
    lines := lines.push s!"export interface {en.name}Value<T extends number> \{"
    lines := lines.push "  value: T;"
    lines := lines.push "}"
    lines := lines.push (s!"export type {en.name} = " ++
      (if en.values.isEmpty then "number;"
       else " | ".intercalate (en.values.toList.map fun (_, v) => s!"{en.name}Value<{v}>") ++ ";"))
    lines := lines.push s!"export interface {en.name}Enum \{"
    for (vName, vVal) in en.values do
      lines := lines.push s!"  {vName}: {en.name}Value<{vVal}>;"
    lines := lines.push "}"

  -- Emit Embind value_objects
  for vo in embind.valueObjects do
    lines := lines.push s!"export interface {vo.name} \{"
    for (fName, fTid) in vo.fields do
      lines := lines.push s!"  {fName}: {resolveTsType fTid};"
    lines := lines.push "}"

  -- Emit Embind value_arrays
  for va in embind.valueArrays do
    let elems := va.elemTypes.toList.map resolveTsType
    lines := lines.push s!"export type {va.name} = [{", ".intercalate elems}];"

  -- Emit Embind classes (instance interface + constructor/static interface)
  for cls in embind.classes do
    let baseClause :=
      if cls.baseTypeId != 0 then
        match embind.typeNames.get? cls.baseTypeId with
        | some bnm => s!"extends {bnm}"
        | none => "extends ClassHandle"
      else "extends ClassHandle"
    lines := lines.push s!"export interface {cls.name} {baseClause} \{"
    for prop in cls.properties do
      let ro := if prop.isReadOnly then "readonly " else ""
      lines := lines.push s!"  {ro}{prop.name}: {resolveTsType prop.typeId};"
    for m in cls.methods do
      let ret := resolveTsType m.retTypeId
      let retTs := if m.isAsync then s!"Promise<{ret}>" else ret
      lines := lines.push s!"  {m.name}({formatParams m.argTypeIds}): {retTs};"
    lines := lines.push "}"
    lines := lines.push s!"export interface {cls.name}Constructor \{"
    for ctorArgs in cls.constructors do
      lines := lines.push s!"  new({formatParams ctorArgs}): {cls.name};"
    for sm in cls.classMethods do
      let ret := resolveTsType sm.retTypeId
      let retTs := if sm.isAsync then s!"Promise<{ret}>" else ret
      lines := lines.push s!"  {sm.name}({formatParams sm.argTypeIds}): {retTs};"
    lines := lines.push "}"

  -- Emit MainModule interface combining Embind bindings + Wasm exports + runtime methods
  lines := lines.push "export interface MainModule {"
  for fn in embind.functions do
    let ret := resolveTsType fn.retTypeId
    let retTs := if fn.isAsync then s!"Promise<{ret}>" else ret
    lines := lines.push s!"  {fn.name}({formatParams fn.argTypeIds}): {retTs};"
  for cls in embind.classes do
    lines := lines.push s!"  {cls.name}: {cls.name}Constructor;"
  for en in embind.enums do
    lines := lines.push s!"  {en.name}: {en.name}Enum;"
  for (cName, cTid) in embind.constants do
    lines := lines.push s!"  readonly {cName}: {resolveTsType cTid};"
  for (nm, ft) in md.functionExports.toList do
    let mangled := asmjsMangle nm
    if Js.isJsIdentifier mangled then
      let params := (List.range ft.params.size).map fun i =>
        s!"_a{i}: {wasmValTypeToTs ft.params[i]!}"
      let ret := match ft.results[0]? with | some t => wasmValTypeToTs t | none => "void"
      lines := lines.push s!"  {mangled}({", ".intercalate params}): {ret};"
  for rt in s.getList "EXPORTED_RUNTIME_METHODS" do
    let nm := if rt.startsWith "$" then strDrop rt 1 else rt
    lines := lines.push s!"  {nm}: any;"
  lines := lines.push "}"
  let modName := s.getStr "EXPORT_NAME"
  if s.getBool "MODULARIZE" then
    lines := lines.push s!"export default function {modName}(moduleArg?: Partial<MainModule>): Promise<MainModule>;"
  else
    lines := lines.push s!"declare const {modName}: MainModule;"
  return "\n".intercalate lines.toList ++ "\n"

/-- Opt-in escape hatch (`--js-eval=node`): run upstream Emscripten `src/compiler.mjs` via Node.js.
    Default `--js-eval=lean` never invokes Node.js and uses 100% Pure Lean `Js.runJsify`. -/
private def runJsifyNode (cfg : Config) (s : SettingsManager) (_srcDir : System.FilePath) : IO (String × Js.ForwardedData) := do
  let c1 := cfg.pathFromRoot "tools/compiler.mjs"
  let c2 := cfg.pathFromRoot "dist/compiler.mjs"
  let compilerMjs ←
    if ← isRegularFile c1 then pure c1
    else if ← isRegularFile c2 then pure c2
    else throw (IO.userError s!"--js-eval=node requires Emscripten '{c1}' or '{c2}' (not found)")
  let nodeBin := cfg.nodeJs[0]?.getD "node"
  let nodeArgs := cfg.nodeJs.extract 1 cfg.nodeJs.size
  let defInc := dedupPreserveOrder ((s.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE") ++ #["$wasmMemory", "$wasmTable"])
  let mut sForNode := s.setRaw "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" (.list defInc)
  let sysLibDir := cfg.pathFromRoot "src/lib"
  let mut extraSysLibs : Array String := #[]
  if sForNode.getBool "PTHREADS" then extraSysLibs := extraSysLibs.push "libpthread.js"
  else extraSysLibs := extraSysLibs.push "libpthread_stub.js"
  if sForNode.getBool "WASM_WORKERS" || (sForNode.getBool "SHARED_MEMORY" && !sForNode.getBool "PTHREADS") then
    extraSysLibs := extraSysLibs.push "libwasm_worker.js"
  if sForNode.getBool "AUDIO_WORKLET" then extraSysLibs := extraSysLibs.push "libwebaudio.js"
  if sForNode.getBool "FETCH" then extraSysLibs := extraSysLibs.push "libfetch.js"
  if sForNode.getBool "EMBIND" then
    extraSysLibs := extraSysLibs ++ #["libembind_shared.js", "libemval.js", "libembind.js"]
  let userJsLibs := (sForNode.getList "JS_LIBRARIES").map fun p => (Js.resolveUserJsLibrary sysLibDir p).toString
  let jsLibs := dedupPreserveOrder ((extraSysLibs.map fun (f : String) => (sysLibDir / f).toString) ++ userJsLibs)
  sForNode := sForNode.setRaw "JS_LIBRARIES" (.list jsLibs)
  let tmpMgr ← TempFiles.create
  let res ←
    try
      let settingsFile ← tmpMgr.get ".json" "lean_emcc_settings_"
      let settingsJson := (sForNode.externalDict).compress
      IO.FS.writeFile settingsFile settingsJson
      IO.Process.output {
        cmd := nodeBin
        args := nodeArgs ++ #[compilerMjs.toString, settingsFile.toString]
      }
    finally
      tmpMgr.clean
  if res.exitCode != 0 then
    throw (IO.userError s!"--js-eval=node compiler.mjs failed (exit {res.exitCode}):\n{res.stderr}")
  let out := res.stdout
  match out.splitOn "//FORWARDED_DATA:" with
  | glue :: rest :: _ =>
    let mut fwd : Js.ForwardedData := {}
    let jsonLine := (rest.splitOn "\n").headD ""
    match Lean.Json.parse (strTrim jsonLine) with
    | .ok j =>
      let getStrArr (k : String) : Array String :=
        match j.getObjVal? k with
        | .ok (.arr xs) => xs.filterMap fun x => match x with | .str sv => some sv | _ => none
        | _ => #[]
      let getStrField (k : String) : String :=
        match j.getObjVal? k with | .ok (.str sv) => sv | _ => ""
      let nativeAliases : Std.HashMap String String :=
        match j.getObjVal? "nativeAliases" with
        | .ok (.obj kvs) => Id.run do
          let mut m : Std.HashMap String String := {}
          for (ak, av) in kvs.toList do
            if let .str sv := av then m := m.insert ak sv
          return m
        | _ => {}
      fwd := {
        librarySymbols := getStrArr "librarySymbols"
        extraExports := getStrArr "extraExports"
        nativeAliases := nativeAliases
        asyncFuncs := getStrArr "asyncFuncs"
        atModules := getStrField "ATMODULES"
        atPreRuns := getStrField "ATPRERUNS"
        atInits := getStrField "ATINITS"
        atPostCtors := getStrField "ATPOSTCTORS"
        atMains := getStrField "ATMAINS"
        atPostRuns := getStrField "ATPOSTRUNS"
        atExits := getStrField "ATEXITS"
      }
    | .error _ => pure ()
    return (glue, fwd)
  | _ => return (out, {})

/--
Run the full Pure Lean Emscript stage (100% replaces `tools/emscripten.py:emscript` —
ZERO Python, ZERO Binaryen binaries, ZERO Node.js compiler scripts in default `--js-eval=lean` mode!).
-/
def runEmscript (cfg : Config) (cache : Cache) (s : SettingsManager)
    (inWasm outWasm : System.FilePath) (outfileJs : Option System.FilePath)
    (userRequestedExports : Std.HashSet String)
    (finalize : Bool := true) (sourceMapUrl : Option String := none)
    (jsSymDeps : Std.HashMap String (Array String) := {})
    (jsEvalMode : String := "lean")
    : IO (SettingsManager × Wasm.Metadata × Js.ForwardedData) := do
  let mut cur := s.setRaw "WASM_BINARY_FILE" (.str (Js.escapeForJsString (pathBasename outWasm.toString)))
  let md ←
    if finalize then
      finalizeWasmPure cur inWasm outWasm sourceMapUrl
    else do
      if inWasm != outWasm then copyFile inWasm outWasm
      let raw ← IO.FS.readBinFile outWasm
      match Wasm.parseModule raw with
      | .ok m =>
        checkSignatureMismatchStubs cur m
        pure (Wasm.extractMetadata m (cur.getBool "STANDALONE_WASM"))
      | .error e => throw (IO.userError s!"failed to parse Wasm '{outWasm}': {e}")

  if finalize then
    cur := updateSettingsGlue cur md userRequestedExports jsSymDeps

  let asmConsts := createAsmConsts md
  let emJsFuncs := createEmJs cur md
  cur := cur.setRaw "EM_JS_SNIPPETS" (.list (emJsFuncs ++ asmConsts.map (·.2)))

  let some jsPath := outfileJs | return (cur, md, {})
  cur := cur.setRaw "TARGET_JS_NAME" (.str (Js.escapeForJsString (pathBasename jsPath.toString)))

  -- Run our 100% Pure Lean JS compiler (`Js.runJsify`) by default, or opt-in `--js-eval=node`!
  let srcDir := cfg.pathFromRoot "src"
  let _ := cache
  let (glue, fwd) ←
    if jsEvalMode == "node" then
      runJsifyNode cfg cur srcDir
    else
      Js.runJsify cur srcDir

  let (pre0, post) :=
    match glue.splitOn "// EMSCRIPTEN_END_FUNCS" with
    | p :: rest => (p, "// EMSCRIPTEN_END_FUNCS".intercalate rest)
    | [] => (glue, "")

  let mut pre := pre0
  if cur.getBool "ASSERTIONS" then
    let allIn := dedupPreserveOrder (cur.getList "INCOMING_MODULE_JS_API" ++ cur.getList "EXTRA_INCOMING_JS_API")
    let inSet := Std.HashSet.ofList (cur.getList "INCOMING_MODULE_JS_API").toList
    pre := pre ++ "\nfunction checkIncomingModuleAPI() {\n"
    for sym in allIn do
      if !inSet.contains sym then
        pre := pre ++ s!"  ignoredModuleProp('{sym}');\n"
    pre := pre ++ "}\n"

  if !asmConsts.isEmpty || cur.getBool "MAIN_MODULE" then
    let pairs := asmConsts.map fun (k, v) => s!"  {k}: {v}"
    pre := pre ++ "var ASM_CONSTS = {\n" ++ ",\n".intercalate pairs.toList ++ "\n};\n"
  if !emJsFuncs.isEmpty then
    pre := pre ++ "\n".intercalate emJsFuncs.toList ++ "\n"

  -- Emit upstream-format warnings + abort stubs for unresolved Wasm imports (e.g. under `-sERROR_ON_UNDEFINED_SYMBOLS=0`)
  let libSymSet := Std.HashSet.ofList fwd.librarySymbols.toList
  let builtinSpecials : Std.HashSet String := Std.HashSet.ofList [
    "__cpp_exception", "__c_longjmp", "__memory_base", "__table_base",
    "__stack_pointer", "__indirect_function_table", "memory"
  ]
  let mut undefStubs : Array String := #[]
  let mut seenUndef : Std.HashSet String := {}
  for imp in md.imports do
    if seenUndef.contains imp || md.emJsFuncs.contains imp || imp.startsWith "invoke_" || builtinSpecials.contains imp then
      continue
    let mangled := asmjsMangle imp
    let isDefined :=
      libSymSet.contains mangled || libSymSet.contains imp ||
      fwd.nativeAliases.contains mangled ||
      strContainsSubstr pre s!"function {mangled}(" || strContainsSubstr pre s!"var {mangled} " ||
      strContainsSubstr pre s!"var {mangled}=" || strContainsSubstr pre s!"var {mangled};" ||
      strContainsSubstr post s!"function {mangled}(" || strContainsSubstr post s!"var {mangled} " ||
      strContainsSubstr post s!"var {mangled}="
    if !isDefined then
      seenUndef := seenUndef.insert imp
      if cur.getBool "ERROR_ON_UNDEFINED_SYMBOLS" && !cur.getBool "MAIN_MODULE" && !cur.getBool "SIDE_MODULE" then
        throw (IO.userError s!"undefined symbol: {imp} (referenced by root reference (e.g. compiled C/C++ code))")
      if cur.getBool "WARN_ON_UNDEFINED_SYMBOLS" then
        IO.eprintln s!"warning: undefined symbol: {imp} (referenced by root reference (e.g. compiled C/C++ code))"
      undefStubs := undefStubs.push s!"var {mangled} = () => \{ abort(\"missing function: {imp}\"); };"
  if !undefStubs.isEmpty then
    pre := pre ++ "\n".intercalate undefStubs.toList ++ "\n"

  -- Assemble create_module (receiving + sending + invoke wrappers)
  let mut modParts : Array String := #[]
  let receiving := createReceiving cur md fwd.librarySymbols fwd.extraExports fwd.nativeAliases
  if !receiving.isEmpty then modParts := modParts.push receiving

  let sending := createSending cur md fwd.librarySymbols
  if cur.getBool "WASM_ESM_INTEGRATION" then
    modParts := modParts.push sending
  else if cur.getBool "PTHREADS" || cur.getBool "WASM_WORKERS" ||
          (cur.getBool "IMPORTED_MEMORY" && cur.getStr "MODULARIZE" == "instance") then
    modParts := modParts.push s!"var wasmImports;\nfunction assignWasmImports() \{\n  wasmImports = {sending};\n}"
  else
    modParts := modParts.push s!"var wasmImports = {sending};"

  if cur.getStr "SUPPORT_LONGJMP" == "emscripten" || cur.getInt "DISABLE_EXCEPTION_CATCHING" != 1 then
    for inv in md.invokeFuncs do
      let sig := if inv.startsWith "invoke_" then strDrop inv 7 else inv
      modParts := modParts.push (makeInvokeWrapper sig)

  -- Emit `applySignatureConversions(wasmExports)` when MEMORY64 or CAN_ADDRESS_2GB is enabled!
  if cur.getBool "MEMORY64" || cur.getBool "CAN_ADDRESS_2GB" then
    let mem64 := cur.getBool "MEMORY64"
    let mut nativeSigs : Std.HashMap String String := Std.HashMap.ofList [
      ("malloc", "pp"), ("calloc", "ppp"), ("realloc", "ppp"), ("free", "_p"),
      ("memalign", "ppp"), ("aligned_alloc", "ppp"), ("sbrk", "pp"),
      ("emscripten_stack_get_current", "p"), ("emscripten_stack_restore", "_p"),
      ("emscripten_stack_alloc", "pp"), ("emscripten_stack_get_base", "p"),
      ("emscripten_stack_get_end", "p"), ("emscripten_stack_get_free", "p"),
      ("stackSave", "p"), ("stackRestore", "_p"), ("stackAlloc", "pp"),
      ("__main_argc_argv", "__p"), ("main", "__p"), ("_emscripten_proxy_main", "__p"),
      ("_emscripten_stack_restore", "_p"), ("_emscripten_stack_alloc", "pp"),
      ("asyncify_start_unwind", "_p"), ("asyncify_start_rewind", "_p"),
      ("__set_stack_limits", "_pp"), ("__asan_loadN", "_pp"), ("__asan_storeN", "_pp")
    ]
    -- Parse all 1,700+ upstream `native_sigs` directly from `tools/native_sigs.py` in Pure Lean (zero Python!)
    let nativeSigsPath := cfg.pathFromRoot "tools/native_sigs.py"
    if ← isRegularFile nativeSigsPath then
      let txt ← IO.FS.readFile nativeSigsPath
      for rawLine in txt.splitOn "\n" do
        let line := strTrim rawLine
        if line.startsWith "'" then
          match line.splitOn "'" with
          | _ :: sym :: sep :: sig :: _ =>
            if strTrim sep == ":" then
              nativeSigs := nativeSigs.insert sym sig
          | _ => pure ()
    for sc in cur.getList "SIGNATURE_CONVERSIONS" do
      match sc.splitOn ":" with
      | [sym, sig] => nativeSigs := nativeSigs.insert sym sig
      | _ => pure ()
    let mut seenSigs : Std.HashSet String := {}
    let mut wrapLines : Array String := #["function applySignatureConversions(wasmExports) {"]
    let mut wrappedFns : Array (String × String) := #[]
    for (sym, ft) in md.functionExports.toList do
      let sigOpt :=
        match nativeSigs.get? sym with
        | some s => some s
        | none =>
          if sym.startsWith "dynCall_" && ft.params[0]? == some Wasm.ValType.i64 then
            let raw := (sym.splitOn "_").getLastD ""
            let chars := raw.toList.map fun c => if c == 'p' then 'p' else '_'
            some (String.ofList (match chars with | r :: ps => r :: 'p' :: ps | [] => ['_', 'p']))
          else none
      if let some sig := sigOpt then
        let chars := sig.toList
        let retCh := chars.headD '_'
        let paramChs := chars.tailD []
        if mem64 || retCh == 'p' then
          if !seenSigs.contains sig then
            seenSigs := seenSigs.insert sig
            let pNames := (List.range paramChs.length).map fun i => s!"a{i}"
            let callArgs := (List.range paramChs.length).map fun i =>
              let p := s!"a{i}"
              let ch := paramChs[i]!
              if mem64 && ch == 'p' then s!"BigInt({p})"
              else if mem64 && ch == 'P' then s!"BigInt({p} ? {p} : 0)"
              else p
            let callExpr := s!"f({", ".intercalate callArgs})"
            let retExpr :=
              if mem64 && retCh == 'p' then s!"Number({callExpr})"
              else if !mem64 && retCh == 'p' then s!"({callExpr}) >>> 0"
              else callExpr
            wrapLines := wrapLines.push s!"  function makeWrapper_{sig}(f) \{ return ({", ".intercalate pNames}) => {retExpr}; }"
          wrappedFns := wrappedFns.push (sym, sig)
    if !wrappedFns.isEmpty then
      wrapLines := wrapLines.push "  var origExports = wasmExports;"
      wrapLines := wrapLines.push "  wasmExports = {};"
      for (sym, sig) in wrappedFns do
        wrapLines := wrapLines.push s!"  wasmExports['{sym}'] = makeWrapper_{sig}(origExports['{sym}']);"
      wrapLines := wrapLines.push "  Object.setPrototypeOf(wasmExports, origExports);"
    wrapLines := wrapLines.push "  return wasmExports;"
    wrapLines := wrapLines.push "}"
    modParts := modParts.push ("\n".intercalate wrapLines.toList)

  let moduleSection := "\n\n".intercalate modParts.toList ++ "\n"
  let fullJs := applyStaticCodeHooks fwd (pre ++ moduleSection ++ post)
  IO.FS.writeFile jsPath fullJs
  return (cur, md, fwd)

end LeanEmscripten
