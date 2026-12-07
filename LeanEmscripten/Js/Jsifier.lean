import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Settings
import LeanEmscripten.Js.Ast
import LeanEmscripten.Js.Lexer
import LeanEmscripten.Js.Eval
import LeanEmscripten.Js.Preprocessor
import LeanEmscripten.Js.ParseTools
import LeanEmscripten.Js.Manipulation

namespace LeanEmscripten.Js

/-- Result of `--symbols-only` JS library analysis (replaces `node dist/compiler.mjs --symbols-only`). -/
structure JsSymInfo where
  deps              : Std.HashMap String (Array String) := {}
  asyncFuncs        : Array String := #[]
  extraLibraryFuncs : Array String := #[]
  deriving Inhabited

/-- Metadata forwarded from JS compilation back to `emscripten.py` (`//FORWARDED_DATA:`). -/
structure ForwardedData where
  librarySymbols     : Array String := #[]
  extraExports       : Array String := #[]
  nativeAliases      : Std.HashMap String String := {}
  warnings           : Bool := false
  asyncFuncs         : Array String := #[]
  libraryDefinitions : Std.HashMap String (Option String × Option String) := {} -- (docs, snippet)
  atModules          : String := ""
  atPreRuns          : String := ""
  atInits            : String := ""
  atPostCtors        : String := ""
  atMains            : String := ""
  atPostRuns         : String := ""
  atExits            : String := ""
  deriving Inhabited

/-- Entry in the JS `LibraryManager` table for a single library symbol. -/
private structure LibSymbol where
  val        : JsVal := .undef
  deps       : Array String := #[]
  dynDeps    : Array JsVal := #[]
  sig        : Option String := none
  postset    : Option JsVal := none
  proxy      : Option String := none
  isAsync    : Bool := false
  isInternal : Bool := false
  isExport   : Bool := false
  isConst    : Bool := false
  isForce    : Bool := false
  isI53Abi   : Bool := false
  docs       : Option String := none

private def isJsOnlySymbol (sym : String) : Bool :=
  sym.startsWith "$"

private def mangleCSymbolName (f : String) : String :=
  let base := if f == "__main_argc_argv" then "main" else f
  if base.startsWith "$" then strDrop base 1 else "_" ++ base

/-- Compute exact ordered list of JS library files to load (port of `src/modules.mjs:calculateLibraries`). -/
def calculateLibraries (s : SettingsManager) (srcDir : System.FilePath) : Array System.FilePath := Id.run do
  let sysLibDir := srcDir / "lib"
  let mut libs : Array String := #[]

  if s.getBool "BOOTSTRAPPING_STRUCT_INFO" then
    libs := #["libbootstrap.js", "libstrings.js", "libint53.js"]
  else
    libs := #[
      "libint53.js", "libcore.js", "libsigs.js", "libccall.js",
      "libaddfunction.js", "libgetvalue.js", "libmath.js", "libpath.js",
      "libstrings.js", "libhtml5.js", "libstack_trace.js", "libwasi.js",
      "libeventloop.js", "libpromise.js", "libsyscall_shared.js"
    ]
    if s.getBool "LINK_AS_CXX" then
      if s.getBool "DISABLE_EXCEPTION_THROWING" && !s.getBool "WASM_EXCEPTIONS" then
        libs := libs.push "libexceptions_stub.js"
      else
        libs := libs.push "libexceptions.js"
    if !s.getBool "WASM_EXCEPTIONS" then
      libs := libs.push "libunwind.js"
    if !s.getBool "MINIMAL_RUNTIME" then
      libs := libs.push "libbrowser.js" |>.push "libwget.js"
    if !s.getBool "STANDALONE_WASM" then
      libs := libs.push "libtime.js"
    if s.getBool "SUPPORT_BASE64_EMBEDDING" || s.getBool "ENVIRONMENT_MAY_BE_SHELL" then
      libs := libs.push "libbase64.js"
    if s.getBool "AUTODEBUG" then
      libs := libs.push "libautodebug.js"
    if !s.getBool "WASMFS" then
      libs := libs.push "libsyscall.js"
    if s.getBool "MAIN_MODULE" then
      libs := libs.push "libdylink.js"
    if s.getBool "FILESYSTEM" then
      libs := libs.push "libfs_shared.js"
      if s.getBool "WASMFS" then
        libs := libs ++ #[
          "libwasmfs.js", "libwasmfs_js_file.js", "libwasmfs_jsimpl.js",
          "libwasmfs_fetch.js", "libwasmfs_node.js", "libwasmfs_opfs.js"
        ]
      else
        libs := libs ++ #["libfs.js", "libmemfs.js", "libtty.js", "libpipefs.js", "libsockfs.js", "libepoll.js"]
        if s.getBool "NODERAWSOCKETS" then libs := libs.push "libsockfs_node.js"
        if s.getBool "NODERAWFS" then
          libs := libs ++ #["libnodefs.js", "libnoderawfs.js", "libnodepath.js"]
    if s.getBool "AUTO_JS_LIBRARIES" then
      libs := libs ++ #[
        "libwebgl.js", "libhtml5_webgl.js", "libopenal.js", "libglut.js",
        "libxlib.js", "libegl.js", "libuuid.js", "libglew.js",
        "libidbstore.js", "libasync.js"
      ]
      if s.getInt "USE_SDL" != 2 then libs := libs.push "libsdl.js"
    else
      if s.getBool "ASYNCIFY" then libs := libs.push "libasync.js"
      if s.getInt "USE_SDL" == 1 then libs := libs.push "libsdl.js"
      if s.getInt "USE_SDL" == 2 then libs := libs ++ #["libegl.js", "libwebgl.js", "libhtml5_webgl.js"]
    if s.getBool "USE_GLFW" then libs := libs.push "libglfw.js"
    if s.getBool "LZ4" then libs := libs.push "liblz4.js"
    if s.getBool "SHARED_MEMORY" then libs := libs.push "libatomic.js"
    if s.getInt "MAX_WEBGL_VERSION" >= 2 then
      libs := libs.push "libwebgl.js" |>.push "libwebgl2.js"
    if s.getBool "GL_EXPLICIT_UNIFORM_LOCATION" || s.getBool "GL_EXPLICIT_UNIFORM_BINDING" then
      libs := libs.push "libc_preprocessor.js"
    if s.getBool "LEGACY_GL_EMULATION" then libs := libs.push "libglemu.js"
    if !s.getBool "STRICT" then libs := libs.push "liblegacy.js"
    if s.getBool "SUPPORT_BIG_ENDIAN" then libs := libs.push "liblittle_endian_heap.js"
    if s.getBool "PTHREADS" then libs := libs.push "libpthread.js"
    if s.getBool "WASM_WORKERS" then libs := libs.push "libwasm_worker.js"
    if s.getBool "EMBIND" then libs := libs ++ #["libembind_shared.js", "libemval.js", "libembind.js"]

  let mut resolved : Array System.FilePath := libs.map fun (f : String) => sysLibDir / f
  -- Append user/extra JS_LIBRARIES
  for userLib in s.getList "JS_LIBRARIES" do
    let fp := System.FilePath.mk userLib
    let full := if fp.isAbsolute then fp else
      if userLib.startsWith "lib" && !userLib.contains '/' then sysLibDir / userLib
      else fp
    resolved := resolved.push full
  return dedupPreserveOrder resolved

/-- Split a JS library property key like `foo__deps` into `("foo", some "deps")`. -/
private def splitDecorator (key : String) : String × Option String :=
  let decorators := #["deps", "sig", "postset", "proxy", "async", "internal", "export", "const", "force", "docs", "i53abi", "nothrow"]
  match decorators.find? (fun d => key.endsWith ("__" ++ d)) with
  | some d => (strDropEnd key (d.length + 2), some d)
  | none => (key, none)

/-- Extract implicit JS library symbol dependencies by scanning identifier tokens in snippet `code`
(matching `src/jsifier.mjs:273-315`). -/
private def calcImplicitDeps (code : String) (libMap : Std.HashMap String LibSymbol)
    (selfName : String) : Array String := Id.run do
  let toks := lexJs code
  let mut deps : Std.HashSet String := {}
  let mut typeofSyms : Std.HashSet String := {}
  for i in [:toks.size] do
    let tk := toks[i]!
    match tk.kind with
    | .ident nm =>
      let prevKind := if i > 0 then some toks[i - 1]!.kind else none
      let nextKind := if i + 1 < toks.size then some toks[i + 1]!.kind else none
      -- Ignore property accesses (`obj.foo`, `obj?.foo`)
      if prevKind == some (.punct ".") || prevKind == some (.punct "?.") then continue
      -- Ignore function/class declaration own names (`function foo`, `class Foo`)
      if prevKind == some (.kw "function") || prevKind == some (.kw "class") then continue
      -- Ignore object literal property keys (`{ foo: ... }`, `, foo: ...`)
      if nextKind == some (.punct ":") && (prevKind == some (.punct "{") || prevKind == some (.punct ",")) then continue
      -- Ignore `typeof foo` existence checks
      if prevKind == some (.kw "typeof") then
        if nextKind != some (.punct ".") then typeofSyms := typeofSyms.insert nm
        continue
      if typeofSyms.contains nm then continue
      if nm != selfName && nm != mangleCSymbolName selfName && nm != "noExitRuntime" then
        if libMap.contains ("$" ++ nm) then
          deps := deps.insert ("$" ++ nm)
        else if nm.startsWith "_" && libMap.contains (strDrop nm 1) then
          deps := deps.insert (strDrop nm 1)
    | _ => pure ()
  return deps.toList.toArray

/-- Load all JS library files into `libMap` using our Pure Lean `Js.Eval` engine. -/
private def loadAllLibraries (env : JsScope) (cts : CompileTimeState)
    (libFiles : Array System.FilePath) : IO (Std.HashMap String LibSymbol) := do
  let libRef ← IO.mkRef ({} : Std.HashMap String LibSymbol)
  let libObj ← env.mkObj #[]

  let mergeObjIntoLib (sc : JsScope) (objVal : JsVal) : IO Unit := do
    match objVal with
    | .obj oid =>
      let pairs ← sc.getObjPairs oid
      for (k, v) in pairs do
        sc.objSet libObj k v
        let (baseName, decOpt) := splitDecorator k
        match decOpt with
        | none =>
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with val := v }
        | some "deps" =>
          let (arr, dyn) : Array String × Array JsVal ← match v with
            | .arr aid => do
              let xs ← sc.getArr aid
              let mut out : Array String := #[]
              let mut dynOut : Array JsVal := #[]
              for x in xs do
                match x with
                | .str s => out := out.push s
                | .closure .. | .native .. => dynOut := dynOut.push x
                | _ => pure ()
              pure (out, dynOut)
            | _ => pure (#[], #[])
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with deps := arr, dynDeps := dyn }
        | some "sig" =>
          let sig ← sc.toJsString v
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with sig := some sig }
        | some "postset" =>
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with postset := some v }
        | some "proxy" =>
          let px ← sc.toJsString v
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with proxy := some px }
        | some "async" =>
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with isAsync := v.isTruthy }
        | some "internal" =>
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with isInternal := v.isTruthy }
        | some "export" =>
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with isExport := v.isTruthy }
        | some "const" =>
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with isConst := v.isTruthy }
        | some "force" =>
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with isForce := v.isTruthy }
        | some "i53abi" =>
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with isI53Abi := v.isTruthy }
        | some "docs" =>
          let ds ← sc.toJsString v
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with docs := some ds }
        | _ => pure ()
    | _ => pure ()

  let _ ← env.defineNative "addToLibrary" fun sc _ args => do
    mergeObjIntoLib sc (args.getD 0 .undef)
    return .undef
  let _ ← env.defineNative "mergeInto" fun sc _ args => do
    let tgt := args.getD 0 .undef
    let src := args.getD 1 .undef
    if let .obj sid := src then
      for (k, v) in (← sc.getObjPairs sid) do sc.objSet tgt k v
    mergeObjIntoLib sc src
    return .undef
  let _ ← env.defineNative "autoAddDeps" fun sc _ args => do
    let objVal := args.getD 0 .undef
    let depName ← sc.toJsString (args.getD 1 (.str ""))
    if let .obj oid := objVal then
      let pairs ← sc.getObjPairs oid
      for (k, _) in pairs do
        if !strContainsSubstr k "__" && k != depName then
          let depsKey := k ++ "__deps"
          let existing ← sc.objGet objVal depsKey
          match existing with
          | .arr aid => sc.setArr aid ((← sc.getArr aid).push (.str depName))
          | _ => sc.objSet objVal depsKey (← sc.mkArr #[.str depName])
    return .undef
  let libBases := Std.HashSet.ofList (libFiles.map fun p => pathBasename p.toString).toList
  let hasFn ← env.mkNative "has" fun sc _ args => do
    let raw ← sc.toJsString (args.getD 0 (.str ""))
    let base := pathBasename raw
    let norm := if base.startsWith "library_" then "lib" ++ strDrop base 8 else base
    return .bool (libBases.contains norm || libBases.contains base)
  let lmObj ← env.mkObj #[("library", libObj), ("has", hasFn)]
  env.define "LibraryManager" lmObj
  env.define "extraLibraryFuncs" (← env.mkArr #[])

  -- Populate C_DEFINES into LibraryManager.library as `$KEY` constants (matching modules.mjs:557)
  if let some (.obj did) ← env.lookup? "C_DEFINES" then
    for (k, v) in (← env.getObjPairs did) do
      if !k.contains ':' then
        let sym := "$" ++ k
        env.objSet libObj sym v
        env.objSet libObj (sym ++ "__const") (.bool true)
        env.objSet libObj (sym ++ "__internal") (.bool true)
        libRef.modify fun m =>
          m.insert sym { val := v, isConst := true, isInternal := true }

  -- Load each library file in order: preprocess -> processMacros -> eval (matching modules.mjs:245)
  for libPath in libFiles do
    if ← isRegularFile libPath then
      try
        let pre ← preprocessFile env cts.srcDir libPath
        let mac ← processMacros env cts.settings pre libPath.toString
        let _ ← evalJsProgramStr env mac libPath.toString
      catch _ =>
        pure ()

  -- Also pull any extraLibraryFuncs appended by libraries
  if let some (.arr aid) ← env.lookup? "extraLibraryFuncs" then
    for x in (← env.getArr aid) do
      let nm ← env.toJsString x
      cts.extraLibFuncs.modify (·.push nm)

  return (← libRef.get)

/-- Compute transitive native dependencies for every library symbol (`--symbols-only`). -/
def runJsSymbolsOnly (s : SettingsManager) (srcDir : System.FilePath) : IO JsSymInfo := do
  let env ← JsScope.mkRoot
  installStdJsBuiltins env
  let cts ← CompileTimeState.init srcDir s
  hydrateSettingsIntoEnv env s
  loadStructInfoIntoEnv env srcDir (s.getBool "MEMORY64")
  installParseTools env cts
  let libFiles := calculateLibraries s srcDir
  let libMap ← loadAllLibraries env cts libFiles

  let mut asyncFuncs : Array String := #[]
  let mut extraFuncs : Array String := ← cts.extraLibFuncs.get
  for (sym, entry) in libMap.toList do
    if entry.isAsync then asyncFuncs := asyncFuncs.push sym
    if entry.isForce then extraFuncs := extraFuncs.push sym

  -- Compute transitive native deps per non-const symbol
  let mut depsOut : Std.HashMap String (Array String) := {}
  for (sym, entry) in libMap.toList do
    if entry.isConst then continue
    let mut visited : Std.HashSet String := {}
    let mut nativeDeps : Std.HashSet String := {}
    let mut worklist : Array String := #[sym]
    while !worklist.isEmpty do
      let cur := worklist.back!
      worklist := worklist.pop
      if visited.contains cur then continue
      visited := visited.insert cur
      if let some ent := libMap.get? cur then
        for d in ent.deps do
          if libMap.contains d then
            if !visited.contains d then worklist := worklist.push d
          else if !isJsOnlySymbol d then
            nativeDeps := nativeDeps.insert d
    depsOut := depsOut.insert sym nativeDeps.toList.toArray

  return {
    deps := depsOut
    asyncFuncs := dedupPreserveOrder asyncFuncs
    extraLibraryFuncs := dedupPreserveOrder extraFuncs
  }

/--
Pure Lean replacement for `tools/compiler.mjs` + `src/jsifier.mjs:runJSify`.
Generates the complete Emscripten JS glue (`shell.js` + `preamble.js` + JS library items +
`postlibrary.js` + `// EMSCRIPTEN_END_FUNCS` + `postamble.js` + `POST_JS_FILES` + `postamble_modularize.js`)
and `ForwardedData` 100% natively in Lean 4 with ZERO Node.js calls!
-/
def runJsify (s : SettingsManager) (srcDir : System.FilePath) : IO (String × ForwardedData) := do
  let env ← JsScope.mkRoot
  installStdJsBuiltins env
  let cts ← CompileTimeState.init srcDir s
  hydrateSettingsIntoEnv env s
  loadStructInfoIntoEnv env srcDir (s.getBool "MEMORY64")
  installParseTools env cts

  -- `preJS()` macro helper embedded inside `shell.js` / `shell_minimal.js`
  let _ ← env.defineNative "preJS" fun _ _ _ => do
    let mut out := ""
    for f in s.getList "PRE_JS_FILES" do
      if ← isRegularFile f then
        let txt ← IO.FS.readFile f
        out := out ++ "\n// include: " ++ f ++ "\n" ++ txt ++ "\n// end include: " ++ f ++ "\n"
    return .str out

  let libFiles := calculateLibraries s srcDir
  let mut libMap ← loadAllLibraries env cts libFiles

  -- Determine root JS symbols to include
  let mut toInclude : Array String := #["$wasmMemory", "$wasmTable"]
  if !s.getBool "MINIMAL_RUNTIME" then
    toInclude := toInclude ++ #[
      "$noExitRuntime",
      "$HEAP8", "$HEAPU8", "$HEAP16", "$HEAPU16", "$HEAP32", "$HEAPU32", "$HEAPF32", "$HEAPF64"
    ]
    let incomingApi := s.getList "INCOMING_MODULE_JS_API"
    if incomingApi.contains "preRun" then toInclude := toInclude.push "$onPreRuns"
    if incomingApi.contains "postRun" then toInclude := toInclude.push "$onPostRuns"
    if s.getBool "WASM_BIGINT" then
      toInclude := toInclude ++ #["$HEAP64", "$HEAPU64"]
  -- Scan PRE_JS_FILES, POST_JS_FILES, and EM_JS_SNIPPETS for implicit runtime helpers (matching jsifier.mjs:683-691)
  let implicitSnippetSet : Std.HashSet String := Std.HashSet.ofList [
    "getDynCaller", "getWasmTableEntry", "makeBigInt", "runtimeKeepalivePush",
    "runtimeKeepalivePop", "UTF8ToString", "getValue", "setValue",
    "HEAP8", "HEAP16", "HEAPU8", "HEAPU16", "HEAP32", "HEAPU32",
    "HEAPF32", "HEAPF64", "HEAP64", "HEAPU64", "FS", "addRunDependency", "removeRunDependency"
  ]
  let mut userSnippets : Array String := s.getList "EM_JS_SNIPPETS"
  for f in (s.getList "PRE_JS_FILES") ++ (s.getList "POST_JS_FILES") do
    if ← isRegularFile f then
      userSnippets := userSnippets.push (← IO.FS.readFile f)
  for snip in userSnippets do
    for tk in lexJs snip do
      if let .ident nm := tk.kind then
        if implicitSnippetSet.contains nm && libMap.contains ("$" ++ nm) then
          toInclude := toInclude.push ("$" ++ nm)
  for sym in s.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE" do
    toInclude := toInclude.push sym
  for sym in (← cts.extraLibFuncs.get) do
    toInclude := toInclude.push sym
  for sym in s.getList "EXPORTED_RUNTIME_METHODS" do
    if libMap.contains ("$" ++ sym) then
      toInclude := toInclude.push ("$" ++ sym)
    else if libMap.contains sym then
      toInclude := toInclude.push sym
  for sym in s.getList "EXPORTED_FUNCTIONS" do
    let clean := demangleCSymbol sym
    if libMap.contains clean then
      toInclude := toInclude.push clean
  if s.getBool "INCLUDE_FULL_LIBRARY" then
    for (sym, entry) in libMap.toList do
      if !entry.isInternal && !entry.isConst then
        toInclude := toInclude.push sym

  -- Helper: check if symbol is defined in Wasm exports
  let wasmExportsSet := Std.HashSet.ofList ((s.getList "WASM_EXPORTS") ++ (s.getList "SIDE_MODULE_EXPORTS")).toList

  -- Recursive dependency-ordered emission of JS library items
  let mut emitted : Std.HashSet String := {}
  let mut libraryItems : Array String := #[]
  let mut libraryAliases : Array String := #[]
  let mut postSets : Array String := #[]
  let mut librarySymbols : Array String := #[]
  let mut extraExports : Array String := #[]
  let mut asyncFuncs : Array String := #[]
  let mut proxiedFuncs : Array String := #[]
  let mut libDefs : Std.HashMap String (Option String × Option String) := {}
  let emitTsd := s.getBool "EMIT_TSD"

  -- Iterative DFS with explicit visit/emit states for exact post-order (dependencies before dependents)
  let mut stack : Array (String × Bool) := toInclude.reverse.map (·, false)
  let mut visiting : Std.HashSet String := {}

  while !stack.isEmpty do
    let (sym, isPost) := stack.back!
    stack := stack.pop
    if emitted.contains sym then continue

    if isPost then
      emitted := emitted.insert sym
      let some entry := libMap.get? sym | continue
      if entry.isAsync then asyncFuncs := asyncFuncs.push sym
      let mangled := mangleCSymbolName sym
      librarySymbols := librarySymbols.push mangled
      if entry.isExport then extraExports := extraExports.push mangled

      let wasmBigInt := s.getBool "WASM_BIGINT"
      let mem64 := s.getBool "MEMORY64"
      let canAddr2Gb := s.getBool "CAN_ADDRESS_2GB"

      let emitDecl (trimmed : String) : String :=
        -- Compute base declaration (named `targetName`)
        let mkBase (targetName : String) : String :=
          if trimmed.startsWith "function(" || trimmed.startsWith "function (" then
            s!"  function {targetName}{strDrop trimmed 8}"
          else if trimmed.startsWith "async function(" || trimmed.startsWith "async function (" then
            s!"  async function {targetName}{strDrop trimmed 14}"
          else if trimmed.startsWith (sym ++ "(") || trimmed.startsWith (sym ++ " (") then
            s!"  function {targetName}{strDrop trimmed sym.length}"
          else if trimmed.startsWith ("async " ++ sym ++ "(") || trimmed.startsWith ("async " ++ sym ++ " (") then
            s!"  async function {targetName}{strDrop trimmed (6 + sym.length)}"
          else if trimmed.startsWith (mangled ++ "(") || trimmed.startsWith (mangled ++ " (") then
            s!"  function {targetName}{strDrop trimmed mangled.length}"
          else if trimmed.startsWith ("async " ++ mangled ++ "(") || trimmed.startsWith ("async " ++ mangled ++ " (") then
            s!"  async function {targetName}{strDrop trimmed (6 + mangled.length)}"
          else
            s!"  var {targetName} = {trimmed};"
        -- Apply upstream `jsifier.mjs:445-516` `i53abi` / `MEMORY64` BigInt <-> Number ABI wrapper when needed!
        match entry.sig with
        | some sigStr =>
          let sigChars := sigStr.toList
          let retTy := sigChars.headD 'v'
          let paramTys := sigChars.tailD []
          let needsParamConv := paramTys.any fun t =>
            (wasmBigInt && ((mem64 && t == 'p') || (entry.isI53Abi && t == 'j'))) ||
            (!wasmBigInt && entry.isI53Abi && t == 'j') ||
            (canAddr2Gb && t == 'p')
          let needsRetConv := (retTy == 'j' && entry.isI53Abi) || (retTy == 'p' && mem64)
          if !isJsOnlySymbol sym && (needsParamConv || needsRetConv) then
            let innerName := mangled ++ "__inner"
            let baseDecl := mkBase innerName
            let (outerParams, callArgs) := Id.run do
              let mut op : Array String := #[]
              let mut ca : Array String := #[]
              let mut idx : Nat := 0
              for t in paramTys do
                let nm := s!"_a{idx}"
                idx := idx + 1
                if wasmBigInt && ((mem64 && t == 'p') || (entry.isI53Abi && t == 'j')) then
                  op := op.push nm
                  ca := ca.push s!"bigintToI53Checked({nm})"
                else if !wasmBigInt && entry.isI53Abi && t == 'j' then
                  op := op.push (nm ++ "_lo")
                  op := op.push (nm ++ "_hi")
                  ca := ca.push s!"convertI32PairToI53Checked({nm}_lo, {nm}_hi)"
                else if canAddr2Gb && t == 'p' then
                  op := op.push nm
                  ca := ca.push s!"({nm} >>> 0)"
                else
                  op := op.push nm
                  ca := ca.push nm
              return (op, ca)
            let asyncPfx := if entry.isAsync then "async " else ""
            let awaitPfx := if entry.isAsync then "await " else ""
            let callExpr := s!"{awaitPfx}{innerName}({", ".intercalate callArgs.toList})"
            let bodyLine :=
              if retTy == 'v' then s!"    {callExpr};"
              else if needsRetConv then
                if wasmBigInt then s!"    return BigInt({callExpr});"
                else s!"    var _r = {callExpr}; setTempRet0(Math.floor(_r / 4294967296)); return _r | 0;"
              else s!"    return {callExpr};"
            baseDecl ++ "\n" ++
              s!"  {asyncPfx}function {mangled}({", ".intercalate outerParams.toList}) \{\n{bodyLine}\n  }"
          else
            mkBase mangled
        | none => mkBase mangled

      -- Handle string values: alias vs `=expr` vs const string literal vs raw JS snippet
      match entry.val with
      | .str strVal =>
        let isAlias := !entry.isConst && !strVal.startsWith "=" &&
          (libMap.contains strVal || wasmExportsSet.contains strVal)
        if isAlias then
          if wasmExportsSet.contains strVal then
            cts.nativeAliases.modify fun m => m.insert mangled strVal
          else
            let targetMangled := mangleCSymbolName strVal
            libraryAliases := libraryAliases.push s!"  var {mangled} = {targetMangled};"
        else if entry.isConst then
          libraryItems := libraryItems.push s!"  var {mangled} = {(Lean.Json.str strVal).compress};"
        else if strVal.startsWith "=" then
          let expr := strTrim (strDrop strVal 1)
          libraryAliases := libraryAliases.push s!"  var {mangled} = {expr};"
        else
          let expanded ← processMacros env s strVal s!"<lib:{sym}>"
          let trimmed := strTrim expanded
          libraryItems := libraryItems.push (emitDecl trimmed)
          if emitTsd then
            libDefs := libDefs.insert mangled (entry.docs, some trimmed)
      | .undef =>
        libraryItems := libraryItems.push s!"  var {mangled};"
      | val =>
        let rawSnippet ← env.stringifyWithFunctions val
        let expanded ← processMacros env s rawSnippet s!"<lib:{sym}>"
        let trimmed := strTrim expanded
        libraryItems := libraryItems.push (emitDecl trimmed)
        if emitTsd then
          libDefs := libDefs.insert mangled (entry.docs, some trimmed)
      if let some psVal := entry.postset then
        let psStr ← match psVal with
          | .closure .. | .native .. => do
            let res ← callJsVal env psVal .undef #[]
            match res with
            | .undef | .null => pure ""
            | other => env.toJsString other
          | other => env.toJsString other
        if !psStr.isEmpty then
          let psExp ← processMacros env s psStr s!"<postset:{sym}>"
          if !psExp.isEmpty then
            postSets := postSets.push ("  " ++ psExp)
      if entry.proxy.isSome && s.getBool "PTHREADS" then
        proxiedFuncs := proxiedFuncs.push mangled
    else
      if visiting.contains sym then continue
      let entryOpt := libMap.get? sym
      let mkCatchSynth (base : LibSymbol) : LibSymbol :=
        let nStr := strDrop sym 26
        let n := nStr.toNat?.getD 0
        let argNames := (List.range n).map fun i => s!"a{i}"
        let argList := ", ".intercalate argNames
        let fnCode := s!"function({argList}) \{ return findMatchingCatch([{argList}]); }"
        { base with val := .str fnCode, deps := base.deps.push "$findMatchingCatch" }
      let entry ← match entryOpt with
        | some e =>
          if sym.startsWith "__cxa_find_matching_catch_" && e.val.typeofStr == "undefined" then
            let synth := mkCatchSynth e
            libMap := libMap.insert sym synth
            pure synth
          else pure e
        | none =>
          if sym.startsWith "__cxa_find_matching_catch_" then
            let synth := mkCatchSynth {}
            libMap := libMap.insert sym synth
            pure synth
          else continue
      visiting := visiting.insert sym
      stack := stack.push (sym, true)
      let mut deps : Array String := entry.deps
      -- Add i53abi / MEMORY64 conversion helpers as dependencies if this symbol's sig needs them
      if !isJsOnlySymbol sym then
        if let some sigStr := entry.sig then
          let paramTys := sigStr.toList.tailD []
          let wasmBigInt := s.getBool "WASM_BIGINT"
          let mem64 := s.getBool "MEMORY64"
          if wasmBigInt && paramTys.any (fun t => (mem64 && t == 'p') || (entry.isI53Abi && t == 'j')) then
            deps := deps.push "$bigintToI53Checked"
          if !wasmBigInt && entry.isI53Abi && paramTys.any (fun t => t == 'j') then
            deps := deps.push "$convertI32PairToI53Checked"
      for dynFn in entry.dynDeps do
        let res ← callJsVal env dynFn .undef #[]
        match res with
        | .str s => if !s.isEmpty then deps := deps.push s
        | .arr aid2 => for y in (← env.getArr aid2) do deps := deps.push (← env.toJsString y)
        | _ => pure ()
      if let .str strVal := entry.val then
        if !entry.isConst && !strVal.startsWith "=" && libMap.contains strVal then
          deps := deps.push strVal
        else if !entry.isConst then
          deps := deps ++ calcImplicitDeps strVal libMap sym
      else if entry.val.typeofStr != "undefined" then
        let rawSnip ← env.stringifyWithFunctions entry.val
        let impDeps := calcImplicitDeps rawSnip libMap sym
        deps := deps ++ impDeps
      for d in deps.reverse do
        if !emitted.contains d && !visiting.contains d && libMap.contains d then
          stack := stack.push (d, false)

  -- Expose `addedLibraryItems` object in `env` for `#if '$FS' in addedLibraryItems` etc. in preamble/postamble!
  let addedLibObj ← env.mkObj #[]
  for sym in emitted.toList do
    env.objSet addedLibObj sym (.bool true)
  env.define "addedLibraryItems" addedLibObj

  -- Register `exportJSSymbols()` helper used by `postamble.js` / `postamble_minimal.js`
  let emittedSet := Std.HashSet.ofList librarySymbols.toList
  let _ ← env.defineNative "exportJSSymbols" fun _ _ _ => do
    let mut lines : Array String := #[]
    for rtSym in s.getList "EXPORTED_RUNTIME_METHODS" do
      let jsName := if rtSym.startsWith "$" then strDrop rtSym 1 else rtSym
      if emittedSet.contains jsName || isJsIdentifier jsName then
        lines := lines.push s!"if (typeof {jsName} != 'undefined') Module['{jsName}'] = {jsName};"
    for expSym in extraExports do
      lines := lines.push s!"Module['{expSym}'] = {expSym};"
    return .str ("\n".intercalate lines.toList)

  -- Assemble output sections in exact `finalCombiner` order!
  let minimal := s.getBool "MINIMAL_RUNTIME"
  let shellFile := srcDir / (if minimal then "shell_minimal.js" else "shell.js")
  let preambleFile := srcDir / (if minimal then "preamble_minimal.js" else "preamble.js")
  let postlibraryFile := srcDir / "postlibrary.js"
  let postambleFile := srcDir / (if minimal then "postamble_minimal.js" else "postamble.js")
  let postModularizeFile := srcDir / "postamble_modularize.js"

  let renderTemplate (p : System.FilePath) : IO String := do
    if !(← isRegularFile p) then return ""
    let pre ← preprocessFile env srcDir p
    processMacros env s pre p.toString

  let mut outParts : Array String := #[]
  outParts := outParts.push (← renderTemplate shellFile)
  outParts := outParts.push (← renderTemplate preambleFile)
  outParts := outParts.push "// Begin JS library code\n"
  outParts := outParts.push ("\n".intercalate libraryItems.toList)
  if !libraryAliases.isEmpty then
    outParts := outParts.push ("\n" ++ "\n".intercalate libraryAliases.toList)
  if !postSets.isEmpty then
    outParts := outParts.push ("\n" ++ "\n".intercalate postSets.toList)
  outParts := outParts.push "\n// End JS library code\n"
  if !minimal then
    outParts := outParts.push (← renderTemplate postlibraryFile)
  if s.getBool "PTHREADS" then
    outParts := outParts.push s!"var proxiedFunctionTable = [{", ".intercalate proxiedFuncs.toList}];\n"
  outParts := outParts.push "// EMSCRIPTEN_END_FUNCS\n"
  outParts := outParts.push (← renderTemplate postambleFile)

  for pf in s.getList "POST_JS_FILES" do
    if ← isRegularFile pf then
      let txt ← IO.FS.readFile pf
      outParts := outParts.push s!"\n// include: {pf}\n{txt}\n// end include: {pf}\n"

  let modVal := s.get "MODULARIZE"
  if modVal.isTruthy && modVal.asString != "instance" then
    outParts := outParts.push (← renderTemplate postModularizeFile)

  let readHookArr (arrName : String) (ref : IO.Ref (Array String)) : IO String := do
    let mut items : Array String := #[]
    match (← env.lookup? arrName) with
    | some (.arr aid) =>
      for v in (← env.getArr aid) do
        let s ← env.toJsString v
        if !s.isEmpty then items := items.push s
    | _ => pure ()
    for s in (← ref.get) do
      if !s.isEmpty && !items.contains s then items := items.push s
    return "\n  ".intercalate items.toList

  let glue := "\n".intercalate outParts.toList
  let forwarded : ForwardedData := {
    librarySymbols := dedupPreserveOrder librarySymbols
    extraExports := dedupPreserveOrder extraExports
    nativeAliases := ← cts.nativeAliases.get
    warnings := ← cts.warningsRef.get
    asyncFuncs := dedupPreserveOrder asyncFuncs
    libraryDefinitions := libDefs
    atModules := ← readHookArr "ATMODULES" cts.atModules
    atPreRuns := ← readHookArr "ATPRERUNS" cts.atPreRuns
    atInits := ← readHookArr "ATINITS" cts.atInits
    atPostCtors := ← readHookArr "ATPOSTCTORS" cts.atPostCtors
    atMains := ← readHookArr "ATMAINS" cts.atMains
    atPostRuns := ← readHookArr "ATPOSTRUNS" cts.atPostRuns
    atExits := ← readHookArr "ATEXITS" cts.atExits
  }
  return (glue, forwarded)

end LeanEmscripten.Js
