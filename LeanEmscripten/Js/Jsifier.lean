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
import LeanEmscripten.Js.Modules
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

/-- Extract `${...}` interpolation expressions from a raw JS template literal string. -/
private def extractTemplateExprs (raw : String) : Array String := Id.run do
  let cs := raw.toList.toArray
  let n := cs.size
  let mut exprs : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    let c := cs.getD i '\x00'
    if c == '\\' && i + 1 < n then
      i := i + 2
    else if c == '$' && i + 1 < n && cs.getD (i + 1) '\x00' == '{' then
      i := i + 2
      let start := i
      let mut depth : Nat := 1
      while i < n && depth > 0 do
        let ch := cs.getD i '\x00'
        if ch == '\\' && i + 1 < n then i := i + 2
        else if ch == '\'' || ch == '"' || ch == '`' then
          let q := ch; i := i + 1
          while i < n && cs.getD i '\x00' != q do
            if cs.getD i '\x00' == '\\' && i + 1 < n then i := i + 2 else i := i + 1
          if i < n then i := i + 1
        else if ch == '{' then depth := depth + 1; i := i + 1
        else if ch == '}' then depth := depth - 1; i := i + 1
        else i := i + 1
      let endIdx := if depth == 0 && i > start then i - 1 else i
      exprs := exprs.push (String.ofList (cs.extract start endIdx).toList)
    else
      i := i + 1
  return exprs

/-- Extract implicit JS library symbol dependencies by scanning identifier tokens (including `${...}` in templates)
in snippet `code` (matching `src/jsifier.mjs:273-315`, total fuel-bounded). -/
private def calcImplicitDepsAux (fuel : Nat) (code : String) (libMap : Std.HashMap String LibSymbol)
    (selfName : String) : Array String :=
  match fuel with
  | 0 => #[]
  | fuel + 1 => Id.run do
    let toks := lexJs code
    let mut deps : Std.HashSet String := {}
    let mut typeofSyms : Std.HashSet String := {}
    for i in [:toks.size] do
      let tk := toks.getD i { kind := .eof }
      match tk.kind with
      | .template raw =>
        for exprStr in extractTemplateExprs raw do
          for d in calcImplicitDepsAux fuel exprStr libMap selfName do
            deps := deps.insert d
      | .ident nm =>
        let prevKind := if i > 0 then (toks[i - 1]?).map (·.kind) else none
        let nextKind := (toks[i + 1]?).map (·.kind)
        if prevKind == some (.punct ".") || prevKind == some (.punct "?.") then continue
        if prevKind == some (.kw "function") || prevKind == some (.kw "class") then continue
        if nextKind == some (.punct ":") && (prevKind == some (.punct "{") || prevKind == some (.punct ",")) then continue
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

private def calcImplicitDeps (code : String) (libMap : Std.HashMap String LibSymbol)
    (selfName : String) : Array String :=
  calcImplicitDepsAux 32 code libMap selfName

/-- Compute transitive native dependencies for every library symbol (`--symbols-only`). -/
def runJsSymbolsOnly (s : SettingsManager) (srcDir : System.FilePath) : IO JsSymInfo := do
  let env ← JsScope.mkRoot
  installStdJsBuiltins env
  let cts ← CompileTimeState.init srcDir s (emitWarnings := false)
  hydrateSettingsIntoEnv env s
  loadStructInfoIntoEnv env srcDir (s.getBool "MEMORY64")
  installParseTools env cts
  let libFiles ← calculateLibrariesIO s srcDir
  let libMap ← loadAllLibraries env cts libFiles

  let mut asyncFuncs : Array String := #[]
  let mut extraFuncs : Array String := ← cts.extraLibFuncs.get
  for (sym, entry) in libMap.toList do
    if entry.isAsync then asyncFuncs := asyncFuncs.push sym
    if entry.isForce then extraFuncs := extraFuncs.push sym

  -- Precompute direct dependencies (explicit + proxy + alias + implicit val/postset deps, matching jsifier.mjs:925-948)
  let mut directDeps : Std.HashMap String (Array String) := {}
  for (sym, ent) in libMap.toList do
    if ent.isConst then continue
    let mut allDeps := ent.deps
    if s.getBool "SHARED_MEMORY" && s.getBool "PTHREADS" &&
       (ent.proxy == some "sync" || ent.proxy == some "async") then
      let retIsPtr := match ent.sig with | some sg => sg.startsWith "p" | none => false
      allDeps := allDeps.push (if s.getBool "MEMORY64" && retIsPtr then "$proxyToMainThreadPtr" else "$proxyToMainThread")
    if s.getInt "ASYNCIFY" == 1 && ent.asyncMode == some "auto" && !isJsOnlySymbol sym then
      allDeps := allDeps.push "$Asyncify"
    match ent.val with
    | .str strVal =>
      if !ent.isConst && !strVal.startsWith "=" && libMap.contains strVal then
        allDeps := allDeps.push strVal
      else if !ent.isConst || strVal.startsWith "=" then
        let clean := if strVal.startsWith "=" || strVal.startsWith ";" then strDrop strVal 1 else strVal
        allDeps := allDeps ++ calcImplicitDeps clean libMap sym
    | val =>
      if val.typeofStr != "undefined" then
        let rawSnip ← env.stringifyWithFunctions val
        allDeps := allDeps ++ calcImplicitDeps rawSnip libMap sym
    if let some psVal := ent.postset then
      if let .str psStr := psVal then
        allDeps := allDeps ++ calcImplicitDeps psStr libMap sym
    directDeps := directDeps.insert sym allDeps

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
      if let some allDeps := directDeps.get? cur then
        for d in allDeps do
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

  let libFiles ← calculateLibrariesIO s srcDir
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
    if s.getBool "EXIT_RUNTIME" || s.getBool "PTHREADS" then
      toInclude := toInclude ++ #["$runtimeKeepalivePush", "$runtimeKeepalivePop"]
  -- Scan PRE_JS_FILES, POST_JS_FILES, and EM_JS_SNIPPETS for implicit runtime helpers (matching jsifier.mjs:683-691)
  let implicitSnippetSet : Std.HashSet String := Std.HashSet.ofList [
    "getDynCaller", "getWasmTableEntry", "makeBigInt", "runtimeKeepalivePush",
    "runtimeKeepalivePop", "UTF8ToString", "getValue", "setValue",
    "HEAP8", "HEAP16", "HEAPU8", "HEAPU16", "HEAP32", "HEAPU32",
    "HEAPF32", "HEAPF64", "HEAP64", "HEAPU64", "FS", "addRunDependency", "removeRunDependency",
    "Asyncify"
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
      let asyncifyMode := s.getInt "ASYNCIFY"
      let symIsAsync := asyncifyMode != 0 && entry.isAsync
      if symIsAsync then asyncFuncs := asyncFuncs.push sym
      let mangled := mangleCSymbolName sym
      librarySymbols := librarySymbols.push mangled
      if entry.isExport then extraExports := extraExports.push mangled

      let wasmBigInt := s.getBool "WASM_BIGINT"
      let mem64 := s.getBool "MEMORY64"
      let canAddr2Gb := s.getBool "CAN_ADDRESS_2GB"
      let isMainMod := s.getBool "MAIN_MODULE"
      let isPthreads := s.getBool "PTHREADS"
      let isSharedMem := s.getBool "SHARED_MEMORY"
      let needProxy := isSharedMem && isPthreads &&
        (entry.proxy == some "sync" || entry.proxy == some "async")
      let curProxyIdx := proxiedFuncs.size

      let emitDecl (trimmed : String) : String :=
        -- Compute base declaration (named `targetName`)
        let mkBase (targetName : String) : String :=
          if trimmed.startsWith "function(" || trimmed.startsWith "function (" then
            s!"  function {targetName}{strDrop trimmed 8}"
          else if trimmed.startsWith "async function(" || trimmed.startsWith "async function (" then
            s!"  async function {targetName}{strDrop trimmed 14}"
          else if trimmed.startsWith "class {" || trimmed.startsWith "class{" then
            s!"  class {targetName} {strDrop trimmed 5}"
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
        let addMeta (code : String) : String := Id.run do
          let mut res := code
          if isMainMod && !isJsOnlySymbol sym then
            if let some sigStr := entry.sig then
              let effSig :=
                if !wasmBigInt then
                  match sigStr.toList with
                  | r :: ps =>
                    let r' := if r == 'j' then 'i' else r
                    String.singleton r' ++ String.join (ps.map fun c => if c == 'j' then "ii" else String.singleton c)
                  | [] => ""
                else sigStr
              res := res ++ s!"\n  {mangled}.sig = '{effSig}';"
          if symIsAsync then
            res := res ++ s!"\n  {mangled}.isAsync = true;"
          return res
        -- Wrap `__async: 'auto'` under `ASYNCIFY == 1` via `Asyncify.handleAsync` (`jsifier.mjs:565-588`)
        let wrapAutoAsync (targetName : String) (innerCode : String) : String :=
          if asyncifyMode == 1 && entry.asyncMode == some "auto" && !isJsOnlySymbol sym then
            let autoInner := targetName ++ "__auto"
            let innerDecl := innerCode
            let ret64 := match entry.sig with
              | some sg => (mem64 && sg.startsWith "p") || sg.startsWith "j"
              | none => false
            let callAsync :=
              if ret64 && wasmBigInt then s!"BigInt(Asyncify.handleAsync(() => {autoInner}(...args)))"
              else s!"Asyncify.handleAsync(() => {autoInner}(...args))"
            let proxiedGuard :=
              if isPthreads && entry.proxy == some "sync" then
                s!"    if (PThread.currentProxiedOperationCallerThread) return {autoInner}(...args);\n"
              else ""
            innerDecl ++ "\n" ++
              s!"  function {targetName}(...args) \{\n{proxiedGuard}    return {callAsync};\n  }"
          else
            innerCode
        let extractJsParamNames (code : String) : Option (Array String) := Id.run do
          let toks := lexJs code
          let n := toks.size
          if n == 0 then return none
          let mut i : Nat := 0
          if i < n && (toks[i]!.kind == .kw "async" || toks[i]!.kind == .ident "async") then
            i := i + 1
          if i < n && toks[i]!.kind == .kw "function" then
            i := i + 1
            if i < n then
              if let .ident _ := toks[i]!.kind then i := i + 1
          else if i + 1 < n then
            match toks[i]!.kind, toks[i + 1]!.kind with
            | .ident nm, .punct "=>" => return some #[nm]
            | .ident _, .punct "(" => i := i + 1
            | _, _ => pure ()
          if i >= n || toks[i]!.kind != .punct "(" then return none
          i := i + 1
          if i < n && toks[i]!.kind == .punct ")" then return some #[]
          let mut params : Array String := #[]
          let mut depth : Nat := 0
          let mut expectName := true
          let mut idx : Nat := 0
          while i < n do
            let k := toks[i]!.kind
            if depth == 0 && k == .punct ")" then
              return some params
            if k == .punct "(" || k == .punct "[" || k == .punct "{" then
              if depth == 0 && expectName then
                params := params.push s!"_p{idx}"
                idx := idx + 1
                expectName := false
              depth := depth + 1
            else if k == .punct ")" || k == .punct "]" || k == .punct "}" then
              if depth > 0 then depth := depth - 1
            else if depth == 0 && k == .punct "," then
              expectName := true
            else if depth == 0 && k == .punct "..." then
              return none
            else if depth == 0 && expectName then
              match k with
              | .ident nm =>
                params := params.push nm
                idx := idx + 1
                expectName := false
              | _ =>
                params := params.push s!"_p{idx}"
                idx := idx + 1
                expectName := false
            i := i + 1
          return none
        -- Inject conversion lines immediately after opening `{` of a JS function/arrow body, or wrap expression-body arrow (`=> expr`) into block body!
        let injectBodyPrologue (code : String) (prologue : String) : Option String := Id.run do
          let toks := lexJs code
          let n := toks.size
          let mut i : Nat := 0
          let mut pDepth : Nat := 0
          while i < n do
            let tk := toks[i]!
            match tk.kind with
            | .punct "(" => pDepth := pDepth + 1
            | .punct ")" => if pDepth > 0 then pDepth := pDepth - 1
            | .punct "{" =>
              if pDepth == 0 then
                let afterBrace := tk.endPos
                return some (String.ofList (code.toList.take afterBrace) ++ "\n" ++ prologue ++ strDrop code afterBrace)
            | .punct "=>" =>
              if pDepth == 0 then
                if let some nxt := toks[i + 1]? then
                  if nxt.kind != .punct "{" then
                    let afterArrow := tk.endPos
                    let rest := strTrim (strDrop code afterArrow)
                    let bodyExpr := if rest.endsWith ";" then strDropEnd rest 1 else rest
                    return some (String.ofList (code.toList.take afterArrow) ++ " {\n" ++ prologue ++ "\n    return " ++ bodyExpr ++ ";\n  };")
            | _ => pure ()
            i := i + 1
          return none
        let emitCore (targetName : String) : String × Option (Array String) :=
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
            let canInlineParamConv :=
              needsParamConv && !needsRetConv && (wasmBigInt || !entry.isI53Abi)
            let inlinedOpt : Option (String × Option (Array String)) :=
              if !isJsOnlySymbol sym && canInlineParamConv then
                match extractJsParamNames trimmed with
                | some pNames =>
                  if pNames.size == paramTys.length then
                    let convLines := Id.run do
                      let mut ls : Array String := #[]
                      for idx in [:pNames.size] do
                        let p := pNames[idx]!
                        let t := paramTys[idx]!
                        if wasmBigInt && ((mem64 && t == 'p') || (entry.isI53Abi && t == 'j')) then
                          ls := ls.push s!"    {p} = bigintToI53Checked({p});"
                        else if canAddr2Gb && t == 'p' then
                          ls := ls.push s!"    {p} >>>= 0;"
                      return ls
                    let baseDecl := mkBase targetName
                    match injectBodyPrologue baseDecl ("\n".intercalate convLines.toList) with
                    | some inlined => some (inlined, some pNames)
                    | none => none
                  else none
                | none => none
              else none
            match inlinedOpt with
            | some res => res
            | none =>
            if !isJsOnlySymbol sym && (needsParamConv || needsRetConv) then
              let innerName := targetName ++ "__inner"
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
              let asyncPfx := if symIsAsync && asyncifyMode == 2 then "async " else ""
              let awaitPfx := if symIsAsync && asyncifyMode == 2 then "await " else ""
              let callExpr := s!"{awaitPfx}{innerName}({", ".intercalate callArgs.toList})"
              let bodyLine :=
                if retTy == 'v' then s!"    {callExpr};"
                else if needsRetConv then
                  if wasmBigInt then s!"    return BigInt({callExpr});"
                  else s!"    var _r = {callExpr}; setTempRet0(Math.floor(_r / 4294967296)); return _r | 0;"
                else s!"    return {callExpr};"
              (baseDecl ++ "\n" ++
                s!"  {asyncPfx}function {targetName}({", ".intercalate outerParams.toList}) \{\n{bodyLine}\n  }",
               some outerParams)
            else
              (mkBase targetName, extractJsParamNames trimmed)
          | none => (mkBase targetName, extractJsParamNames trimmed)
        let emitUnproxied (targetName : String) : String × Option (Array String) :=
          if asyncifyMode == 1 && entry.asyncMode == some "auto" && !isJsOnlySymbol sym then
            let (inner, psOpt) := emitCore (targetName ++ "__auto")
            (wrapAutoAsync targetName inner, psOpt)
          else
            emitCore targetName
        -- Wrap `__proxy: 'sync'|'async'` for PTHREADS & WASM_WORKERS (`jsifier.mjs:769-821`)
        let finalDecl :=
          if needProxy then
            let unproxName := mangled ++ "__unproxied"
            let (inner, psOpt) := emitUnproxied unproxName
            let proxyMode : Nat :=
              if entry.proxy == some "sync" then
                if entry.isAsync || entry.asyncMode == some "auto" then 2 else 1
              else 0
            let retIsPtr := match entry.sig with | some sg => sg.startsWith "p" | none => false
            let proxyFunc := if mem64 && retIsPtr then "proxyToMainThreadPtr" else "proxyToMainThread"
            let (paramDecl, proxyTail, fwdArgs) := match psOpt with
              | some ps =>
                let pList := ", ".intercalate ps.toList
                (pList, if ps.isEmpty then "" else ", " ++ pList, pList)
              | none => ("...args", ", ...args", "...args")
            inner ++ "\n" ++
              s!"  function {mangled}({paramDecl}) \{\n    if (ENVIRONMENT_IS_PTHREAD) return {proxyFunc}({curProxyIdx}, 0, {proxyMode}{proxyTail});\n    return {unproxName}({fwdArgs});\n  }"
          else if isSharedMem && !isPthreads && s.getBool "WASM_WORKERS" && s.getBool "ASSERTIONS" &&
                  (entry.proxy == some "sync" || entry.proxy == some "async") then
            let unproxName := mangled ++ "__unproxied"
            let (inner, psOpt) := emitUnproxied unproxName
            let (paramDecl, fwdArgs) := match psOpt with
              | some ps => let pList := ", ".intercalate ps.toList; (pList, pList)
              | none => ("...args", "...args")
            inner ++ "\n" ++
              s!"  function {mangled}({paramDecl}) \{\n    assert(!ENVIRONMENT_IS_WASM_WORKER, \"attempt to call proxied function '{mangled}' from a Wasm Worker (where proxying is not possible)\");\n    return {unproxName}({fwdArgs});\n  }"
          else
            (emitUnproxied mangled).1
        addMeta finalDecl

      -- Handle string values: alias vs `=expr` vs const string literal vs raw JS snippet
      let mut didEmitProxy := false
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
        else if strVal.startsWith "=" then
          let expr := strTrim (strDrop strVal 1)
          libraryAliases := libraryAliases.push s!"  var {mangled} = {expr};"
        else if entry.isConst then
          libraryItems := libraryItems.push s!"  var {mangled} = {(Lean.Json.str strVal).compress};"
        else if strVal.startsWith ";" then
          let expanded ← processMacros env s strVal s!"<lib:{sym}>"
          let trimmed := strTrim expanded
          let suffix := if trimmed.endsWith ";" || trimmed.endsWith "}" then "" else ";"
          libraryItems := libraryItems.push s!"  var {mangled}{trimmed}{suffix}"
        else
          let expanded ← processMacros env s strVal s!"<lib:{sym}>"
          let trimmed := strTrim expanded
          let isPropAlias := !trimmed.isEmpty && trimmed.contains '.' &&
            (trimmed.splitOn ".").all isJsIdentifier
          if isPropAlias then
            libraryAliases := libraryAliases.push s!"  var {mangled} = {trimmed};"
          else
            libraryItems := libraryItems.push (emitDecl trimmed)
            didEmitProxy := needProxy
            if emitTsd then
              libDefs := libDefs.insert mangled (entry.docs, some trimmed)
      | .undef =>
        libraryItems := libraryItems.push s!"  var {mangled};"
      | val =>
        let rawSnippet ← env.stringifyWithFunctions val
        let expanded ← processMacros env s rawSnippet s!"<lib:{sym}>"
        let trimmed := strTrim expanded
        libraryItems := libraryItems.push (emitDecl trimmed)
        didEmitProxy := needProxy
        if emitTsd then
          libDefs := libDefs.insert mangled (entry.docs, some trimmed)
      if didEmitProxy then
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
      -- Pull in `$proxyToMainThread` / `$proxyToMainThreadPtr` for proxied pthread library functions
      if s.getBool "SHARED_MEMORY" && s.getBool "PTHREADS" &&
         (entry.proxy == some "sync" || entry.proxy == some "async") then
        let retIsPtr := match entry.sig with | some sg => sg.startsWith "p" | none => false
        deps := deps.push (if s.getBool "MEMORY64" && retIsPtr then "$proxyToMainThreadPtr" else "$proxyToMainThread")
      if s.getInt "ASYNCIFY" == 1 && entry.asyncMode == some "auto" && !isJsOnlySymbol sym then
        deps := deps.push "$Asyncify"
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
      -- Evaluate and push `__postset` in PRE-ORDER (matching `jsifier.mjs:965-975`), so parent
      -- postsets (e.g. `$FS__postset`: `FS.staticInit()`) run before child postsets (e.g. `$NODERAWFS__postset`)!
      if let some psVal := entry.postset then
        let psSnip ← match psVal with
          | .closure .. | .native .. => do
            let res ← callJsVal env psVal .undef #[]
            match res with | .undef | .null => pure "" | other => env.toJsString other
          | other => env.toJsString other
        if !psSnip.isEmpty then
          let psExp ← processMacros env s psSnip s!"<postset:{sym}>"
          if !psExp.isEmpty then
            postSets := postSets.push ("  " ++ psExp ++ ";")
            deps := deps ++ calcImplicitDeps psExp libMap sym
      for d in deps.reverse do
        if !emitted.contains d && !visiting.contains d && libMap.contains d then
          stack := stack.push (d, false)

  -- Expose `addedLibraryItems` object in `env` for `#if '$FS' in addedLibraryItems` etc. in preamble/postamble!
  let addedLibObj ← env.mkObj #[]
  for sym in emitted.toList do
    env.objSet addedLibObj sym (.bool true)
  env.define "addedLibraryItems" addedLibObj

  -- Validate `EXPORTED_RUNTIME_METHODS` against valid runtime elements + loaded JS library symbols (src/modules.mjs:673-729)
  let validRuntimeElements : Std.HashSet String := Id.run do
    let mut set : Std.HashSet String := Std.HashSet.ofList [
      "run", "out", "err", "callMain", "abort", "wasmExports", "wasmMemory", "wasmTable",
      "HEAP8", "HEAPU8", "HEAP16", "HEAPU16", "HEAP32", "HEAPU32",
      "HEAPF32", "HEAPF64", "HEAP64", "HEAPU64",
      "HEAP_DATA_VIEW", "WasmSourceMap", "writeStackCookie", "checkStackCookie",
      "getCompilerSetting", "prettyPrint", "addRunDependency", "removeRunDependency",
      "stackSave", "stackRestore", "stackAlloc"
    ]
    for (sym, entry) in libMap.toList do
      if sym.startsWith "$" && !entry.isInternal then
        set := set.insert (strDrop sym 1)
      else if !sym.startsWith "$" && !entry.isInternal then
        set := set.insert sym
    for sym in librarySymbols do
      set := set.insert sym
    for sym in extraExports do
      set := set.insert sym
    return set
  for rtSym in s.getList "EXPORTED_RUNTIME_METHODS" do
    let jsName := if rtSym.startsWith "$" then strDrop rtSym 1 else rtSym
    let isKnown :=
      validRuntimeElements.contains jsName ||
      jsName.startsWith "dynCall_"
    if !isKnown then
      throw (IO.userError s!"undefined exported symbol: \"{rtSym}\" in EXPORTED_RUNTIME_METHODS")

  -- Register `exportJSSymbols()` helper used by `postamble.js` / `postamble_minimal.js`
  let emittedSet := Std.HashSet.ofList librarySymbols.toList
  let _ ← env.defineNative "exportJSSymbols" fun _ _ _ => do
    let mut lines : Array String := #[]
    for rtSym in s.getList "EXPORTED_RUNTIME_METHODS" do
      let jsName := if rtSym.startsWith "$" then strDrop rtSym 1 else rtSym
      if emittedSet.contains jsName || validRuntimeElements.contains jsName || jsName.startsWith "dynCall_" || isJsIdentifier jsName then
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
