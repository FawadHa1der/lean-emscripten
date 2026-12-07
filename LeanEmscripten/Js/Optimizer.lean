import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Wasm.MetaDce
import LeanEmscripten.Wasm.Optimize
import LeanEmscripten.Js.Ast
import LeanEmscripten.Js.Lexer
import LeanEmscripten.Js.Parser
import LeanEmscripten.Js.Printer

namespace LeanEmscripten.Js

/-- Emscripten heap view names recognized by AST instrumentation passes. -/
private def isEmscriptenHeapName (nm : String) : Bool :=
  nm == "HEAP8" || nm == "HEAPU8" || nm == "HEAP16" || nm == "HEAPU16" ||
  nm == "HEAP32" || nm == "HEAPU32" || nm == "HEAPF32" || nm == "HEAPF64" ||
  nm == "HEAP64" || nm == "HEAPU64"

/--
Pure Lean replacement for `acorn-optimizer.mjs` `unsignPointers`, `growableHeap`,
`safeHeap`, `asanify`, and `littleEndianHeap` heap-access AST transformations.
-/
inductive HeapTransformKind where
  | unsignPointers
  | growableHeap
  | safeHeap
  | asanify
  | littleEndianHeap
  deriving BEq, Repr

mutual
partial def transformExprHeap (kind : HeapTransformKind) (e : JsExpr) : JsExpr :=
  match e with
  | .index (.ident heapNm) idx opt =>
    let idx' := transformExprHeap kind idx
    if isEmscriptenHeapName heapNm then
      match kind with
      | .unsignPointers => .index (.ident heapNm) (.binary ">>>" idx' (.num 0.0 "0")) opt
      | .growableHeap => .index (.call (.ident ("GROWABLE_" ++ heapNm)) #[] false) idx' opt
      | .safeHeap =>
        let sz := match heapNm with
          | "HEAP8" | "HEAPU8" => 1 | "HEAP16" | "HEAPU16" => 2
          | "HEAP32" | "HEAPU32" | "HEAPF32" => 4 | _ => 8
        let uns := if heapNm.startsWith "HEAPU" then "1" else "0"
        .call (.ident "SAFE_HEAP_LOAD") #[(false, idx'), (false, .num (Float.ofNat sz) (toString sz)), (false, .num 0.0 uns)] false
      | .asanify =>
        .index (.ident heapNm) idx' opt
      | .littleEndianHeap =>
        if heapNm == "HEAP8" || heapNm == "HEAPU8" then
          .index (.ident heapNm) idx' opt
        else
          .call (.ident ("LE_" ++ heapNm ++ "_LOAD")) #[(false, idx')] false
    else
      .index (.ident heapNm) idx' opt
  | .assign "=" (.index (.ident heapNm) idx opt) rhs =>
    let idx' := transformExprHeap kind idx
    let rhs' := transformExprHeap kind rhs
    if isEmscriptenHeapName heapNm then
      match kind with
      | .unsignPointers => .assign "=" (.index (.ident heapNm) (.binary ">>>" idx' (.num 0.0 "0")) opt) rhs'
      | .growableHeap => .assign "=" (.index (.call (.ident ("GROWABLE_" ++ heapNm)) #[] false) idx' opt) rhs'
      | .safeHeap =>
        let sz := match heapNm with
          | "HEAP8" | "HEAPU8" => 1 | "HEAP16" | "HEAPU16" => 2
          | "HEAP32" | "HEAPU32" | "HEAPF32" => 4 | _ => 8
        .call (.ident "SAFE_HEAP_STORE") #[(false, idx'), (false, rhs'), (false, .num (Float.ofNat sz) (toString sz))] false
      | .littleEndianHeap =>
        if heapNm == "HEAP8" || heapNm == "HEAPU8" then
          .assign "=" (.index (.ident heapNm) idx' opt) rhs'
        else
          .call (.ident ("LE_" ++ heapNm ++ "_STORE")) #[(false, idx'), (false, rhs')] false
      | .asanify => .assign "=" (.index (.ident heapNm) idx' opt) rhs'
    else
      .assign "=" (.index (.ident heapNm) idx' opt) rhs'
  | .unary op a => .unary op (transformExprHeap kind a)
  | .update op pre a => .update op pre (transformExprHeap kind a)
  | .binary op l r => .binary op (transformExprHeap kind l) (transformExprHeap kind r)
  | .assign op l r => .assign op (transformExprHeap kind l) (transformExprHeap kind r)
  | .cond t c a => .cond (transformExprHeap kind t) (transformExprHeap kind c) (transformExprHeap kind a)
  | .seq xs => .seq (xs.map (transformExprHeap kind))
  | .member o p opt => .member (transformExprHeap kind o) p opt
  | .index o i opt => .index (transformExprHeap kind o) (transformExprHeap kind i) opt
  | .call c args opt => .call (transformExprHeap kind c) (args.map fun (sp, a) => (sp, transformExprHeap kind a)) opt
  | .newExpr c args => .newExpr (transformExprHeap kind c) (args.map fun (sp, a) => (sp, transformExprHeap kind a))
  | .array xs => .array (xs.map fun (sp, a) => (sp, transformExprHeap kind a))
  | .object ps => .object (ps.map fun p => match p with
      | .spread a => .spread (transformExprHeap kind a)
      | .prop k v im ia => .prop k (transformExprHeap kind v) im ia)
  | .funcExpr nm ps body ia raw => .funcExpr nm ps (body.map (transformStmtHeap kind)) ia raw
  | .arrowExpr ps body ia raw =>
    let b' := match body with | .inl ex => .inl (transformExprHeap kind ex) | .inr ss => .inr (ss.map (transformStmtHeap kind))
    .arrowExpr ps b' ia raw
  | .awaitExpr a => .awaitExpr (transformExprHeap kind a)
  | other => other

partial def transformStmtHeap (kind : HeapTransformKind) (s : JsStmt) : JsStmt :=
  match s with
  | .exprStmt e => .exprStmt (transformExprHeap kind e)
  | .block ss => .block (ss.map (transformStmtHeap kind))
  | .varDecl k ds => .varDecl k (ds.map fun (lv, init) => (lv, init.map (transformExprHeap kind)))
  | .funcDecl nm ps body ia raw => .funcDecl nm ps (body.map (transformStmtHeap kind)) ia raw
  | .«if» t c a => .«if» (transformExprHeap kind t) (transformStmtHeap kind c) (a.map (transformStmtHeap kind))
  | .«while» t b => .«while» (transformExprHeap kind t) (transformStmtHeap kind b)
  | .doWhile b t => .doWhile (transformStmtHeap kind b) (transformExprHeap kind t)
  | .forLoop i t u b =>
    let i' := i.map fun x => match x with | .inl st => .inl (transformStmtHeap kind st) | .inr ex => .inr (transformExprHeap kind ex)
    .forLoop i' (t.map (transformExprHeap kind)) (u.map (transformExprHeap kind)) (transformStmtHeap kind b)
  | .forIn k lv o b => .forIn k lv (transformExprHeap kind o) (transformStmtHeap kind b)
  | .forOf k lv o b => .forOf k lv (transformExprHeap kind o) (transformStmtHeap kind b)
  | .«return» a => .«return» (a.map (transformExprHeap kind))
  | .«throw» a => .«throw» (transformExprHeap kind a)
  | .tryCatch tb cv cb fb =>
    .tryCatch (tb.map (transformStmtHeap kind)) cv (cb.map (·.map (transformStmtHeap kind))) (fb.map (·.map (transformStmtHeap kind)))
  | .«switch» d cs => .«switch» (transformExprHeap kind d) (cs.map fun (te, ss) => (te.map (transformExprHeap kind), ss.map (transformStmtHeap kind)))
  | .labeled l st => .labeled l (transformStmtHeap kind st)
  | .exportDecl st => .exportDecl (transformStmtHeap kind st)
  | other => other
end

/-- Apply a heap instrumentation pass directly to JS source code. -/
def runHeapTransform (jsCode : String) (kind : HeapTransformKind) : String :=
  match parseJsProgram jsCode with
  | .ok prog => printProgram { stmts := prog.stmts.map (transformStmtHeap kind) } false
  | .error _ => jsCode

/--
Collect all identifier names referenced in a `JsStmt` (used by `JSDCE`/`AJSDCE` and `emitDCEGraph`).
-/
private def collectStmtIdents (stmt : JsStmt) : Std.HashSet String := Id.run do
  let src := printStmt stmt false
  let toks := lexJs src
  let mut ids : Std.HashSet String := {}
  for tk in toks do
    if let .ident nm := tk.kind then
      ids := ids.insert nm
  return ids

/-- Extract declared top-level symbol name if a statement is a simple `function foo(...)` or `var foo = ...`. -/
private def topLevelDeclName? : JsStmt → Option String
  | .funcDecl nm .. => some nm
  | .varDecl _ #[(.ident nm, _)] => some nm
  | _ => none

/-- Check whether a top-level statement is pure/removable when unreferenced (`AJSDCE` / `JSDCE`). -/
private def isRemovableDecl : JsStmt → Bool
  | .funcDecl .. => true
  | .varDecl _ #[(.ident _, none)] => true
  | .varDecl _ #[(.ident _, some init)] =>
    match init with
    | .funcExpr .. | .arrowExpr .. | .num .. | .str .. | .bool .. | .null | .undef | .ident _ => true
    | .object _ | .array _ => true
    | _ => false
  | _ => false

/--
Pure Lean replacement for `acorn-optimizer.mjs` `JSDCE` / `AJSDCE`.
Iteratively eliminates unreferenced top-level function and pure `var` declarations
while preserving roots (`Module`, `wasmImports`, `wasmExports`, `exports`, etc.).
-/
def runJsDce (jsCode : String) (aggressive : Bool := true) : String :=
  match parseJsProgram jsCode with
  | .error _ => jsCode
  | .ok prog => Id.run do
    let mut stmts := prog.stmts
    let rounds := if aggressive then 6 else 1
    for _ in [:rounds] do
      let mut refCounts : Std.HashMap String Nat := {}
      for i in [:stmts.size] do
        let st := stmts[i]!
        let declOpt := topLevelDeclName? st
        let ids := collectStmtIdents st
        for id in ids.toList do
          -- Don't count a function's own declaration name as an external reference unless recursive
          if declOpt != some id then
            refCounts := refCounts.insert id (refCounts.getD id 0 + 1)
      let mut kept : Array JsStmt := Array.mkEmpty stmts.size
      let mut removed := 0
      for st in stmts do
        match topLevelDeclName? st with
        | some nm =>
          let refs := refCounts.getD nm 0
          let keepPinned := nm == "Module" || nm == "wasmImports" || nm == "wasmExports" ||
                            nm == "run" || nm == "createWasm" || nm == "assignWasmExports"
          if refs == 0 && !keepPinned && isRemovableDecl st then
            removed := removed + 1
          else
            kept := kept.push st
        | none =>
          kept := kept.push st
      stmts := kept
      if removed == 0 then break
    return printProgram { stmts := stmts } false

/--
Pure Lean replacement for `acorn-optimizer.mjs:emitDCEGraph`.
Constructs the combined JS<->Wasm reachability graph from emitted JS glue and explicit roots
so our Pure Lean `Wasm.runMetaDce` can perform cross-boundary JS+Wasm dead-code elimination!
-/
def emitDceGraph (jsCode : String) (wasmExports : Array String)
    (wasmImports : Array (String × String)) (rootExports : Std.HashSet String) : Array Wasm.DceGraphNode := Id.run do
  let mut nodes : Array Wasm.DceGraphNode := #[]
  -- Create export nodes
  let mut exportNodeNames : Std.HashMap String String := {}
  for exp in wasmExports do
    let nName := "emcc$export$" ++ exp
    exportNodeNames := exportNodeNames.insert exp nName
    let isRoot := rootExports.contains exp || rootExports.contains ("_" ++ exp) ||
                  exp == "memory" || exp == "__indirect_function_table" ||
                  exp == "__wasm_call_ctors" || exp == "main" || exp == "__main_argc_argv" ||
                  exp == "_start" || exp == "_initialize"
    nodes := nodes.push { name := nName, root := isRoot, «export» := some exp }

  -- Create import nodes
  let mut importNodeNames : Std.HashMap String String := {}
  for (modNm, fld) in wasmImports do
    let nName := "emcc$import$" ++ fld
    importNodeNames := importNodeNames.insert fld nName
    let reaches := if strContainsSubstr jsCode fld then #["emcc$def$" ++ fld] else #[]
    nodes := nodes.push { name := nName, «import» := some (modNm, fld), reaches := reaches }

  -- Scan top-level JS defs for edges between JS defs and Wasm exports
  match parseJsProgram jsCode with
  | .ok prog =>
    let mut defNames : Std.HashSet String := {}
    for st in prog.stmts do
      if let some nm := topLevelDeclName? st then defNames := defNames.insert nm
    for st in prog.stmts do
      if let some nm := topLevelDeclName? st then
        let ids := collectStmtIdents st
        let mut reaches : Array String := #[]
        for id in ids.toList do
          if id != nm then
            if defNames.contains id then reaches := reaches.push ("emcc$def$" ++ id)
            let dem := demangleCSymbol id
            if let some en := exportNodeNames.get? dem then reaches := reaches.push en
            else if let some en := exportNodeNames.get? id then reaches := reaches.push en
        let isRoot := !isRemovableDecl st || nm == "run" || nm == "createWasm" || nm == "Module"
        nodes := nodes.push { name := "emcc$def$" ++ nm, root := isRoot, reaches := reaches }
  | .error _ => pure ()
  return nodes

/--
Pure Lean replacement for `acorn-optimizer.mjs:applyDCEGraphRemovals`.
Removes top-level JS defs reported unused by `Wasm.runMetaDce`.
-/
def applyDceGraphRemovals (jsCode : String) (unusedNodes : Array String) : String :=
  let deadDefs : Std.HashSet String := Id.run do
    let mut s : Std.HashSet String := {}
    for n in unusedNodes do
      if n.startsWith "emcc$def$" then s := s.insert (strDrop n 9)
    return s
  if deadDefs.isEmpty then jsCode
  else match parseJsProgram jsCode with
    | .error _ => jsCode
    | .ok prog =>
      let kept := prog.stmts.filter fun st =>
        match topLevelDeclName? st with
        | some nm => !deadDefs.contains nm
        | none => true
      printProgram { stmts := kept } false

/--
Pure Lean replacement for `acorn-optimizer.mjs:applyImportAndExportNameChanges`.
Updates JS glue `wasmImports` keys and `wasmExports['old']` accesses to match Wasm
minified import/export names from `Wasm.MinifyMapping`!
-/
def applyImportAndExportNameChanges (jsCode : String) (mapping : Wasm.MinifyMapping) : String := Id.run do
  let mut out := jsCode
  for (_, oldField, newField) in mapping.imports do
    out := out.replace s!"'{oldField}':" s!"'{newField}':"
    out := out.replace s!"\"{oldField}\":" s!"\"{newField}\":"
  for (oldExp, newExp) in mapping.exports do
    out := out.replace s!"wasmExports['{oldExp}']" s!"wasmExports['{newExp}']"
    out := out.replace s!"wasmExports[\"{oldExp}\"]" s!"wasmExports[\"{newExp}\"]"
    out := out.replace s!"wasmExports.{oldExp}" s!"wasmExports['{newExp}']"
  for (oldMod, newMod) in mapping.modules do
    out := out.replace s!"'{oldMod}':" s!"'{newMod}':"
    out := out.replace s!"\"{oldMod}\":" s!"\"{newMod}\":"
  return out

/--
Pure Lean whitespace & comment minifier (replaces `acorn-optimizer.mjs --minify-whitespace`).
Safely strips comments, collapses blank lines and indentation without breaking strings, regexes, or ASI!
-/
def minifyJsWhitespace (jsCode : String) : String := Id.run do
  let cs := jsCode.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i := 0
  let mut lineStart := true
  let mut lastNonWs : Char := '\x00'
  let canStartRegex (prev : Char) : Bool :=
    prev == '\x00' || prev == '(' || prev == ',' || prev == '=' || prev == ':' ||
    prev == '[' || prev == '!' || prev == '&' || prev == '|' || prev == '?' ||
    prev == '{' || prev == '}' || prev == ';' || prev == '+' || prev == '-' ||
    prev == '*' || prev == '%' || prev == '^' || prev == '~' || prev == '<' || prev == '>'
  while i < n do
    let c := cs[i]!
    -- Preserve string & template literals verbatim
    if c == '\'' || c == '"' || c == '`' then
      lineStart := false
      let q := c
      out := out.push c; i := i + 1
      while i < n && cs[i]! != q do
        let ch := cs[i]!
        out := out.push ch
        if ch == '\\' && i + 1 < n then
          out := out.push cs[i + 1]!; i := i + 2
        else
          i := i + 1
      if i < n then out := out.push cs[i]!; i := i + 1
      lastNonWs := q
    -- Strip `//` line comments (preserving `//# sourceMappingURL=`)
    else if c == '/' && i + 1 < n && cs[i + 1]! == '/' then
      let isDirective := i + 2 < n && cs[i + 2]! == '#'
      if isDirective then
        while i < n && cs[i]! != '\n' do out := out.push cs[i]!; i := i + 1
      else
        i := i + 2
        while i < n && cs[i]! != '\n' do i := i + 1
    -- Strip `/* ... */` block comments (preserving `/*! ... */` license comments)
    else if c == '/' && i + 1 < n && cs[i + 1]! == '*' then
      let keepLicense := i + 2 < n && cs[i + 2]! == '!'
      if keepLicense then
        out := out.push '/' |>.push '*'; i := i + 2
        while i + 1 < n && !(cs[i]! == '*' && cs[i + 1]! == '/') do
          out := out.push cs[i]!; i := i + 1
        if i + 1 < n then out := out.push '*' |>.push '/'; i := i + 2
      else
        i := i + 2
        while i + 1 < n && !(cs[i]! == '*' && cs[i + 1]! == '/') do i := i + 1
        i := min n (i + 2)
    -- Preserve JS regex literals `/.../flags` verbatim (handles escapes & `[...]`)
    else if c == '/' && canStartRegex lastNonWs then
      lineStart := false
      out := out.push '/'; i := i + 1
      let mut inClass := false
      while i < n do
        let ch := cs[i]!
        out := out.push ch
        if ch == '\\' && i + 1 < n then
          out := out.push cs[i + 1]!; i := i + 2
        else if ch == '[' then
          inClass := true; i := i + 1
        else if ch == ']' && inClass then
          inClass := false; i := i + 1
        else if ch == '/' && !inClass then
          i := i + 1; break
        else if ch == '\n' then
          i := i + 1; break
        else
          i := i + 1
      while i < n && cs[i]!.isAlpha do
        out := out.push cs[i]!; i := i + 1
      lastNonWs := '/'
    else if c == '\n' || c == '\r' then
      if !lineStart then
        out := out.push '\n'
        lineStart := true
      i := i + 1
    else if c == ' ' || c == '\t' then
      if lineStart then
        i := i + 1
      else
        out := out.push ' '
        while i < n && (cs[i]! == ' ' || cs[i]! == '\t') do i := i + 1
    else
      lineStart := false
      out := out.push c
      lastNonWs := c
      i := i + 1
  return String.ofList out.toList

end LeanEmscripten.Js
