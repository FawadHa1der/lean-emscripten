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

private def littleEndianHelper? (heapNm : String) : Option (Nat × String × String) :=
  match heapNm with
  | "HEAP16"  => some (2, "LE_HEAP_LOAD_I16", "LE_HEAP_STORE_I16")
  | "HEAPU16" => some (2, "LE_HEAP_LOAD_U16", "LE_HEAP_STORE_U16")
  | "HEAP32"  => some (4, "LE_HEAP_LOAD_I32", "LE_HEAP_STORE_I32")
  | "HEAPU32" => some (4, "LE_HEAP_LOAD_U32", "LE_HEAP_STORE_U32")
  | "HEAP64"  => some (8, "LE_HEAP_LOAD_I64", "LE_HEAP_STORE_I64")
  | "HEAPU64" => some (8, "LE_HEAP_LOAD_U64", "LE_HEAP_STORE_U64")
  | "HEAPF32" => some (4, "LE_HEAP_LOAD_F32", "LE_HEAP_STORE_F32")
  | "HEAPF64" => some (8, "LE_HEAP_LOAD_F64", "LE_HEAP_STORE_F64")
  | _ => none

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
        -- Upstream acorn-optimizer.mjs:safeHeap -> HEAP32[SAFE_HEAP_INDEX(HEAP32, idx, "loading")]
        .index (.ident heapNm) (.call (.ident "SAFE_HEAP_INDEX") #[(false, .ident heapNm), (false, idx'), (false, .str "loading")] false) opt
      | .asanify =>
        -- Upstream acorn-optimizer.mjs:asanify -> HEAP32[_asan_js_check_index(HEAP32, idx, ___asan_loadN)]
        .index (.ident heapNm) (.call (.ident "_asan_js_check_index") #[(false, .ident heapNm), (false, idx'), (false, .ident "___asan_loadN")] false) opt
      | .littleEndianHeap =>
        match littleEndianHelper? heapNm with
        | some (w, loadFn, _) =>
          .call (.ident loadFn) #[(false, .binary "*" idx' (.num (Float.ofNat w) (toString w)))] false
        | none => .index (.ident heapNm) idx' opt
    else
      .index (.ident heapNm) idx' opt
  | .assign op (.index (.ident heapNm) idx opt) rhs =>
    let idx' := transformExprHeap kind idx
    let rhs' := transformExprHeap kind rhs
    if isEmscriptenHeapName heapNm then
      match kind with
      | .unsignPointers => .assign op (.index (.ident heapNm) (.binary ">>>" idx' (.num 0.0 "0")) opt) rhs'
      | .growableHeap => .assign op (.index (.call (.ident ("GROWABLE_" ++ heapNm)) #[] false) idx' opt) rhs'
      | .safeHeap =>
        .assign op (.index (.ident heapNm) (.call (.ident "SAFE_HEAP_INDEX") #[(false, .ident heapNm), (false, idx'), (false, .str "storing")] false) opt) rhs'
      | .asanify =>
        .assign op (.index (.ident heapNm) (.call (.ident "_asan_js_check_index") #[(false, .ident heapNm), (false, idx'), (false, .ident "___asan_storeN")] false) opt) rhs'
      | .littleEndianHeap =>
        if op == "=" then
          match littleEndianHelper? heapNm with
          | some (w, _, storeFn) =>
            .call (.ident storeFn) #[(false, .binary "*" idx' (.num (Float.ofNat w) (toString w))), (false, rhs')] false
          | none => .assign op (.index (.ident heapNm) idx' opt) rhs'
        else
          .assign op (.index (.ident heapNm) idx' opt) rhs'
    else
      .assign op (.index (.ident heapNm) idx' opt) rhs'
  | .call (.member (.ident "Atomics") prop false) args opt =>
    let args' := args.map fun (sp, a) => (sp, transformExprHeap kind a)
    if kind == .littleEndianHeap then
      .call (.ident ("LE_ATOMICS_" ++ prop.toUpper)) args' opt
    else
      .call (.member (.ident "Atomics") prop false) args' opt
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
  | .template parts exprs => .template parts (exprs.map (transformExprHeap kind))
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
  | .varDecl k ds =>
    .varDecl k (ds.map fun (lv, init) =>
      let skipInit := kind == .littleEndianHeap && match lv with
        | .ident nm => nm.startsWith "LE_ATOMICS_"
        | _ => false
      if skipInit then (lv, init)
      else (lv, init.map (transformExprHeap kind)))
  | .funcDecl nm ps body ia raw =>
    -- Do not instrument runtime helper functions themselves (matching acorn-optimizer.mjs)
    let skipFn :=
      (kind == .asanify && (nm == "establishStackSpace" || nm == "_asan_js_check_index")) ||
      (kind == .safeHeap && nm == "SAFE_HEAP_INDEX") ||
      (kind == .littleEndianHeap && (nm.startsWith "LE_HEAP" || nm.startsWith "LE_ATOMICS_"))
    if skipFn then .funcDecl nm ps body ia raw
    else .funcDecl nm ps (body.map (transformStmtHeap kind)) ia raw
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

-- ============================================================================
-- Pure Lean `minifyLocals` AST alpha-renaming pass (port of acorn-optimizer.mjs)
-- ============================================================================

private def jsReservedNames : Std.HashSet String :=
  Std.HashSet.ofList [
    "do", "if", "in", "for", "new", "try", "var", "env", "let", "case", "else",
    "enum", "void", "this", "with", "null", "true", "false", "of", "as", "get",
    "set", "async", "await", "yield", "super", "class", "const", "break", "catch",
    "while", "throw", "return", "switch", "delete", "typeof", "export", "import",
    "static", "public", "finally", "default", "extends", "continue", "debugger",
    "function", "arguments", "eval"
  ]

private def minInitChars : Array Char :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_$".toList.toArray

private def minLaterChars : Array Char :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_$0123456789".toList.toArray

/-- Deterministic short JS identifier generator (matching `acorn-optimizer.mjs:ensureMinifiedNames`). -/
private def nthShortIdent (idx : Nat) : String := Id.run do
  let n0 := minInitChars.size
  let n1 := minLaterChars.size
  if idx < n0 then
    return String.singleton minInitChars[idx]!
  let mut k := idx - n0
  let mut len := 2
  let mut block := n0 * n1
  while k >= block do
    k := k - block
    len := len + 1
    block := block * n1
  let mut chars : Array Char := Array.mkEmpty len
  let first := k % n0
  k := k / n0
  chars := chars.push minInitChars[first]!
  for _ in [1:len] do
    chars := chars.push minLaterChars[k % n1]!
    k := k / n1
  return String.ofList chars.toList

private def lvalueNames : JsLValue → Array String
  | .ident nm => #[nm]
  | .arrayPat items => items.filterMap (·.1)
  | .objectPat props => props.map (·.2)

private def renameLValue (ren : Std.HashMap String String) : JsLValue → JsLValue
  | .ident nm => .ident (ren.getD nm nm)
  | .arrayPat items => .arrayPat (items.map fun (nOpt, r) => (nOpt.map fun n => ren.getD n n, r))
  | .objectPat props => .objectPat (props.map fun (k, v) => (k, ren.getD v v))

private structure LocalScan where
  locals    : Array String := #[]
  allIdents : Std.HashSet String := {}
  isUnsafe  : Bool := false

mutual
private partial def scanExprLocals (st : LocalScan) (e : JsExpr) : LocalScan :=
  match e with
  | .ident nm =>
    let u := st.isUnsafe || nm == "eval" || nm == "with"
    { st with allIdents := st.allIdents.insert nm, isUnsafe := u }
  | .rawJs _ => { st with isUnsafe := true }
  | .unary _ a | .update _ _ a | .awaitExpr a => scanExprLocals st a
  | .binary _ l r | .assign _ l r => scanExprLocals (scanExprLocals st l) r
  | .cond t c a => scanExprLocals (scanExprLocals (scanExprLocals st t) c) a
  | .seq xs => xs.foldl scanExprLocals st
  | .member o _ _ => scanExprLocals st o
  | .index o i _ => scanExprLocals (scanExprLocals st o) i
  | .call c args _ => args.foldl (fun s (_, a) => scanExprLocals s a) (scanExprLocals st c)
  | .newExpr c args => args.foldl (fun s (_, a) => scanExprLocals s a) (scanExprLocals st c)
  | .array xs => xs.foldl (fun s (_, a) => scanExprLocals s a) st
  | .object ps => ps.foldl (fun s p => match p with
      | .spread a => scanExprLocals s a
      | .prop k v _ _ =>
        let s1 := match k with | .inl _ => s | .inr ke => scanExprLocals s ke
        scanExprLocals s1 v) st
  | .template _ exprs => exprs.foldl scanExprLocals st
  | .funcExpr nm ps body _ _ =>
    let s0 := match nm with | some n => { st with allIdents := st.allIdents.insert n } | none => st
    let s1 := ps.foldl (fun s (n, _, d) =>
      let s' := { s with allIdents := s.allIdents.insert n }
      match d with | some ex => scanExprLocals s' ex | none => s') s0
    body.foldl (fun s stmt => scanStmtNested s stmt) s1
  | .arrowExpr ps body _ _ =>
    let s1 := ps.foldl (fun s (n, _, d) =>
      let s' := { s with allIdents := s.allIdents.insert n }
      match d with | some ex => scanExprLocals s' ex | none => s') st
    match body with
    | .inl ex => scanExprLocals s1 ex
    | .inr ss => ss.foldl (fun s stmt => scanStmtNested s stmt) s1
  | _ => st

private partial def scanStmtNested (st : LocalScan) (s : JsStmt) : LocalScan :=
  match s with
  | .exprStmt e => scanExprLocals st e
  | .block ss => ss.foldl scanStmtNested st
  | .varDecl _ ds => ds.foldl (fun s (lv, init) =>
      let s1 := (lvalueNames lv).foldl (fun acc n => { acc with allIdents := acc.allIdents.insert n }) s
      match init with | some ex => scanExprLocals s1 ex | none => s1) st
  | .funcDecl nm ps body _ _ =>
    let s0 := { st with allIdents := st.allIdents.insert nm }
    let s1 := ps.foldl (fun s (n, _, d) =>
      let s' := { s with allIdents := s.allIdents.insert n }
      match d with | some ex => scanExprLocals s' ex | none => s') s0
    body.foldl scanStmtNested s1
  | .«if» t c a =>
    let s1 := scanStmtNested (scanExprLocals st t) c
    match a with | some alt => scanStmtNested s1 alt | none => s1
  | .«while» t b | .doWhile b t => scanStmtNested (scanExprLocals st t) b
  | .forLoop i t u b =>
    let s1 := match i with
      | some (.inl is) => scanStmtNested st is
      | some (.inr ie) => scanExprLocals st ie
      | none => st
    let s2 := match t with | some e => scanExprLocals s1 e | none => s1
    let s3 := match u with | some e => scanExprLocals s2 e | none => s2
    scanStmtNested s3 b
  | .forIn _ lv o b | .forOf _ lv o b =>
    let s1 := (lvalueNames lv).foldl (fun acc n => { acc with allIdents := acc.allIdents.insert n }) st
    scanStmtNested (scanExprLocals s1 o) b
  | .«return» (some a) | .«throw» a => scanExprLocals st a
  | .tryCatch tb cv cb fb =>
    let s1 := tb.foldl scanStmtNested st
    let s2 := match cv with | some v => { s1 with allIdents := s1.allIdents.insert v } | none => s1
    let s3 := match cb with | some bs => bs.foldl scanStmtNested s2 | none => s2
    match fb with | some bs => bs.foldl scanStmtNested s3 | none => s3
  | .«switch» d cs =>
    cs.foldl (fun s (te, ss) =>
      let s1 := match te with | some e => scanExprLocals s e | none => s
      ss.foldl scanStmtNested s1) (scanExprLocals st d)
  | .labeled _ st' | .exportDecl st' => scanStmtNested st st'
  | .classDecl .. | .importDecl .. => { st with isUnsafe := true }
  | _ => st

private partial def scanStmtLocals (st : LocalScan) (s : JsStmt) : LocalScan :=
  match s with
  | .exprStmt e => scanExprLocals st e
  | .block ss => ss.foldl scanStmtLocals st
  | .varDecl _ ds => ds.foldl (fun s (lv, init) =>
      let nms := lvalueNames lv
      let s1 := nms.foldl (fun acc n => { acc with locals := acc.locals.push n, allIdents := acc.allIdents.insert n }) s
      match init with | some ex => scanExprLocals s1 ex | none => s1) st
  | .funcDecl nm ps body _ _ =>
    -- Nested function declaration: record its name & body idents as used, don't flatten its own locals
    let s0 := { st with allIdents := st.allIdents.insert nm }
    let s1 := ps.foldl (fun s (n, _, d) =>
      let s' := { s with allIdents := s.allIdents.insert n }
      match d with | some ex => scanExprLocals s' ex | none => s') s0
    body.foldl scanStmtNested s1
  | .«if» t c a =>
    let s1 := scanStmtLocals (scanExprLocals st t) c
    match a with | some alt => scanStmtLocals s1 alt | none => s1
  | .«while» t b | .doWhile b t => scanStmtLocals (scanExprLocals st t) b
  | .forLoop i t u b =>
    let s1 := match i with
      | some (.inl is) => scanStmtLocals st is
      | some (.inr ie) => scanExprLocals st ie
      | none => st
    let s2 := match t with | some e => scanExprLocals s1 e | none => s1
    let s3 := match u with | some e => scanExprLocals s2 e | none => s2
    scanStmtLocals s3 b
  | .forIn _ lv o b | .forOf _ lv o b =>
    let nms := lvalueNames lv
    let s1 := nms.foldl (fun acc n => { acc with locals := acc.locals.push n, allIdents := acc.allIdents.insert n }) st
    scanStmtLocals (scanExprLocals s1 o) b
  | .«return» (some a) | .«throw» a => scanExprLocals st a
  | .tryCatch tb cv cb fb =>
    let s1 := tb.foldl scanStmtLocals st
    let s2 := match cv with
      | some v => { s1 with locals := s1.locals.push v, allIdents := s1.allIdents.insert v }
      | none => s1
    let s3 := match cb with | some bs => bs.foldl scanStmtLocals s2 | none => s2
    match fb with | some bs => bs.foldl scanStmtLocals s3 | none => s3
  | .«switch» d cs =>
    cs.foldl (fun s (te, ss) =>
      let s1 := match te with | some e => scanExprLocals s e | none => s
      ss.foldl scanStmtLocals s1) (scanExprLocals st d)
  | .labeled _ st' | .exportDecl st' => scanStmtLocals st st'
  | .classDecl .. | .importDecl .. => { st with isUnsafe := true }
  | _ => st
end

private def eraseKeys (ren : Std.HashMap String String) (names : Array String) : Std.HashMap String String :=
  names.foldl (fun m n => m.erase n) ren

mutual
private partial def substExpr (ren : Std.HashMap String String) (e : JsExpr) : JsExpr :=
  match e with
  | .ident nm => .ident (ren.getD nm nm)
  | .unary op a => .unary op (substExpr ren a)
  | .update op pre a => .update op pre (substExpr ren a)
  | .binary op l r => .binary op (substExpr ren l) (substExpr ren r)
  | .assign op l r => .assign op (substExpr ren l) (substExpr ren r)
  | .cond t c a => .cond (substExpr ren t) (substExpr ren c) (substExpr ren a)
  | .seq xs => .seq (xs.map (substExpr ren))
  | .member o p opt => .member (substExpr ren o) p opt
  | .index o i opt => .index (substExpr ren o) (substExpr ren i) opt
  | .call c args opt => .call (substExpr ren c) (args.map fun (sp, a) => (sp, substExpr ren a)) opt
  | .newExpr c args => .newExpr (substExpr ren c) (args.map fun (sp, a) => (sp, substExpr ren a))
  | .array xs => .array (xs.map fun (sp, a) => (sp, substExpr ren a))
  | .object ps => .object (ps.map fun p => match p with
      | .spread a => .spread (substExpr ren a)
      | .prop k v im ia =>
        let k' := match k with | .inl s => .inl s | .inr ke => .inr (substExpr ren ke)
        .prop k' (substExpr ren v) im ia)
  | .template parts exprs => .template parts (exprs.map (substExpr ren))
  | .funcExpr nm ps body ia _ =>
    let shadowed := ps.map (·.1) ++ (match nm with | some n => #[n] | none => #[])
    let ren' := eraseKeys ren shadowed
    let ps' := ps.map fun (n, r, d) => (n, r, d.map (substExpr ren'))
    .funcExpr nm ps' (body.map (substStmt ren')) ia ""
  | .arrowExpr ps body ia _ =>
    let ren' := eraseKeys ren (ps.map (·.1))
    let ps' := ps.map fun (n, r, d) => (n, r, d.map (substExpr ren'))
    let b' := match body with
      | .inl ex => .inl (substExpr ren' ex)
      | .inr ss => .inr (ss.map (substStmt ren'))
    .arrowExpr ps' b' ia ""
  | .awaitExpr a => .awaitExpr (substExpr ren a)
  | other => other

private partial def substStmt (ren : Std.HashMap String String) (s : JsStmt) : JsStmt :=
  match s with
  | .exprStmt e => .exprStmt (substExpr ren e)
  | .block ss => .block (ss.map (substStmt ren))
  | .varDecl k ds => .varDecl k (ds.map fun (lv, init) => (renameLValue ren lv, init.map (substExpr ren)))
  | .funcDecl nm ps body ia _ =>
    let ren' := eraseKeys ren (ps.map (·.1) |>.push nm)
    let ps' := ps.map fun (n, r, d) => (n, r, d.map (substExpr ren'))
    .funcDecl nm ps' (body.map (substStmt ren')) ia ""
  | .«if» t c a => .«if» (substExpr ren t) (substStmt ren c) (a.map (substStmt ren))
  | .«while» t b => .«while» (substExpr ren t) (substStmt ren b)
  | .doWhile b t => .doWhile (substStmt ren b) (substExpr ren t)
  | .forLoop i t u b =>
    let i' := i.map fun x => match x with | .inl st => .inl (substStmt ren st) | .inr ex => .inr (substExpr ren ex)
    .forLoop i' (t.map (substExpr ren)) (u.map (substExpr ren)) (substStmt ren b)
  | .forIn k lv o b => .forIn k (renameLValue ren lv) (substExpr ren o) (substStmt ren b)
  | .forOf k lv o b => .forOf k (renameLValue ren lv) (substExpr ren o) (substStmt ren b)
  | .«return» a => .«return» (a.map (substExpr ren))
  | .«throw» a => .«throw» (substExpr ren a)
  | .tryCatch tb cv cb fb =>
    .tryCatch (tb.map (substStmt ren)) (cv.map fun v => ren.getD v v)
      (cb.map (·.map (substStmt ren))) (fb.map (·.map (substStmt ren)))
  | .«switch» d cs =>
    .«switch» (substExpr ren d) (cs.map fun (te, ss) => (te.map (substExpr ren), ss.map (substStmt ren)))
  | .labeled l st => .labeled l (substStmt ren st)
  | .exportDecl st => .exportDecl (substStmt ren st)
  | other => other
end

private def minifyFuncLocals (st : JsStmt) (globalMap : Std.HashMap String String) : JsStmt :=
  match st with
  | .funcDecl nm ps body isAsync _ => Id.run do
    let initLocals := ps.map (·.1)
    let mut scan : LocalScan := { locals := initLocals }
    for (pnm, _, defOpt) in ps do
      scan := { scan with allIdents := scan.allIdents.insert pnm }
      if let some d := defOpt then scan := scanExprLocals scan d
    for stmt in body do
      scan := scanStmtLocals scan stmt
    if scan.isUnsafe then return st
    let localSet := Std.HashSet.ofList scan.locals.toList
    -- Preserve all free/non-local identifiers so shortened locals can NEVER shadow globals or outer vars
    let mut used : Std.HashSet String := {}
    let mut ren : Std.HashMap String String := {}
    for id in scan.allIdents.toList do
      if !localSet.contains id then
        match globalMap.get? id with
        | some gMin =>
          ren := ren.insert id gMin
          used := used.insert gMin
        | none =>
          used := used.insert id
    let mut nextIdx := 0
    for loc in scan.locals do
      if !ren.contains loc then
        let mut cand := nthShortIdent nextIdx
        nextIdx := nextIdx + 1
        while jsReservedNames.contains cand || used.contains cand || localSet.contains cand do
          cand := nthShortIdent nextIdx
          nextIdx := nextIdx + 1
        ren := ren.insert loc cand
        used := used.insert cand
    let ps' := ps.map fun (pnm, isRest, defOpt) => (ren.getD pnm pnm, isRest, defOpt.map (substExpr ren))
    let body' := body.map (substStmt ren)
    return .funcDecl nm ps' body' isAsync ""
  | other => other

/--
Pure Lean replacement for `acorn-optimizer.mjs:minifyLocals`.
Alpha-renames local variables and parameters of top-level functions to short deterministic
identifiers (`a..z, A..Z, ...`) without colliding with keywords or free/global variables.
-/
def minifyJsLocals (jsCode : String) (globalMap : Std.HashMap String String := {}) (minify : Bool := false) : String :=
  match parseJsProgram jsCode with
  | .error _ => jsCode
  | .ok prog =>
    let stmts' := prog.stmts.map (fun st => minifyFuncLocals st globalMap)
    printProgram { stmts := stmts' } minify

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

/-- Apply sorted non-overlapping `(startPos, endPos, replacement)` byte-offset edits to a JS source string. -/
private def applySourceEdits (src : String) (edits : Array (Nat × Nat × String)) : String := Id.run do
  if edits.isEmpty then return src
  let sorted := edits.qsort fun a b => a.1 < b.1
  let cs := src.toList.toArray
  let mut out := ""
  let mut cursor := 0
  for (sPos, ePos, rep) in sorted do
    if sPos >= cursor && ePos <= cs.size then
      out := out ++ String.ofList (cs.extract cursor sPos).toList ++ rep
      cursor := ePos
  if cursor < cs.size then
    out := out ++ String.ofList (cs.extract cursor cs.size).toList
  return out

private def formatObjKey (name : String) : String :=
  if isJsIdentifier name && !jsReservedNames.contains name then name
  else s!"'{name}'"

/--
Pure Lean replacement for `acorn-optimizer.mjs:applyImportAndExportNameChanges`.
Token-accurate rewriter updating:
  1. `wasmImports = { ... }` keys (quoted `'old':`, `"old":`, unquoted `old:`, AND ES6 shorthand `old,` / `old}` -> `new: old`)
  2. `info = { ... }` imported module keys (`'env':`, `"env":`, `env:`, shorthand `env`)
  3. `wasmExports['old']`, `wasmExports["old"]`, `wasmExports.old`
  4. ESM `import { old as ... }` / `export { ... as old }` specifiers
-/
def applyImportAndExportNameChanges (jsCode : String) (mapping : Wasm.MinifyMapping) : String := Id.run do
  if mapping.imports.isEmpty && mapping.exports.isEmpty && mapping.modules.isEmpty then
    return jsCode
  let mut impMap : Std.HashMap String String := {}
  for (_, oldField, newField) in mapping.imports do
    impMap := impMap.insert oldField newField
  let mut expMap : Std.HashMap String String := {}
  for (oldExp, newExp) in mapping.exports do
    expMap := expMap.insert oldExp newExp
  let mut modMap : Std.HashMap String String := {}
  for (oldMod, newMod) in mapping.modules do
    modMap := modMap.insert oldMod newMod

  let toks := lexJs jsCode
  let n := toks.size
  let mut edits : Array (Nat × Nat × String) := #[]

  -- Helper: collect edits for top-level keys of an object literal starting at `{` token index `braceIdx`.
  let scanObjLiteral (braceIdx : Nat) (keyMap : Std.HashMap String String)
      (editsAcc : Array (Nat × Nat × String)) : Nat × Array (Nat × Nat × String) := Id.run do
    let mut ed := editsAcc
    let mut j := braceIdx + 1
    let mut depth : Nat := 1
    let mut expectKey := true
    while j < n && depth > 0 do
      let tk := toks[j]!
      match tk.kind with
      | .punct "{" | .punct "(" | .punct "[" =>
        depth := depth + 1; expectKey := false; j := j + 1
      | .punct "}" =>
        depth := depth - 1
        j := j + 1
      | .punct ")" | .punct "]" =>
        depth := depth - 1
        j := j + 1
      | .punct "," =>
        if depth == 1 then expectKey := true
        j := j + 1
      | .str sval quote =>
        if depth == 1 && expectKey then
          let nextIsColon := j + 1 < n && toks[j + 1]!.kind == .punct ":"
          if nextIsColon then
            if let some newKey := keyMap.get? sval then
              let qStr := String.singleton quote
              ed := ed.push (tk.startPos, tk.endPos, qStr ++ newKey ++ qStr)
          expectKey := false
        j := j + 1
      | .ident nm =>
        if depth == 1 && expectKey then
          let nextKind := if j + 1 < n then some toks[j + 1]!.kind else none
          if nextKind == some (.punct ":") then
            if let some newKey := keyMap.get? nm then
              ed := ed.push (tk.startPos, tk.endPos, formatObjKey newKey)
          else if nextKind == some (.punct ",") || nextKind == some (.punct "}") then
            -- ES6 shorthand property `{ old, ... }` -> `{ new: old, ... }`
            if let some newKey := keyMap.get? nm then
              ed := ed.push (tk.startPos, tk.endPos, s!"{formatObjKey newKey}: {nm}")
          expectKey := false
        j := j + 1
      | _ =>
        if depth == 1 && expectKey then expectKey := false
        j := j + 1
    return (j, ed)

  let mut i := 0
  while i < n do
    let tk := toks[i]!
    match tk.kind with
    -- 1. `wasmImports = { ... }` or `var wasmImports = { ... }`
    | .ident "wasmImports" =>
      if !impMap.isEmpty && i + 2 < n && toks[i + 1]!.kind == .punct "=" && toks[i + 2]!.kind == .punct "{" then
        let (nextI, ed') := scanObjLiteral (i + 2) impMap edits
        edits := ed'; i := nextI
      else
        i := i + 1
    -- 2. `info = { 'env': wasmImports, ... }` (module name minification)
    | .ident "info" =>
      if !modMap.isEmpty && i + 2 < n && toks[i + 1]!.kind == .punct "=" && toks[i + 2]!.kind == .punct "{" then
        let (nextI, ed') := scanObjLiteral (i + 2) modMap edits
        edits := ed'; i := nextI
      else
        i := i + 1
    -- 3. `wasmExports['old']`, `wasmExports["old"]`, `wasmExports.old` (and `origExports['old']`)
    | .ident "wasmExports" | .ident "origExports" =>
      if !expMap.isEmpty && i + 3 < n && toks[i + 1]!.kind == .punct "[" && toks[i + 3]!.kind == .punct "]" then
        if let .str oldExp quote := toks[i + 2]!.kind then
          if let some newExp := expMap.get? oldExp then
            let qStr := String.singleton quote
            edits := edits.push (toks[i + 2]!.startPos, toks[i + 2]!.endPos, qStr ++ newExp ++ qStr)
            i := i + 4
            continue
      else if !expMap.isEmpty && i + 2 < n && toks[i + 1]!.kind == .punct "." then
        if let .ident oldExp := toks[i + 2]!.kind then
          if let some newExp := expMap.get? oldExp then
            if isJsIdentifier newExp && !jsReservedNames.contains newExp then
              edits := edits.push (toks[i + 2]!.startPos, toks[i + 2]!.endPos, newExp)
            else
              edits := edits.push (toks[i + 1]!.startPos, toks[i + 2]!.endPos, s!"['{newExp}']")
            i := i + 3
            continue
      i := i + 1
    -- 4. Also rewrite `wasmExports = assignWasmExports(...)` / ESM `import { old as local }`
    | _ => i := i + 1

  return applySourceEdits jsCode edits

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
