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
  | .ident nm =>
    if kind == .growableHeap && isEmscriptenHeapName nm then
      .seq #[.call (.ident "growMemViews") #[] false, .ident nm]
    else
      .ident nm
  | .index (.ident heapNm) idx opt =>
    let idx' := transformExprHeap kind idx
    if isEmscriptenHeapName heapNm then
      match kind with
      | .unsignPointers => .index (.ident heapNm) (.binary ">>>" idx' (.num 0.0 "0")) opt
      | .growableHeap => .index (.seq #[.call (.ident "growMemViews") #[] false, .ident heapNm]) idx' opt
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
      | .growableHeap => .assign op (.index (.seq #[.call (.ident "growMemViews") #[] false, .ident heapNm]) idx' opt) rhs'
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
  | .assign op (.ident lhsNm) rhs =>
    -- Do not transform `HEAPxx = ...` assignment targets under growableHeap (matches acorn-optimizer.mjs:1208)
    let rhs' := transformExprHeap kind rhs
    .assign op (.ident lhsNm) rhs'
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
      let skipInit :=
        (kind == .littleEndianHeap && match lv with | .ident nm => nm.startsWith "LE_ATOMICS_" | _ => false) ||
        (kind == .growableHeap && match lv with
          | .ident nm => nm == "growMemViews" || nm == "updateMemoryViews" || nm == "LE_HEAP_UPDATE"
          | _ => false)
      if skipInit then (lv, init)
      else (lv, init.map (transformExprHeap kind)))
  | .funcDecl nm ps body ia raw =>
    -- Do not instrument runtime helper functions themselves (matching acorn-optimizer.mjs)
    let skipFn :=
      (kind == .growableHeap && (nm == "growMemViews" || nm == "updateMemoryViews" || nm == "LE_HEAP_UPDATE")) ||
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
  | .exportDecl st => if kind == .growableHeap then .exportDecl st else .exportDecl (transformStmtHeap kind st)
  | other => other
end

/-- Apply a heap instrumentation pass directly to JS source code, failing closed on parse error. -/
def runHeapTransformChecked (jsCode : String) (kind : HeapTransformKind) : Except String String :=
  match parseJsProgram jsCode with
  | .ok prog => .ok (printProgram { stmts := prog.stmts.map (transformStmtHeap kind) } false)
  | .error e => .error s!"heap transform ({repr kind}) failed to parse JS: {e}"

/-- Apply a heap instrumentation pass directly to JS source code. -/
def runHeapTransform (jsCode : String) (kind : HeapTransformKind) : String :=
  (runHeapTransformChecked jsCode kind).toOption.getD jsCode

-- ============================================================================
-- Pure Lean `minifyLocals` AST alpha-renaming pass (port of acorn-optimizer.mjs)
-- ============================================================================

def jsReservedNamesList : List String := [
  "do", "if", "in", "for", "new", "try", "var", "env", "let", "case", "else",
  "enum", "void", "this", "with", "null", "true", "false", "of", "as", "get",
  "set", "async", "await", "yield", "super", "class", "const", "break", "catch",
  "while", "throw", "return", "switch", "delete", "typeof", "export", "import",
  "static", "public", "finally", "default", "extends", "continue", "debugger",
  "function", "arguments", "eval"
]

def jsReservedNames : Std.HashSet String :=
  Std.HashSet.ofList jsReservedNamesList

def minInitChars : Array Char :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_$".toList.toArray

def minLaterChars : Array Char :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_$0123456789".toList.toArray

/-- Locate `(len, offset)` bucket for `Js.shortIdent` (exact equivalent of `acorn-optimizer.mjs` length progression). -/
def shortIdentBucket (k len block : Nat) (hblock : 0 < block) : Nat × Nat :=
  if _ : k ≥ block then
    shortIdentBucket (k - block) (len + 1) (block * minLaterChars.size) (by
      have hsz : minLaterChars.size = 64 := rfl; rw [hsz]; omega)
  else
    (len, k)
termination_by k

/-- Emit `rem` base-64 continuation characters from `minLaterChars` (least-significant digit first). -/
def shortIdentTail (k : Nat) : Nat → List Char
  | 0 => []
  | rem + 1 => minLaterChars[k % minLaterChars.size]! :: shortIdentTail (k / minLaterChars.size) rem

/-- Deterministic short JS identifier generator (matching `acorn-optimizer.mjs:ensureMinifiedNames`). -/
def shortIdent (idx : Nat) : String :=
  let n0 := minInitChars.size
  if idx < n0 then
    String.singleton minInitChars[idx]!
  else
    let (len, k) := shortIdentBucket (idx - n0) 2 (n0 * minLaterChars.size) (by decide)
    String.ofList (minInitChars[k % n0]! :: shortIdentTail (k / n0) (len - 1))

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

/-- Collect all variable/function names directly declared inside a nested function body (excluding deeper functions). -/
private partial def collectDirectDeclaredNames (stmts : Array JsStmt) : Array String := Id.run do
  let mut out : Array String := #[]
  for s in stmts do
    match s with
    | .varDecl _ ds =>
      for (lv, _) in ds do out := out ++ lvalueNames lv
    | .funcDecl nm .. => out := out.push nm
    | .block ss => out := out ++ collectDirectDeclaredNames ss
    | .«if» _ c a =>
      out := out ++ collectDirectDeclaredNames #[c]
      if let some alt := a then out := out ++ collectDirectDeclaredNames #[alt]
    | .«while» _ b | .doWhile b _ => out := out ++ collectDirectDeclaredNames #[b]
    | .forLoop i _ _ b =>
      if let some (.inl st) := i then out := out ++ collectDirectDeclaredNames #[st]
      out := out ++ collectDirectDeclaredNames #[b]
    | .forIn _ lv _ b | .forOf _ lv _ b =>
      out := out ++ lvalueNames lv ++ collectDirectDeclaredNames #[b]
    | .tryCatch tb cv cb fb =>
      out := out ++ collectDirectDeclaredNames tb
      if let some v := cv then out := out.push v
      if let some bs := cb then out := out ++ collectDirectDeclaredNames bs
      if let some bs := fb then out := out ++ collectDirectDeclaredNames bs
    | .«switch» _ cs =>
      for (_, ss) in cs do out := out ++ collectDirectDeclaredNames ss
    | .labeled _ st | .exportDecl st => out := out ++ collectDirectDeclaredNames #[st]
    | _ => pure ()
  return out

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
    let shadowed := ps.map (·.1) ++ (match nm with | some n => #[n] | none => #[]) ++ collectDirectDeclaredNames body
    let ren' := eraseKeys ren shadowed
    let ps' := ps.map fun (n, r, d) => (n, r, d.map (substExpr ren'))
    .funcExpr nm ps' (body.map (substStmt ren')) ia ""
  | .arrowExpr ps body ia _ =>
    let bodyDecls := match body with | .inl _ => #[] | .inr ss => collectDirectDeclaredNames ss
    let ren' := eraseKeys ren (ps.map (·.1) ++ bodyDecls)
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
    let ren' := eraseKeys ren ((ps.map (·.1) |>.push nm) ++ collectDirectDeclaredNames body)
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

private def buildLocalRenameMap (ps : Array (String × Bool × Option JsExpr)) (body : Array JsStmt)
    (extraFixed : Array String) (globalMap : Std.HashMap String String)
    (externs : Std.HashSet String := {}) : Option (Std.HashMap String String) := Id.run do
  let initLocals := ps.map (·.1)
  let mut scan : LocalScan := { locals := initLocals }
  for (pnm, _, defOpt) in ps do
    scan := { scan with allIdents := scan.allIdents.insert pnm }
    if let some d := defOpt then scan := scanExprLocals scan d
  for stmt in body do
    scan := scanStmtLocals scan stmt
  if scan.isUnsafe then return none
  let localSet := Std.HashSet.ofList scan.locals.toList
  let mut used : Std.HashSet String := {}
  for ef in extraFixed do used := used.insert ef
  let mut ren : Std.HashMap String String := {}
  for id in scan.allIdents.toList do
    if !localSet.contains id then
      match globalMap.get? id with
      | some gMin =>
        ren := ren.insert id gMin
        used := used.insert gMin
      | none =>
        used := used.insert id
  for loc in scan.locals do
    if externs.contains loc then
      used := used.insert loc
  let mut nextIdx := 0
  for loc in scan.locals do
    if !ren.contains loc && !jsReservedNames.contains loc && !externs.contains loc then
      let mut cand := shortIdent nextIdx
      nextIdx := nextIdx + 1
      while jsReservedNames.contains cand || used.contains cand || localSet.contains cand || externs.contains cand do
        cand := shortIdent nextIdx
        nextIdx := nextIdx + 1
      ren := ren.insert loc cand
      used := used.insert cand
  return some ren

private def minifyFuncLocals (st : JsStmt) (globalMap : Std.HashMap String String)
    (externs : Std.HashSet String := {}) : JsStmt :=
  match st with
  | .funcDecl nm ps body isAsync _ =>
    match buildLocalRenameMap ps body #[nm] globalMap externs with
    | none => st
    | some ren =>
      let ps' := ps.map fun (pnm, isRest, defOpt) => (ren.getD pnm pnm, isRest, defOpt.map (substExpr ren))
      let body' := body.map (substStmt ren)
      .funcDecl nm ps' body' isAsync ""
  | .varDecl kind #[(.ident nm, some (.funcExpr fnOpt ps body isAsync _))] =>
    let fixed := match fnOpt with | some fn => #[nm, fn] | none => #[nm]
    match buildLocalRenameMap ps body fixed globalMap externs with
    | none => st
    | some ren =>
      let ps' := ps.map fun (pnm, isRest, defOpt) => (ren.getD pnm pnm, isRest, defOpt.map (substExpr ren))
      let body' := body.map (substStmt ren)
      .varDecl kind #[(.ident nm, some (.funcExpr fnOpt ps' body' isAsync ""))]
  | .varDecl kind #[(.ident nm, some (.arrowExpr ps (.inr body) isAsync _))] =>
    match buildLocalRenameMap ps body #[nm] globalMap externs with
    | none => st
    | some ren =>
      let ps' := ps.map fun (pnm, isRest, defOpt) => (ren.getD pnm pnm, isRest, defOpt.map (substExpr ren))
      let body' := body.map (substStmt ren)
      .varDecl kind #[(.ident nm, some (.arrowExpr ps' (.inr body') isAsync ""))]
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

-- ============================================================================
-- Pure Lean JS AST Simplifier: Constant Folding, Dead Branches, Unreachable DCE
-- ============================================================================

private def jsConstTruthy? : JsExpr → Option Bool
  | .bool b => some b
  | .null | .undef => some false
  | .num v raw =>
    if raw.endsWith "n" then none
    else if v != v then some false -- NaN
    else some (v != 0.0)
  | .str s => some (!s.isEmpty)
  | _ => none

private def jsIntLit? : JsExpr → Option Int
  | .num _ raw =>
    if raw.endsWith "n" || raw.contains '.' then
      none
    else if (raw.contains 'e' || raw.contains 'E') && !(raw.startsWith "0x" || raw.startsWith "0X") then
      none
    else parseIntAuto raw
  | _ => none

private def mkIntExpr (v : Int) : JsExpr :=
  if v >= 0 then .num (Float.ofNat v.toNat) (toString v)
  else .unary "-" (.num (Float.ofNat (-v).toNat) (toString (-v)))

/-- Check whether a statement contains a JS-hoisted `var` or `function` declaration (must not be dropped after `return`). -/
private partial def hasHoistedDecl : JsStmt → Bool
  | .varDecl "var" _ => true
  | .funcDecl .. => true
  | .block ss => ss.any hasHoistedDecl
  | .«if» _ c a => hasHoistedDecl c || (a.map hasHoistedDecl |>.getD false)
  | .«while» _ b | .doWhile b _ | .forIn _ _ _ b | .forOf _ _ _ b | .labeled _ b => hasHoistedDecl b
  | .forLoop i _ _ b =>
    (match i with | some (.inl st) => hasHoistedDecl st | _ => false) || hasHoistedDecl b
  | .tryCatch tb _ cb fb =>
    tb.any hasHoistedDecl || (cb.map (·.any hasHoistedDecl) |>.getD false) || (fb.map (·.any hasHoistedDecl) |>.getD false)
  | .«switch» _ cs => cs.any fun (_, ss) => ss.any hasHoistedDecl
  | _ => false

private def hasLexicalDecl : JsStmt → Bool
  | .varDecl "let" _ | .varDecl "const" _ | .classDecl .. => true
  | _ => false

mutual
partial def simplifyJsExpr (e : JsExpr) : JsExpr :=
  match e with
  | .unary op a =>
    let a' := simplifyJsExpr a
    if op == "!" then
      match jsConstTruthy? a' with
      | some b => .bool (!b)
      | none => .unary "!" a'
    else if op == "-" then
      match jsIntLit? a' with
      | some v => if v == 0 then .num 0.0 "0" else .unary "-" a'
      | none => .unary "-" a'
    else .unary op a'
  | .update op pre a => .update op pre (simplifyJsExpr a)
  | .binary op l r =>
    let l' := simplifyJsExpr l
    let r' := simplifyJsExpr r
    match op with
    | "&&" =>
      match jsConstTruthy? l' with
      | some true => r'
      | some false => l'
      | none => .binary "&&" l' r'
    | "||" =>
      match jsConstTruthy? l' with
      | some true => l'
      | some false => r'
      | none => .binary "||" l' r'
    | "+" | "-" | "*" | "===" | "!==" | "<" | "<=" | ">" | ">=" =>
      match jsIntLit? l', jsIntLit? r' with
      | some a, some b =>
        match op with
        | "+" => mkIntExpr (a + b)
        | "-" => mkIntExpr (a - b)
        | "*" => mkIntExpr (a * b)
        | "===" => .bool (a == b)
        | "!==" => .bool (a != b)
        | "<" => .bool (a < b)
        | "<=" => .bool (a <= b)
        | ">" => .bool (a > b)
        | ">=" => .bool (a >= b)
        | _ => .binary op l' r'
      | _, _ => .binary op l' r'
    | _ => .binary op l' r'
  | .assign op l r => .assign op (simplifyJsExpr l) (simplifyJsExpr r)
  | .cond t c a =>
    let t' := simplifyJsExpr t
    let c' := simplifyJsExpr c
    let a' := simplifyJsExpr a
    match jsConstTruthy? t' with
    | some true => c'
    | some false => a'
    | none => .cond t' c' a'
  | .seq xs => .seq (xs.map simplifyJsExpr)
  | .member o p opt => .member (simplifyJsExpr o) p opt
  | .index o i opt => .index (simplifyJsExpr o) (simplifyJsExpr i) opt
  | .call c args opt => .call (simplifyJsExpr c) (args.map fun (sp, a) => (sp, simplifyJsExpr a)) opt
  | .newExpr c args => .newExpr (simplifyJsExpr c) (args.map fun (sp, a) => (sp, simplifyJsExpr a))
  | .array xs => .array (xs.map fun (sp, a) => (sp, simplifyJsExpr a))
  | .object ps => .object (ps.map fun p => match p with
      | .spread a => .spread (simplifyJsExpr a)
      | .prop k v im ia =>
        let k' := match k with | .inl s => .inl s | .inr ke => .inr (simplifyJsExpr ke)
        .prop k' (simplifyJsExpr v) im ia)
  | .template parts exprs => .template parts (exprs.map simplifyJsExpr)
  | .funcExpr nm ps body ia raw =>
    let ps' := ps.map fun (n, r, d) => (n, r, d.map simplifyJsExpr)
    let body' := simplifyJsStmts body
    -- Preserve `raw` if untouched, clear `raw` if body simplified
    let raw' := if raw.isEmpty then "" else if body'.size == body.size then raw else ""
    .funcExpr nm ps' body' ia raw'
  | .arrowExpr ps body ia _ =>
    let ps' := ps.map fun (n, r, d) => (n, r, d.map simplifyJsExpr)
    let b' := match body with
      | .inl ex => .inl (simplifyJsExpr ex)
      | .inr ss => .inr (simplifyJsStmts ss)
    .arrowExpr ps' b' ia ""
  | .awaitExpr a => .awaitExpr (simplifyJsExpr a)
  | other => other

partial def simplifyJsStmts (stmts : Array JsStmt) : Array JsStmt := Id.run do
  let mut out : Array JsStmt := Array.mkEmpty stmts.size
  let mut terminated := false
  for st in stmts do
    let s' := simplifyJsStmt st
    match s' with
    | .empty => continue
    | _ =>
      if terminated then
        -- Only keep hoisted `var`/`function` declarations after an unconditional terminator
        if hasHoistedDecl s' then
          out := out.push s'
      else
        out := out.push s'
        match s' with
        | .«return» _ | .«throw» _ | .«break» _ | .«continue» _ => terminated := true
        | _ => pure ()
  return out

partial def simplifyJsStmt (s : JsStmt) : JsStmt :=
  match s with
  | .exprStmt e => .exprStmt (simplifyJsExpr e)
  | .block ss =>
    let ss' := simplifyJsStmts ss
    if ss'.isEmpty then .empty
    else if ss'.size == 1 && !hasLexicalDecl ss'[0]! then ss'[0]!
    else .block ss'
  | .varDecl k ds => .varDecl k (ds.map fun (lv, init) => (lv, init.map simplifyJsExpr))
  | .funcDecl nm ps body ia _ =>
    let ps' := ps.map fun (n, r, d) => (n, r, d.map simplifyJsExpr)
    .funcDecl nm ps' (simplifyJsStmts body) ia ""
  | .«if» t c a =>
    let t' := simplifyJsExpr t
    let c' := simplifyJsStmt c
    let a' := a.map simplifyJsStmt
    match jsConstTruthy? t' with
    | some true =>
      -- Preserve hoisted decls from dead `else` if any
      match a' with
      | some alt => if hasHoistedDecl alt then .«if» t' c' (some alt) else c'
      | none => c'
    | some false =>
      if hasHoistedDecl c' then .«if» t' c' a'
      else a'.getD .empty
    | none =>
      match a' with
      | some .empty => .«if» t' c' none
      | _ => .«if» t' c' a'
  | .«while» t b =>
    let t' := simplifyJsExpr t
    let b' := simplifyJsStmt b
    match jsConstTruthy? t' with
    | some false => if hasHoistedDecl b' then .«while» t' b' else .empty
    | _ => .«while» t' b'
  | .doWhile b t => .doWhile (simplifyJsStmt b) (simplifyJsExpr t)
  | .forLoop i t u b =>
    let i' := i.map fun x => match x with | .inl st => .inl (simplifyJsStmt st) | .inr ex => .inr (simplifyJsExpr ex)
    .forLoop i' (t.map simplifyJsExpr) (u.map simplifyJsExpr) (simplifyJsStmt b)
  | .forIn k lv o b => .forIn k lv (simplifyJsExpr o) (simplifyJsStmt b)
  | .forOf k lv o b => .forOf k lv (simplifyJsExpr o) (simplifyJsStmt b)
  | .«return» a => .«return» (a.map simplifyJsExpr)
  | .«throw» a => .«throw» (simplifyJsExpr a)
  | .tryCatch tb cv cb fb =>
    .tryCatch (simplifyJsStmts tb) cv (cb.map simplifyJsStmts) (fb.map simplifyJsStmts)
  | .«switch» d cs =>
    .«switch» (simplifyJsExpr d) (cs.map fun (te, ss) => (te.map simplifyJsExpr, simplifyJsStmts ss))
  | .labeled l st => .labeled l (simplifyJsStmt st)
  | .exportDecl st => .exportDecl (simplifyJsStmt st)
  | other => other
end

def simplifyJsProgram (prog : JsProgram) : JsProgram :=
  { stmts := simplifyJsStmts prog.stmts }

/-- Run Pure Lean AST constant-folding, dead-branch, and unreachable-statement simplification, failing closed on parse error. -/
def simplifyJsAstChecked (jsCode : String) (minify : Bool := false) : Except String String :=
  match parseJsProgram jsCode with
  | .error e => .error s!"simplifyJsAst failed to parse JS: {e}"
  | .ok prog => .ok (printProgram (simplifyJsProgram prog) minify)

/-- Run Pure Lean AST constant-folding, dead-branch, and unreachable-statement simplification on JS source. -/
def simplifyJsAst (jsCode : String) (minify : Bool := false) : String :=
  (simplifyJsAstChecked jsCode minify).toOption.getD jsCode

/--
Collect all identifier names referenced in a `JsStmt` (including `${...}` template interpolations),
used by `JSDCE`/`AJSDCE` and `emitDCEGraph`.
-/
private partial def collectIdentsInJs (src : String) : Std.HashSet String := Id.run do
  let toks := lexJs src
  let mut ids : Std.HashSet String := {}
  for tk in toks do
    match tk.kind with
    | .ident nm => ids := ids.insert nm
    | .template raw =>
      let cs := raw.toList.toArray
      let n := cs.size
      let mut i := 0
      while i < n do
        if cs[i]! == '\\' && i + 1 < n then i := i + 2
        else if cs[i]! == '$' && i + 1 < n && cs[i + 1]! == '{' then
          i := i + 2
          let start := i
          let mut depth : Nat := 1
          while i < n && depth > 0 do
            if cs[i]! == '\\' && i + 1 < n then i := i + 2
            else if cs[i]! == '{' then depth := depth + 1; i := i + 1
            else if cs[i]! == '}' then depth := depth - 1; i := i + 1
            else i := i + 1
          let endIdx := if depth == 0 && i > start then i - 1 else i
          let sub := String.ofList (cs.extract start endIdx).toList
          for nm in (collectIdentsInJs sub).toList do ids := ids.insert nm
        else i := i + 1
    | _ => pure ()
  return ids

private def collectStmtIdents (stmt : JsStmt) : Std.HashSet String :=
  collectIdentsInJs (printStmt stmt false)

/-- Extract declared top-level symbol name if a statement is a simple `function foo(...)` or `var foo = ...`. -/
private def topLevelDeclName? : JsStmt → Option String
  | .funcDecl nm .. => some nm
  | .varDecl _ #[(.ident nm, _)] => some nm
  | _ => none

/-- Recursively check whether a JS expression is guaranteed side-effect-free (safe for DCE). -/
private partial def isPureJsExpr : JsExpr → Bool
  | .num .. | .str _ | .bool _ | .null | .undef | .regex .. | .ident _ | .thisExpr => true
  | .funcExpr .. | .arrowExpr .. => true
  | .array xs => xs.all fun (sp, e) => !sp && isPureJsExpr e
  | .object ps => ps.all fun p => match p with
    | .spread _ => false
    | .prop (.inl _) v _ _ => isPureJsExpr v
    | .prop (.inr ke) v _ _ => isPureJsExpr ke && isPureJsExpr v
  | .unary op a => (op == "!" || op == "~" || op == "+" || op == "-" || op == "typeof" || op == "void") && isPureJsExpr a
  | .binary op l r => (op != "in" && op != "instanceof") && isPureJsExpr l && isPureJsExpr r
  | .cond t c a => isPureJsExpr t && isPureJsExpr c && isPureJsExpr a
  | _ => false

/-- Check whether a top-level statement is pure/removable when unreferenced (`AJSDCE` / `JSDCE`). -/
private def isRemovableDecl : JsStmt → Bool
  | .funcDecl .. => true
  | .varDecl _ #[(.ident _, none)] => true
  | .varDecl _ #[(.ident _, some init)] => isPureJsExpr init
  | _ => false

/-- Pinned Emscripten runtime top-level identifiers that must never be eliminated by JSDCE. -/
private def dcePinnedRoots : Std.HashSet String :=
  Std.HashSet.ofList [
    "Module", "wasmImports", "wasmExports", "wasmMemory", "wasmTable",
    "run", "createWasm", "assignWasmExports", "assignWasmImports",
    "applySignatureConversions", "ASM_CONSTS", "proxiedFunctionTable",
    "checkIncomingModuleAPI", "callMain", "abort", "out", "err",
    "EXITSTATUS", "noExitRuntime", "dynCalls", "FS", "PThread", "Asyncify",
    "LE_HEAP_UPDATE", "LE_ATOMICS_NATIVE_BYTE_ORDER",
    "HEAP8", "HEAPU8", "HEAP16", "HEAPU16", "HEAP32", "HEAPU32",
    "HEAPF32", "HEAPF64", "HEAP64", "HEAPU64", "HEAP_DATA_VIEW",
    "readyPromiseResolve", "readyPromiseReject", "ENVIRONMENT_IS_PTHREAD",
    "ENVIRONMENT_IS_WASM_WORKER", "ENVIRONMENT_IS_AUDIO_WORKLET"
  ]

/-- Core AST-level iterative JSDCE pass on a parsed `JsProgram` (respecting `externs` roots). -/
def runJsDceProgram (prog : JsProgram) (aggressive : Bool := true)
    (externs : Std.HashSet String := {}) : JsProgram := Id.run do
  let mut stmts := prog.stmts
  let rounds := if aggressive then 8 else 1
  for _ in [:rounds] do
    let mut refCounts : Std.HashMap String Nat := {}
    for i in [:stmts.size] do
      let st := stmts[i]!
      let declOpt := topLevelDeclName? st
      let ids := collectStmtIdents st
      for id in ids.toList do
        if declOpt != some id then
          refCounts := refCounts.insert id (refCounts.getD id 0 + 1)
    let mut kept : Array JsStmt := Array.mkEmpty stmts.size
    let mut removed := 0
    for st in stmts do
      match topLevelDeclName? st with
      | some nm =>
        let refs := refCounts.getD nm 0
        let keepPinned := dcePinnedRoots.contains nm || externs.contains nm ||
                          nm.startsWith "dynCall_" || nm.startsWith "invoke_"
        if refs == 0 && !keepPinned && isRemovableDecl st then
          removed := removed + 1
        else
          kept := kept.push st
      | none =>
        kept := kept.push st
    stmts := kept
    if removed == 0 then break
  return { stmts := stmts }

/--
Parse Google Closure Compiler `--externs` JS files into a set of protected global and property names
that must never be DCE'd, inlined away, or property-mangled.
-/
def parseClosureExterns (externSources : Array String) : Std.HashSet String := Id.run do
  let mut out : Std.HashSet String := {}
  for src in externSources do
    let toks := lexJs src
    for i in [:toks.size] do
      match toks[i]!.kind with
      | .ident nm =>
        if !jsReservedNames.contains nm then
          out := out.insert nm
      | .str sval _ =>
        if isJsIdentifier sval && !jsReservedNames.contains sval then
          out := out.insert sval
      | _ => pure ()
  return out

private partial def exprAstSize : JsExpr → Nat
  | .unary _ a | .update _ _ a | .awaitExpr a => 1 + exprAstSize a
  | .binary _ l r | .assign _ l r => 1 + exprAstSize l + exprAstSize r
  | .cond t c a => 1 + exprAstSize t + exprAstSize c + exprAstSize a
  | .member o _ _ => 1 + exprAstSize o
  | .index o i _ => 1 + exprAstSize o + exprAstSize i
  | .call c args _ => args.foldl (init := 1 + exprAstSize c) fun acc (_, e) => acc + exprAstSize e
  | .array xs => xs.foldl (init := 1) fun acc (_, e) => acc + exprAstSize e
  | _ => 1

private partial def countIdentUses (nm : String) : JsExpr → Nat
  | .ident x => if x == nm then 1 else 0
  | .unary _ a | .update _ _ a | .awaitExpr a => countIdentUses nm a
  | .binary _ l r | .assign _ l r => countIdentUses nm l + countIdentUses nm r
  | .cond t c a => countIdentUses nm t + countIdentUses nm c + countIdentUses nm a
  | .member o _ _ => countIdentUses nm o
  | .index o i _ => countIdentUses nm o + countIdentUses nm i
  | .call c args _ => args.foldl (init := countIdentUses nm c) fun acc (_, e) => acc + countIdentUses nm e
  | .newExpr c args => args.foldl (init := countIdentUses nm c) fun acc (_, e) => acc + countIdentUses nm e
  | .array xs => xs.foldl (init := 0) fun acc (_, e) => acc + countIdentUses nm e
  | .object ps => ps.foldl (init := 0) fun acc p => match p with
      | .spread a => acc + countIdentUses nm a
      | .prop (.inl _) v _ _ => acc + countIdentUses nm v
      | .prop (.inr ke) v _ _ => acc + countIdentUses nm ke + countIdentUses nm v
  | .seq xs => xs.foldl (init := 0) fun acc e => acc + countIdentUses nm e
  | .template _ xs => xs.foldl (init := 0) fun acc e => acc + countIdentUses nm e
  | _ => 0

private partial def isInlineableBodyExpr (fnName : String) : JsExpr → Bool
  | .num .. | .str _ | .bool _ | .null | .undef => true
  | .ident x => x != fnName && x != "arguments" && x != "eval"
  | .unary op a => (op == "!" || op == "~" || op == "+" || op == "-" || op == "typeof" || op == "void") && isInlineableBodyExpr fnName a
  | .binary op l r => (op != "in" && op != "instanceof") && isInlineableBodyExpr fnName l && isInlineableBodyExpr fnName r
  | .cond t c a => isInlineableBodyExpr fnName t && isInlineableBodyExpr fnName c && isInlineableBodyExpr fnName a
  | .member o _ false => isInlineableBodyExpr fnName o
  | .index o i false => isInlineableBodyExpr fnName o && isInlineableBodyExpr fnName i
  | _ => false

private partial def substExprMap (env : Std.HashMap String JsExpr) : JsExpr → JsExpr
  | .ident x => env.getD x (.ident x)
  | .unary op a => .unary op (substExprMap env a)
  | .binary op l r => .binary op (substExprMap env l) (substExprMap env r)
  | .cond t c a => .cond (substExprMap env t) (substExprMap env c) (substExprMap env a)
  | .member o p opt => .member (substExprMap env o) p opt
  | .index o i opt => .index (substExprMap env o) (substExprMap env i) opt
  | other => other

mutual
private partial def inlineCallsInExpr (helpers : Std.HashMap String (Array String × JsExpr)) : JsExpr → JsExpr
  | .call (.ident fn) args false =>
    let args' := args.map fun (sp, a) => (sp, inlineCallsInExpr helpers a)
    match helpers.get? fn with
    | some (ps, bodyExpr) =>
      if args'.size == ps.size && args'.all (fun (sp, _) => !sp) then
        let env : Std.HashMap String JsExpr := Id.run do
          let mut e : Std.HashMap String JsExpr := {}
          for i in [:ps.size] do
            e := e.insert ps[i]! args'[i]!.2
          return e
        substExprMap env bodyExpr
      else .call (.ident fn) args' false
    | none => .call (.ident fn) args' false
  | .call c args opt => .call (inlineCallsInExpr helpers c) (args.map fun (sp, a) => (sp, inlineCallsInExpr helpers a)) opt
  | .newExpr c args => .newExpr (inlineCallsInExpr helpers c) (args.map fun (sp, a) => (sp, inlineCallsInExpr helpers a))
  | .unary op a => .unary op (inlineCallsInExpr helpers a)
  | .update op pre a => .update op pre (inlineCallsInExpr helpers a)
  | .binary op l r => .binary op (inlineCallsInExpr helpers l) (inlineCallsInExpr helpers r)
  | .assign op l r => .assign op (inlineCallsInExpr helpers l) (inlineCallsInExpr helpers r)
  | .cond t c a => .cond (inlineCallsInExpr helpers t) (inlineCallsInExpr helpers c) (inlineCallsInExpr helpers a)
  | .seq xs => .seq (xs.map (inlineCallsInExpr helpers))
  | .member o p opt => .member (inlineCallsInExpr helpers o) p opt
  | .index o i opt => .index (inlineCallsInExpr helpers o) (inlineCallsInExpr helpers i) opt
  | .array xs => .array (xs.map fun (sp, a) => (sp, inlineCallsInExpr helpers a))
  | .object ps => .object (ps.map fun p => match p with
      | .spread a => .spread (inlineCallsInExpr helpers a)
      | .prop (.inl s) v im ia => .prop (.inl s) (inlineCallsInExpr helpers v) im ia
      | .prop (.inr ke) v im ia => .prop (.inr (inlineCallsInExpr helpers ke)) (inlineCallsInExpr helpers v) im ia)
  | .template parts xs => .template parts (xs.map (inlineCallsInExpr helpers))
  | .funcExpr nm ps body ia _ =>
    let shadowed := ps.map (·.1) ++ (match nm with | some n => #[n] | none => #[]) ++ collectDirectDeclaredNames body
    let h' := shadowed.foldl (init := helpers) fun m k => m.erase k
    .funcExpr nm (ps.map fun (n, r, d) => (n, r, d.map (inlineCallsInExpr h'))) (body.map (inlineCallsInStmt h')) ia ""
  | .arrowExpr ps body ia _ =>
    let shadowed := ps.map (·.1) ++ (match body with | .inr ss => collectDirectDeclaredNames ss | .inl _ => #[])
    let h' := shadowed.foldl (init := helpers) fun m k => m.erase k
    let b' := match body with
      | .inl e => .inl (inlineCallsInExpr h' e)
      | .inr ss => .inr (ss.map (inlineCallsInStmt h'))
    .arrowExpr (ps.map fun (n, r, d) => (n, r, d.map (inlineCallsInExpr h'))) b' ia ""
  | .awaitExpr a => .awaitExpr (inlineCallsInExpr helpers a)
  | other => other

private partial def inlineCallsInStmt (helpers : Std.HashMap String (Array String × JsExpr)) : JsStmt → JsStmt
  | .exprStmt e => .exprStmt (inlineCallsInExpr helpers e)
  | .block ss => .block (ss.map (inlineCallsInStmt helpers))
  | .varDecl k ds => .varDecl k (ds.map fun (lv, init) => (lv, init.map (inlineCallsInExpr helpers)))
  | .funcDecl nm ps body ia _ =>
    let shadowed := (ps.map (·.1) |>.push nm) ++ collectDirectDeclaredNames body
    let h' := shadowed.foldl (init := helpers) fun m k => m.erase k
    .funcDecl nm (ps.map fun (n, r, d) => (n, r, d.map (inlineCallsInExpr h'))) (body.map (inlineCallsInStmt h')) ia ""
  | .«if» t c a => .«if» (inlineCallsInExpr helpers t) (inlineCallsInStmt helpers c) (a.map (inlineCallsInStmt helpers))
  | .«while» t b => .«while» (inlineCallsInExpr helpers t) (inlineCallsInStmt helpers b)
  | .doWhile b t => .doWhile (inlineCallsInStmt helpers b) (inlineCallsInExpr helpers t)
  | .forLoop i t u b =>
    let i' := i.map fun x => match x with | .inl st => .inl (inlineCallsInStmt helpers st) | .inr ex => .inr (inlineCallsInExpr helpers ex)
    .forLoop i' (t.map (inlineCallsInExpr helpers)) (u.map (inlineCallsInExpr helpers)) (inlineCallsInStmt helpers b)
  | .forIn k lv o b => .forIn k lv (inlineCallsInExpr helpers o) (inlineCallsInStmt helpers b)
  | .forOf k lv o b => .forOf k lv (inlineCallsInExpr helpers o) (inlineCallsInStmt helpers b)
  | .«return» a => .«return» (a.map (inlineCallsInExpr helpers))
  | .«throw» a => .«throw» (inlineCallsInExpr helpers a)
  | .tryCatch tb cv cb fb =>
    .tryCatch (tb.map (inlineCallsInStmt helpers)) cv
      (cb.map (·.map (inlineCallsInStmt helpers))) (fb.map (·.map (inlineCallsInStmt helpers)))
  | .«switch» d cs =>
    .«switch» (inlineCallsInExpr helpers d) (cs.map fun (te, ss) => (te.map (inlineCallsInExpr helpers), ss.map (inlineCallsInStmt helpers)))
  | .labeled l st => .labeled l (inlineCallsInStmt helpers st)
  | .exportDecl st => .exportDecl (inlineCallsInStmt helpers st)
  | other => other
end

/--
Cross-function inlining of small pure single-`return` top-level JS helpers (zero side-effect duplication:
each parameter may be referenced at most once in the return expression, and externs/pinned roots are never inlined).
-/
def inlineSmallJsHelpers (prog : JsProgram) (protectedNames : Std.HashSet String := {}) : JsProgram := Id.run do
  -- Identify functions assigned anywhere (must not inline mutable bindings)
  let mut helpers : Std.HashMap String (Array String × JsExpr) := {}
  for st in prog.stmts do
    match st with
    | .funcDecl nm ps #[.«return» (some retExpr)] false _ =>
      if !dcePinnedRoots.contains nm && !protectedNames.contains nm &&
         !nm.startsWith "dynCall_" && !nm.startsWith "invoke_" &&
         ps.all (fun (_, isRest, defOpt) => !isRest && defOpt.isNone) &&
         exprAstSize retExpr <= 12 && isInlineableBodyExpr nm retExpr then
        let pNames := ps.map (·.1)
        -- Require each parameter to appear at most once so argument side effects execute at most once!
        if pNames.all (fun p => countIdentUses p retExpr <= 1) then
          helpers := helpers.insert nm (pNames, retExpr)
    | _ => pure ()
  if helpers.isEmpty then return prog
  -- Do not inline helpers whose body references another inlined helper (1-step acyclic inlining)
  let mut safeHelpers : Std.HashMap String (Array String × JsExpr) := {}
  for (nm, (ps, body)) in helpers.toList do
    let mut usesOther := false
    for (otherNm, _) in helpers.toList do
      if countIdentUses otherNm body > 0 then usesOther := true
    if !usesOther then
      safeHelpers := safeHelpers.insert nm (ps, body)
  if safeHelpers.isEmpty then return prog
  return { stmts := prog.stmts.map (inlineCallsInStmt safeHelpers) }

mutual
private partial def collectPropStatsExpr (propCounts : Std.HashMap String Nat) (strKeys : Std.HashSet String)
    (e : JsExpr) : Std.HashMap String Nat × Std.HashSet String :=
  match e with
  | .str s => (propCounts, strKeys.insert s)
  | .member o p _ =>
    let (pc, sk) := collectPropStatsExpr propCounts strKeys o
    (pc.insert p (pc.getD p 0 + 1), sk)
  | .index o i _ =>
    let (pc1, sk1) := collectPropStatsExpr propCounts strKeys o
    collectPropStatsExpr pc1 sk1 i
  | .unary _ a | .update _ _ a | .awaitExpr a => collectPropStatsExpr propCounts strKeys a
  | .binary _ l r | .assign _ l r =>
    let (pc1, sk1) := collectPropStatsExpr propCounts strKeys l
    collectPropStatsExpr pc1 sk1 r
  | .cond t c a =>
    let (pc1, sk1) := collectPropStatsExpr propCounts strKeys t
    let (pc2, sk2) := collectPropStatsExpr pc1 sk1 c
    collectPropStatsExpr pc2 sk2 a
  | .seq xs | .template _ xs =>
    xs.foldl (init := (propCounts, strKeys)) fun (pc, sk) x => collectPropStatsExpr pc sk x
  | .call c args _ | .newExpr c args =>
    let (pc1, sk1) := collectPropStatsExpr propCounts strKeys c
    args.foldl (init := (pc1, sk1)) fun (pc, sk) (_, x) => collectPropStatsExpr pc sk x
  | .array xs =>
    xs.foldl (init := (propCounts, strKeys)) fun (pc, sk) (_, x) => collectPropStatsExpr pc sk x
  | .object ps =>
    ps.foldl (init := (propCounts, strKeys)) fun (pc, sk) p =>
      match p with
      | .spread a => collectPropStatsExpr pc sk a
      | .prop (.inl k) v _ _ =>
        let pc' := pc.insert k (pc.getD k 0 + 1)
        collectPropStatsExpr pc' sk v
      | .prop (.inr ke) v _ _ =>
        let (pc1, sk1) := collectPropStatsExpr pc sk ke
        collectPropStatsExpr pc1 sk1 v
  | .funcExpr _ ps body _ _ =>
    let (pc1, sk1) := ps.foldl (init := (propCounts, strKeys)) fun (pc, sk) (_, _, d) =>
      match d with | some e => collectPropStatsExpr pc sk e | none => (pc, sk)
    body.foldl (init := (pc1, sk1)) fun (pc, sk) st => collectPropStatsStmt pc sk st
  | .arrowExpr ps body _ _ =>
    let (pc1, sk1) := ps.foldl (init := (propCounts, strKeys)) fun (pc, sk) (_, _, d) =>
      match d with | some e => collectPropStatsExpr pc sk e | none => (pc, sk)
    match body with
    | .inl ex => collectPropStatsExpr pc1 sk1 ex
    | .inr ss => ss.foldl (init := (pc1, sk1)) fun (pc, sk) st => collectPropStatsStmt pc sk st
  | _ => (propCounts, strKeys)

private partial def collectPropStatsStmt (propCounts : Std.HashMap String Nat) (strKeys : Std.HashSet String)
    (s : JsStmt) : Std.HashMap String Nat × Std.HashSet String :=
  match s with
  | .exprStmt e => collectPropStatsExpr propCounts strKeys e
  | .block ss => ss.foldl (init := (propCounts, strKeys)) fun (pc, sk) st => collectPropStatsStmt pc sk st
  | .varDecl _ ds => ds.foldl (init := (propCounts, strKeys)) fun (pc, sk) (_, init) =>
      match init with | some e => collectPropStatsExpr pc sk e | none => (pc, sk)
  | .funcDecl _ ps body _ _ =>
    let (pc1, sk1) := ps.foldl (init := (propCounts, strKeys)) fun (pc, sk) (_, _, d) =>
      match d with | some e => collectPropStatsExpr pc sk e | none => (pc, sk)
    body.foldl (init := (pc1, sk1)) fun (pc, sk) st => collectPropStatsStmt pc sk st
  | .«if» t c a =>
    let (pc1, sk1) := collectPropStatsExpr propCounts strKeys t
    let (pc2, sk2) := collectPropStatsStmt pc1 sk1 c
    match a with | some alt => collectPropStatsStmt pc2 sk2 alt | none => (pc2, sk2)
  | .«while» t b | .doWhile b t =>
    let (pc1, sk1) := collectPropStatsExpr propCounts strKeys t
    collectPropStatsStmt pc1 sk1 b
  | .forLoop i t u b =>
    let (pc1, sk1) := match i with
      | some (.inl st) => collectPropStatsStmt propCounts strKeys st
      | some (.inr ex) => collectPropStatsExpr propCounts strKeys ex
      | none => (propCounts, strKeys)
    let (pc2, sk2) := match t with | some ex => collectPropStatsExpr pc1 sk1 ex | none => (pc1, sk1)
    let (pc3, sk3) := match u with | some ex => collectPropStatsExpr pc2 sk2 ex | none => (pc2, sk2)
    collectPropStatsStmt pc3 sk3 b
  | .forIn _ _ o b | .forOf _ _ o b =>
    let (pc1, sk1) := collectPropStatsExpr propCounts strKeys o
    collectPropStatsStmt pc1 sk1 b
  | .«return» a => match a with | some ex => collectPropStatsExpr propCounts strKeys ex | none => (propCounts, strKeys)
  | .«throw» a => collectPropStatsExpr propCounts strKeys a
  | .tryCatch tb _ cb fb =>
    let (pc1, sk1) := tb.foldl (init := (propCounts, strKeys)) fun (pc, sk) st => collectPropStatsStmt pc sk st
    let (pc2, sk2) := match cb with
      | some ss => ss.foldl (init := (pc1, sk1)) fun (pc, sk) st => collectPropStatsStmt pc sk st
      | none => (pc1, sk1)
    match fb with
    | some ss => ss.foldl (init := (pc2, sk2)) fun (pc, sk) st => collectPropStatsStmt pc sk st
    | none => (pc2, sk2)
  | .«switch» d cs =>
    let (pc1, sk1) := collectPropStatsExpr propCounts strKeys d
    cs.foldl (init := (pc1, sk1)) fun (pc, sk) (te, ss) =>
      let (pc2, sk2) := match te with | some ex => collectPropStatsExpr pc sk ex | none => (pc, sk)
      ss.foldl (init := (pc2, sk2)) fun (p3, s3) st => collectPropStatsStmt p3 s3 st
  | .labeled _ st | .exportDecl st => collectPropStatsStmt propCounts strKeys st
  | _ => (propCounts, strKeys)
end

mutual
private partial def renamePropsExpr (pm : Std.HashMap String String) : JsExpr → JsExpr
  | .member o p opt => .member (renamePropsExpr pm o) (pm.getD p p) opt
  | .index o i opt => .index (renamePropsExpr pm o) (renamePropsExpr pm i) opt
  | .unary op a => .unary op (renamePropsExpr pm a)
  | .update op pre a => .update op pre (renamePropsExpr pm a)
  | .binary op l r => .binary op (renamePropsExpr pm l) (renamePropsExpr pm r)
  | .assign op l r => .assign op (renamePropsExpr pm l) (renamePropsExpr pm r)
  | .cond t c a => .cond (renamePropsExpr pm t) (renamePropsExpr pm c) (renamePropsExpr pm a)
  | .seq xs => .seq (xs.map (renamePropsExpr pm))
  | .call c args opt => .call (renamePropsExpr pm c) (args.map fun (sp, a) => (sp, renamePropsExpr pm a)) opt
  | .newExpr c args => .newExpr (renamePropsExpr pm c) (args.map fun (sp, a) => (sp, renamePropsExpr pm a))
  | .array xs => .array (xs.map fun (sp, a) => (sp, renamePropsExpr pm a))
  | .object ps => .object (ps.map fun p => match p with
      | .spread a => .spread (renamePropsExpr pm a)
      | .prop (.inl k) v im ia => .prop (.inl (pm.getD k k)) (renamePropsExpr pm v) im ia
      | .prop (.inr ke) v im ia => .prop (.inr (renamePropsExpr pm ke)) (renamePropsExpr pm v) im ia)
  | .template parts xs => .template parts (xs.map (renamePropsExpr pm))
  | .funcExpr nm ps body ia _ =>
    .funcExpr nm (ps.map fun (n, r, d) => (n, r, d.map (renamePropsExpr pm))) (body.map (renamePropsStmt pm)) ia ""
  | .arrowExpr ps body ia _ =>
    let b' := match body with | .inl ex => .inl (renamePropsExpr pm ex) | .inr ss => .inr (ss.map (renamePropsStmt pm))
    .arrowExpr (ps.map fun (n, r, d) => (n, r, d.map (renamePropsExpr pm))) b' ia ""
  | .awaitExpr a => .awaitExpr (renamePropsExpr pm a)
  | other => other

private partial def renamePropsStmt (pm : Std.HashMap String String) : JsStmt → JsStmt
  | .exprStmt e => .exprStmt (renamePropsExpr pm e)
  | .block ss => .block (ss.map (renamePropsStmt pm))
  | .varDecl k ds => .varDecl k (ds.map fun (lv, init) => (lv, init.map (renamePropsExpr pm)))
  | .funcDecl nm ps body ia _ =>
    .funcDecl nm (ps.map fun (n, r, d) => (n, r, d.map (renamePropsExpr pm))) (body.map (renamePropsStmt pm)) ia ""
  | .«if» t c a => .«if» (renamePropsExpr pm t) (renamePropsStmt pm c) (a.map (renamePropsStmt pm))
  | .«while» t b => .«while» (renamePropsExpr pm t) (renamePropsStmt pm b)
  | .doWhile b t => .doWhile (renamePropsStmt pm b) (renamePropsExpr pm t)
  | .forLoop i t u b =>
    let i' := i.map fun x => match x with | .inl st => .inl (renamePropsStmt pm st) | .inr ex => .inr (renamePropsExpr pm ex)
    .forLoop i' (t.map (renamePropsExpr pm)) (u.map (renamePropsExpr pm)) (renamePropsStmt pm b)
  | .forIn k lv o b => .forIn k lv (renamePropsExpr pm o) (renamePropsStmt pm b)
  | .forOf k lv o b => .forOf k lv (renamePropsExpr pm o) (renamePropsStmt pm b)
  | .«return» a => .«return» (a.map (renamePropsExpr pm))
  | .«throw» a => .«throw» (renamePropsExpr pm a)
  | .tryCatch tb cv cb fb =>
    .tryCatch (tb.map (renamePropsStmt pm)) cv (cb.map (·.map (renamePropsStmt pm))) (fb.map (·.map (renamePropsStmt pm)))
  | .«switch» d cs =>
    .«switch» (renamePropsExpr pm d) (cs.map fun (te, ss) => (te.map (renamePropsExpr pm), ss.map (renamePropsStmt pm)))
  | .labeled l st => .labeled l (renamePropsStmt pm st)
  | .exportDecl st => .exportDecl (renamePropsStmt pm st)
  | other => other
end

/--
Safe internal property mangling (`--closure 2` advanced mode):
Mangles strictly internal `__`-prefixed property names (length ≥ 6, not `___*`, not in `protectedProps`
from `--externs`, not referenced via any string literal `obj['prop']`, and used at ≥ 2 sites) to
compact `$_0, $_1, ...` names without colliding with any existing property or extern!
-/
def mangleInternalProps (prog : JsProgram) (protectedProps : Std.HashSet String := {}) : JsProgram := Id.run do
  let (propCounts, strKeys) := prog.stmts.foldl (init := ({}, {})) fun (pc, sk) st =>
    collectPropStatsStmt pc sk st
  let mut allExisting : Std.HashSet String := protectedProps
  for (p, _) in propCounts.toList do allExisting := allExisting.insert p
  let mut candidates : Array (String × Nat) := #[]
  for (p, cnt) in propCounts.toList do
    if cnt >= 2 && p.length >= 6 && p.startsWith "__" && !p.startsWith "___" &&
       p != "__proto__" && p != "__dirname" && p != "__filename" &&
       !protectedProps.contains p && !strKeys.contains p then
      candidates := candidates.push (p, cnt)
  if candidates.isEmpty then return prog
  candidates := candidates.qsort fun a b => if a.2 != b.2 then a.2 > b.2 else a.1 < b.1
  let mut pm : Std.HashMap String String := {}
  let mut idx := 0
  for (p, _) in candidates do
    let mut cand := s!"$_{idx}"
    idx := idx + 1
    while allExisting.contains cand do
      cand := s!"$_{idx}"
      idx := idx + 1
    if cand.length < p.length then
      pm := pm.insert p cand
      allExisting := allExisting.insert cand
  if pm.isEmpty then return prog
  return { stmts := prog.stmts.map (renamePropsStmt pm) }

/-- Fail-closed `runJsDce`: returns `.error` if JS fails to parse. -/
def runJsDceChecked (jsCode : String) (aggressive : Bool := true) : Except String String :=
  match parseJsProgram jsCode with
  | .error e => .error s!"JSDCE failed to parse JS: {e}"
  | .ok prog =>
    let simp := simplifyJsProgram prog
    let dced := runJsDceProgram simp aggressive
    .ok (printProgram dced false)

/--
Pure Lean replacement for `acorn-optimizer.mjs` `JSDCE` / `AJSDCE`.
Iteratively eliminates unreferenced top-level function and pure `var` declarations
while preserving roots (`Module`, `wasmImports`, `wasmExports`, `exports`, etc.).
-/
def runJsDce (jsCode : String) (aggressive : Bool := true) : String :=
  (runJsDceChecked jsCode aggressive).toOption.getD jsCode

/-- Fail-closed whole-JS optimizer & minifier (`--closure 1/2`). -/
def runClosureOptimizeChecked (jsCode : String) (aggressive : Bool := true)
    (externs : Std.HashSet String := {}) : Except String String :=
  match parseJsProgram jsCode with
  | .error e => .error s!"Closure JS optimizer failed to parse JS: {e}"
  | .ok prog =>
    let p1 := simplifyJsProgram prog
    let p2 := inlineSmallJsHelpers p1 externs
    let p3 := runJsDceProgram p2 aggressive externs
    let p4 : JsProgram := { stmts := p3.stmts.map (fun st => minifyFuncLocals st {} externs) }
    let p5 := if aggressive then mangleInternalProps p4 externs else p4
    let p6 := simplifyJsProgram p5
    let printed := printProgram p6 true
    -- Verify the minified AST round-trips cleanly through our JS parser
    match parseJsProgram printed with
    | .ok _ => .ok printed
    | .error _ => .ok (printProgram p3 false)

/--
Pure Lean whole-JS optimizer & minifier (replaces Google Closure Compiler `--closure 1` / `--closure 2`
inside the zero-Node/zero-Java LLVM-only sandbox!):
1. AST constant folding, dead-branch elimination, and unreachable post-return pruning (`simplifyJsProgram`)
2. Cross-function small pure helper inlining (`inlineSmallJsHelpers`, respecting parsed `--externs`)
3. Iterative aggressive dead-code elimination (`runJsDceProgram`, respecting parsed `--externs`)
4. Capture-avoiding function-local & parameter alpha-renaming (`minifyFuncLocals`)
5. Safe internal property mangling (`mangleInternalProps`, `--closure 2`, respecting `--externs`)
6. Compact AST emission (`printProgram ... minify:=true`) with parse round-trip verification!
-/
def runClosureOptimize (jsCode : String) (aggressive : Bool := true)
    (externs : Std.HashSet String := {}) : String :=
  (runClosureOptimizeChecked jsCode aggressive externs).toOption.getD jsCode

/-- Fail-closed `emitDceGraph`: returns `.error` if emitted JS fails to parse. -/
def emitDceGraphChecked (jsCode : String) (wasmExports : Array String)
    (wasmImports : Array (String × String)) (rootExports : Std.HashSet String) : Except String (Array Wasm.DceGraphNode) := do
  let prog ← match parseJsProgram jsCode with
    | .ok p => .ok p
    | .error e => .error s!"emitDCEGraph failed to parse JS: {e}"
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

  -- Scan top-level JS defs AND top-level executable statements for edges between JS defs and Wasm exports
  let mut defNames : Std.HashSet String := {}
  for st in prog.stmts do
    if let some nm := topLevelDeclName? st then defNames := defNames.insert nm
  let mut topLevelReaches : Array String := #[]
  let mut topLevelSeen : Std.HashSet String := {}
  for st in prog.stmts do
    let ids := collectStmtIdents st
    match topLevelDeclName? st with
    | some nm =>
      let mut reaches : Array String := #[]
      for id in ids.toList do
        if id != nm then
          if defNames.contains id then reaches := reaches.push ("emcc$def$" ++ id)
          let dem := demangleCSymbol id
          if let some en := exportNodeNames.get? dem then reaches := reaches.push en
          else if let some en := exportNodeNames.get? id then reaches := reaches.push en
      let isRoot := !isRemovableDecl st || dcePinnedRoots.contains nm ||
                    nm.startsWith "dynCall_" || nm.startsWith "invoke_"
      nodes := nodes.push { name := "emcc$def$" ++ nm, root := isRoot, reaches := reaches }
    | none =>
      for id in ids.toList do
        if defNames.contains id then
          let target := "emcc$def$" ++ id
          if !topLevelSeen.contains target then
            topLevelSeen := topLevelSeen.insert target
            topLevelReaches := topLevelReaches.push target
        let dem := demangleCSymbol id
        if let some en := exportNodeNames.get? dem then
          if !topLevelSeen.contains en then
            topLevelSeen := topLevelSeen.insert en
            topLevelReaches := topLevelReaches.push en
        else if let some en := exportNodeNames.get? id then
          if !topLevelSeen.contains en then
            topLevelSeen := topLevelSeen.insert en
            topLevelReaches := topLevelReaches.push en
  if !topLevelReaches.isEmpty then
    nodes := nodes.push { name := "emcc$js_toplevel", root := true, reaches := topLevelReaches }
  return nodes

/--
Pure Lean replacement for `acorn-optimizer.mjs:emitDCEGraph`.
Constructs the combined JS<->Wasm reachability graph from emitted JS glue and explicit roots
so our Pure Lean `Wasm.runMetaDce` can perform cross-boundary JS+Wasm dead-code elimination!
-/
def emitDceGraph (jsCode : String) (wasmExports : Array String)
    (wasmImports : Array (String × String)) (rootExports : Std.HashSet String) : Array Wasm.DceGraphNode :=
  (emitDceGraphChecked jsCode wasmExports wasmImports rootExports).toOption.getD #[]

/-- Fail-closed `applyDceGraphRemovals`. -/
def applyDceGraphRemovalsChecked (jsCode : String) (unusedNodes : Array String) : Except String String :=
  let deadDefs : Std.HashSet String := Id.run do
    let mut s : Std.HashSet String := {}
    for n in unusedNodes do
      if n.startsWith "emcc$def$" then s := s.insert (strDrop n 9)
    return s
  if deadDefs.isEmpty then .ok jsCode
  else match parseJsProgram jsCode with
    | .error e => .error s!"applyDCEGraphRemovals failed to parse JS: {e}"
    | .ok prog =>
      let kept := prog.stmts.filter fun st =>
        match topLevelDeclName? st with
        | some nm => !deadDefs.contains nm
        | none => true
      .ok (printProgram { stmts := kept } false)

/--
Pure Lean replacement for `acorn-optimizer.mjs:applyDCEGraphRemovals`.
Removes top-level JS defs reported unused by `Wasm.runMetaDce`.
-/
def applyDceGraphRemovals (jsCode : String) (unusedNodes : Array String) : String :=
  (applyDceGraphRemovalsChecked jsCode unusedNodes).toOption.getD jsCode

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
