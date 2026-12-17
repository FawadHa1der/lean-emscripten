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

def defaultOptFuel : Nat := 16384

private def charAt (cs : Array Char) (idx : Nat) : Char :=
  cs.getD idx '\x00'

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
def transformExprHeapAux (fuel : Nat) (kind : HeapTransformKind) (e : JsExpr) : JsExpr :=
  match fuel with
  | 0 => e
  | fuel + 1 =>
    match e with
    | .ident nm =>
      if kind == .growableHeap && isEmscriptenHeapName nm then
        .seq #[.call (.ident "growMemViews") #[] false, .ident nm]
      else
        .ident nm
    | .index (.ident heapNm) idx opt =>
      let idx' := transformExprHeapAux fuel kind idx
      if isEmscriptenHeapName heapNm then
        match kind with
        | .unsignPointers => .index (.ident heapNm) (.binary ">>>" idx' (.num 0.0 "0")) opt
        | .growableHeap => .index (.seq #[.call (.ident "growMemViews") #[] false, .ident heapNm]) idx' opt
        | .safeHeap =>
          .index (.ident heapNm) (.call (.ident "SAFE_HEAP_INDEX") #[(false, .ident heapNm), (false, idx'), (false, .str "loading")] false) opt
        | .asanify =>
          .index (.ident heapNm) (.call (.ident "_asan_js_check_index") #[(false, .ident heapNm), (false, idx'), (false, .ident "___asan_loadN")] false) opt
        | .littleEndianHeap =>
          match littleEndianHelper? heapNm with
          | some (w, loadFn, _) =>
            .call (.ident loadFn) #[(false, .binary "*" idx' (.num (Float.ofNat w) (toString w)))] false
          | none => .index (.ident heapNm) idx' opt
      else
        .index (.ident heapNm) idx' opt
    | .assign op (.index (.ident heapNm) idx opt) rhs =>
      let idx' := transformExprHeapAux fuel kind idx
      let rhs' := transformExprHeapAux fuel kind rhs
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
      let rhs' := transformExprHeapAux fuel kind rhs
      .assign op (.ident lhsNm) rhs'
    | .call (.member (.ident "Atomics") prop false) args opt =>
      let args' := args.map fun (sp, a) => (sp, transformExprHeapAux fuel kind a)
      if kind == .littleEndianHeap then
        .call (.ident ("LE_ATOMICS_" ++ prop.toUpper)) args' opt
      else
        .call (.member (.ident "Atomics") prop false) args' opt
    | .unary op a => .unary op (transformExprHeapAux fuel kind a)
    | .update op pre a => .update op pre (transformExprHeapAux fuel kind a)
    | .binary op l r => .binary op (transformExprHeapAux fuel kind l) (transformExprHeapAux fuel kind r)
    | .assign op l r => .assign op (transformExprHeapAux fuel kind l) (transformExprHeapAux fuel kind r)
    | .cond t c a => .cond (transformExprHeapAux fuel kind t) (transformExprHeapAux fuel kind c) (transformExprHeapAux fuel kind a)
    | .seq xs => .seq (xs.map (transformExprHeapAux fuel kind))
    | .member o p opt => .member (transformExprHeapAux fuel kind o) p opt
    | .index o i opt => .index (transformExprHeapAux fuel kind o) (transformExprHeapAux fuel kind i) opt
    | .call c args opt => .call (transformExprHeapAux fuel kind c) (args.map fun (sp, a) => (sp, transformExprHeapAux fuel kind a)) opt
    | .newExpr c args => .newExpr (transformExprHeapAux fuel kind c) (args.map fun (sp, a) => (sp, transformExprHeapAux fuel kind a))
    | .array xs => .array (xs.map fun (sp, a) => (sp, transformExprHeapAux fuel kind a))
    | .object ps => .object (ps.map fun p => match p with
        | .spread a => .spread (transformExprHeapAux fuel kind a)
        | .prop k v pk ia => .prop k (transformExprHeapAux fuel kind v) pk ia)
    | .template parts exprs => .template parts (exprs.map (transformExprHeapAux fuel kind))
    | .taggedTemplate tag parts exprs =>
      .taggedTemplate (transformExprHeapAux fuel kind tag) parts (exprs.map (transformExprHeapAux fuel kind))
    | .funcExpr nm ps body ia raw => .funcExpr nm ps (body.map (transformStmtHeapAux fuel kind)) ia raw
    | .arrowExpr ps body ia raw =>
      let b' := match body with | .inl ex => .inl (transformExprHeapAux fuel kind ex) | .inr ss => .inr (ss.map (transformStmtHeapAux fuel kind))
      .arrowExpr ps b' ia raw
    | .awaitExpr a => .awaitExpr (transformExprHeapAux fuel kind a)
    | other => other

def transformStmtHeapAux (fuel : Nat) (kind : HeapTransformKind) (s : JsStmt) : JsStmt :=
  match fuel with
  | 0 => s
  | fuel + 1 =>
    match s with
    | .exprStmt e => .exprStmt (transformExprHeapAux fuel kind e)
    | .block ss => .block (ss.map (transformStmtHeapAux fuel kind))
    | .varDecl k ds =>
      .varDecl k (ds.map fun (lv, init) =>
        let skipInit :=
          (kind == .littleEndianHeap && match lv with | .ident nm => nm.startsWith "LE_ATOMICS_" | _ => false) ||
          (kind == .growableHeap && match lv with
            | .ident nm => nm == "growMemViews" || nm == "updateMemoryViews" || nm == "LE_HEAP_UPDATE"
            | _ => false)
        if skipInit then (lv, init)
        else (lv, init.map (transformExprHeapAux fuel kind)))
    | .funcDecl nm ps body ia raw =>
      let skipFn :=
        (kind == .growableHeap && (nm == "growMemViews" || nm == "updateMemoryViews" || nm == "LE_HEAP_UPDATE")) ||
        (kind == .asanify && (nm == "establishStackSpace" || nm == "_asan_js_check_index")) ||
        (kind == .safeHeap && nm == "SAFE_HEAP_INDEX") ||
        (kind == .littleEndianHeap && (nm.startsWith "LE_HEAP" || nm.startsWith "LE_ATOMICS_"))
      if skipFn then .funcDecl nm ps body ia raw
      else .funcDecl nm ps (body.map (transformStmtHeapAux fuel kind)) ia raw
    | .«if» t c a => .«if» (transformExprHeapAux fuel kind t) (transformStmtHeapAux fuel kind c) (a.map (transformStmtHeapAux fuel kind))
    | .«while» t b => .«while» (transformExprHeapAux fuel kind t) (transformStmtHeapAux fuel kind b)
    | .doWhile b t => .doWhile (transformStmtHeapAux fuel kind b) (transformExprHeapAux fuel kind t)
    | .forLoop i t u b =>
      let i' := i.map fun x => match x with | .inl st => .inl (transformStmtHeapAux fuel kind st) | .inr ex => .inr (transformExprHeapAux fuel kind ex)
      .forLoop i' (t.map (transformExprHeapAux fuel kind)) (u.map (transformExprHeapAux fuel kind)) (transformStmtHeapAux fuel kind b)
    | .forIn k lv o b => .forIn k lv (transformExprHeapAux fuel kind o) (transformStmtHeapAux fuel kind b)
    | .forOf k lv o b => .forOf k lv (transformExprHeapAux fuel kind o) (transformStmtHeapAux fuel kind b)
    | .«return» a => .«return» (a.map (transformExprHeapAux fuel kind))
    | .«throw» a => .«throw» (transformExprHeapAux fuel kind a)
    | .tryCatch tb cv cb fb =>
      .tryCatch (tb.map (transformStmtHeapAux fuel kind)) cv (cb.map (·.map (transformStmtHeapAux fuel kind))) (fb.map (·.map (transformStmtHeapAux fuel kind)))
    | .«switch» d cs => .«switch» (transformExprHeapAux fuel kind d) (cs.map fun (te, ss) => (te.map (transformExprHeapAux fuel kind), ss.map (transformStmtHeapAux fuel kind)))
    | .labeled l st => .labeled l (transformStmtHeapAux fuel kind st)
    | .exportDecl st => if kind == .growableHeap then .exportDecl st else .exportDecl (transformStmtHeapAux fuel kind st)
    | .exportDefault e => if kind == .growableHeap then .exportDefault e else .exportDefault (transformExprHeapAux fuel kind e)
    | other => other
end

def transformExprHeap (kind : HeapTransformKind) (e : JsExpr) : JsExpr :=
  transformExprHeapAux defaultOptFuel kind e

def transformStmtHeap (kind : HeapTransformKind) (s : JsStmt) : JsStmt :=
  transformStmtHeapAux defaultOptFuel kind s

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
  | .objectPat props => props.map (·.2.1)

private def renameLValue (ren : Std.HashMap String String) : JsLValue → JsLValue
  | .ident nm => .ident (ren.getD nm nm)
  | .arrayPat items => .arrayPat (items.map fun (nOpt, r, d) => (nOpt.map fun n => ren.getD n n, r, d))
  | .objectPat props => .objectPat (props.map fun (k, v, r, d) => (k, ren.getD v v, r, d))

private structure LocalScan where
  locals    : Array String := #[]
  allIdents : Std.HashSet String := {}
  isUnsafe  : Bool := false

mutual
private def scanExprLocalsAux (fuel : Nat) (st : LocalScan) (e : JsExpr) : LocalScan :=
  match fuel with
  | 0 => { st with isUnsafe := true }
  | fuel + 1 =>
    match e with
    | .ident nm =>
      let u := st.isUnsafe || nm == "eval" || nm == "with"
      { st with allIdents := st.allIdents.insert nm, isUnsafe := u }
    | .rawJs _ => { st with isUnsafe := true }
    | .unary _ a | .update _ _ a | .awaitExpr a => scanExprLocalsAux fuel st a
    | .binary _ l r | .assign _ l r => scanExprLocalsAux fuel (scanExprLocalsAux fuel st l) r
    | .cond t c a => scanExprLocalsAux fuel (scanExprLocalsAux fuel (scanExprLocalsAux fuel st t) c) a
    | .seq xs => xs.foldl (scanExprLocalsAux fuel) st
    | .member o _ _ => scanExprLocalsAux fuel st o
    | .index o i _ => scanExprLocalsAux fuel (scanExprLocalsAux fuel st o) i
    | .call c args _ => args.foldl (fun s (_, a) => scanExprLocalsAux fuel s a) (scanExprLocalsAux fuel st c)
    | .newExpr c args => args.foldl (fun s (_, a) => scanExprLocalsAux fuel s a) (scanExprLocalsAux fuel st c)
    | .array xs => xs.foldl (fun s (_, a) => scanExprLocalsAux fuel s a) st
    | .object ps => ps.foldl (fun s p => match p with
        | .spread a => scanExprLocalsAux fuel s a
        | .prop k v _ _ =>
          let s1 := match k with | .inl _ => s | .inr ke => scanExprLocalsAux fuel s ke
          scanExprLocalsAux fuel s1 v) st
    | .template _ exprs => exprs.foldl (scanExprLocalsAux fuel) st
    | .taggedTemplate tag _ exprs => exprs.foldl (scanExprLocalsAux fuel) (scanExprLocalsAux fuel st tag)
    | .funcExpr nm ps body _ _ =>
      let s0 := match nm with | some n => { st with allIdents := st.allIdents.insert n } | none => st
      let s1 := ps.foldl (fun s (n, _, d) =>
        let s' := { s with allIdents := s.allIdents.insert n }
        match d with | some ex => scanExprLocalsAux fuel s' ex | none => s') s0
      body.foldl (fun s stmt => scanStmtNestedAux fuel s stmt) s1
    | .arrowExpr ps body _ _ =>
      let s1 := ps.foldl (fun s (n, _, d) =>
        let s' := { s with allIdents := s.allIdents.insert n }
        match d with | some ex => scanExprLocalsAux fuel s' ex | none => s') st
      match body with
      | .inl ex => scanExprLocalsAux fuel s1 ex
      | .inr ss => ss.foldl (fun s stmt => scanStmtNestedAux fuel s stmt) s1
    | _ => st

private def scanStmtNestedAux (fuel : Nat) (st : LocalScan) (s : JsStmt) : LocalScan :=
  match fuel with
  | 0 => { st with isUnsafe := true }
  | fuel + 1 =>
    match s with
    | .exprStmt e => scanExprLocalsAux fuel st e
    | .block ss => ss.foldl (scanStmtNestedAux fuel) st
    | .varDecl _ ds => ds.foldl (fun s (lv, init) =>
        let s1 := (lvalueNames lv).foldl (fun acc n => { acc with allIdents := acc.allIdents.insert n }) s
        match init with | some ex => scanExprLocalsAux fuel s1 ex | none => s1) st
    | .funcDecl nm ps body _ _ =>
      let s0 := { st with allIdents := st.allIdents.insert nm }
      let s1 := ps.foldl (fun s (n, _, d) =>
        let s' := { s with allIdents := s.allIdents.insert n }
        match d with | some ex => scanExprLocalsAux fuel s' ex | none => s') s0
      body.foldl (scanStmtNestedAux fuel) s1
    | .«if» t c a =>
      let s1 := scanStmtNestedAux fuel (scanExprLocalsAux fuel st t) c
      match a with | some alt => scanStmtNestedAux fuel s1 alt | none => s1
    | .«while» t b | .doWhile b t => scanStmtNestedAux fuel (scanExprLocalsAux fuel st t) b
    | .forLoop i t u b =>
      let s1 := match i with
        | some (.inl is) => scanStmtNestedAux fuel st is
        | some (.inr ie) => scanExprLocalsAux fuel st ie
        | none => st
      let s2 := match t with | some e => scanExprLocalsAux fuel s1 e | none => s1
      let s3 := match u with | some e => scanExprLocalsAux fuel s2 e | none => s2
      scanStmtNestedAux fuel s3 b
    | .forIn _ lv o b | .forOf _ lv o b =>
      let s1 := (lvalueNames lv).foldl (fun acc n => { acc with allIdents := acc.allIdents.insert n }) st
      scanStmtNestedAux fuel (scanExprLocalsAux fuel s1 o) b
    | .«return» (some a) | .«throw» a => scanExprLocalsAux fuel st a
    | .tryCatch tb cv cb fb =>
      let s1 := tb.foldl (scanStmtNestedAux fuel) st
      let s2 := match cv with | some v => { s1 with allIdents := s1.allIdents.insert v } | none => s1
      let s3 := match cb with | some bs => bs.foldl (scanStmtNestedAux fuel) s2 | none => s2
      match fb with | some bs => bs.foldl (scanStmtNestedAux fuel) s3 | none => s3
    | .«switch» d cs =>
      cs.foldl (fun s (te, ss) =>
        let s1 := match te with | some e => scanExprLocalsAux fuel s e | none => s
        ss.foldl (scanStmtNestedAux fuel) s1) (scanExprLocalsAux fuel st d)
    | .labeled _ st' | .exportDecl st' => scanStmtNestedAux fuel st st'
    | .exportDefault e => scanExprLocalsAux fuel st e
    | .classDecl .. | .importDecl .. | .exportRaw .. => { st with isUnsafe := true }
    | _ => st

private def scanStmtLocalsAux (fuel : Nat) (st : LocalScan) (s : JsStmt) : LocalScan :=
  match fuel with
  | 0 => { st with isUnsafe := true }
  | fuel + 1 =>
    match s with
    | .exprStmt e => scanExprLocalsAux fuel st e
    | .block ss => ss.foldl (scanStmtLocalsAux fuel) st
    | .varDecl _ ds => ds.foldl (fun s (lv, init) =>
        let nms := lvalueNames lv
        let s1 := nms.foldl (fun acc n => { acc with locals := acc.locals.push n, allIdents := acc.allIdents.insert n }) s
        match init with | some ex => scanExprLocalsAux fuel s1 ex | none => s1) st
    | .funcDecl nm ps body _ _ =>
      let s0 := { st with allIdents := st.allIdents.insert nm }
      let s1 := ps.foldl (fun s (n, _, d) =>
        let s' := { s with allIdents := s.allIdents.insert n }
        match d with | some ex => scanExprLocalsAux fuel s' ex | none => s') s0
      body.foldl (scanStmtNestedAux fuel) s1
    | .«if» t c a =>
      let s1 := scanStmtLocalsAux fuel (scanExprLocalsAux fuel st t) c
      match a with | some alt => scanStmtLocalsAux fuel s1 alt | none => s1
    | .«while» t b | .doWhile b t => scanStmtLocalsAux fuel (scanExprLocalsAux fuel st t) b
    | .forLoop i t u b =>
      let s1 := match i with
        | some (.inl is) => scanStmtLocalsAux fuel st is
        | some (.inr ie) => scanExprLocalsAux fuel st ie
        | none => st
      let s2 := match t with | some e => scanExprLocalsAux fuel s1 e | none => s1
      let s3 := match u with | some e => scanExprLocalsAux fuel s2 e | none => s2
      scanStmtLocalsAux fuel s3 b
    | .forIn _ lv o b | .forOf _ lv o b =>
      let nms := lvalueNames lv
      let s1 := nms.foldl (fun acc n => { acc with locals := acc.locals.push n, allIdents := acc.allIdents.insert n }) st
      scanStmtLocalsAux fuel (scanExprLocalsAux fuel s1 o) b
    | .«return» (some a) | .«throw» a => scanExprLocalsAux fuel st a
    | .tryCatch tb cv cb fb =>
      let s1 := tb.foldl (scanStmtLocalsAux fuel) st
      let s2 := match cv with
        | some v => { s1 with locals := s1.locals.push v, allIdents := s1.allIdents.insert v }
        | none => s1
      let s3 := match cb with | some bs => bs.foldl (scanStmtLocalsAux fuel) s2 | none => s2
      match fb with | some bs => bs.foldl (scanStmtLocalsAux fuel) s3 | none => s3
    | .«switch» d cs =>
      cs.foldl (fun s (te, ss) =>
        let s1 := match te with | some e => scanExprLocalsAux fuel s e | none => s
        ss.foldl (scanStmtLocalsAux fuel) s1) (scanExprLocalsAux fuel st d)
    | .labeled _ st' | .exportDecl st' => scanStmtLocalsAux fuel st st'
    | .exportDefault e => scanExprLocalsAux fuel st e
    | .classDecl .. | .importDecl .. | .exportRaw .. => { st with isUnsafe := true }
    | _ => st
end

private def eraseKeys (ren : Std.HashMap String String) (names : Array String) : Std.HashMap String String :=
  names.foldl (fun m n => m.erase n) ren

/-- Collect all variable/function names directly declared inside a nested function body (excluding deeper functions). -/
private def collectDirectDeclaredNamesAux (fuel : Nat) (stmts : Array JsStmt) : Array String :=
  match fuel with
  | 0 => #[]
  | fuel + 1 => Id.run do
    let mut out : Array String := #[]
    for s in stmts do
      match s with
      | .varDecl _ ds =>
        for (lv, _) in ds do out := out ++ lvalueNames lv
      | .funcDecl nm .. => out := out.push nm
      | .block ss => out := out ++ collectDirectDeclaredNamesAux fuel ss
      | .«if» _ c a =>
        out := out ++ collectDirectDeclaredNamesAux fuel #[c]
        if let some alt := a then out := out ++ collectDirectDeclaredNamesAux fuel #[alt]
      | .«while» _ b | .doWhile b _ => out := out ++ collectDirectDeclaredNamesAux fuel #[b]
      | .forLoop i _ _ b =>
        if let some (.inl st) := i then out := out ++ collectDirectDeclaredNamesAux fuel #[st]
        out := out ++ collectDirectDeclaredNamesAux fuel #[b]
      | .forIn _ lv _ b | .forOf _ lv _ b =>
        out := out ++ lvalueNames lv ++ collectDirectDeclaredNamesAux fuel #[b]
      | .tryCatch tb cv cb fb =>
        out := out ++ collectDirectDeclaredNamesAux fuel tb
        if let some v := cv then out := out.push v
        if let some bs := cb then out := out ++ collectDirectDeclaredNamesAux fuel bs
        if let some bs := fb then out := out ++ collectDirectDeclaredNamesAux fuel bs
      | .«switch» _ cs =>
        for (_, ss) in cs do out := out ++ collectDirectDeclaredNamesAux fuel ss
      | .labeled _ st | .exportDecl st => out := out ++ collectDirectDeclaredNamesAux fuel #[st]
      | _ => pure ()
    return out

private def collectDirectDeclaredNames (stmts : Array JsStmt) : Array String :=
  collectDirectDeclaredNamesAux defaultOptFuel stmts

mutual
private def substExprAux (fuel : Nat) (ren : Std.HashMap String String) (e : JsExpr) : JsExpr :=
  match fuel with
  | 0 => e
  | fuel + 1 =>
    match e with
    | .ident nm => .ident (ren.getD nm nm)
    | .unary op a => .unary op (substExprAux fuel ren a)
    | .update op pre a => .update op pre (substExprAux fuel ren a)
    | .binary op l r => .binary op (substExprAux fuel ren l) (substExprAux fuel ren r)
    | .assign op l r => .assign op (substExprAux fuel ren l) (substExprAux fuel ren r)
    | .cond t c a => .cond (substExprAux fuel ren t) (substExprAux fuel ren c) (substExprAux fuel ren a)
    | .seq xs => .seq (xs.map (substExprAux fuel ren))
    | .member o p opt => .member (substExprAux fuel ren o) p opt
    | .index o i opt => .index (substExprAux fuel ren o) (substExprAux fuel ren i) opt
    | .call c args opt => .call (substExprAux fuel ren c) (args.map fun (sp, a) => (sp, substExprAux fuel ren a)) opt
    | .newExpr c args => .newExpr (substExprAux fuel ren c) (args.map fun (sp, a) => (sp, substExprAux fuel ren a))
    | .array xs => .array (xs.map fun (sp, a) => (sp, substExprAux fuel ren a))
    | .object ps => .object (ps.map fun p => match p with
        | .spread a => .spread (substExprAux fuel ren a)
        | .prop k v pk ia =>
          let k' := match k with | .inl s => .inl s | .inr ke => .inr (substExprAux fuel ren ke)
          .prop k' (substExprAux fuel ren v) pk ia)
    | .template parts exprs => .template parts (exprs.map (substExprAux fuel ren))
    | .taggedTemplate tag parts exprs =>
      .taggedTemplate (substExprAux fuel ren tag) parts (exprs.map (substExprAux fuel ren))
    | .funcExpr nm ps body ia _ =>
      let shadowed := ps.map (·.1) ++ (match nm with | some n => #[n] | none => #[]) ++ collectDirectDeclaredNames body
      let ren' := eraseKeys ren shadowed
      let ps' := ps.map fun (n, r, d) => (n, r, d.map (substExprAux fuel ren'))
      .funcExpr nm ps' (body.map (substStmtAux fuel ren')) ia ""
    | .arrowExpr ps body ia _ =>
      let bodyDecls := match body with | .inl _ => #[] | .inr ss => collectDirectDeclaredNames ss
      let ren' := eraseKeys ren (ps.map (·.1) ++ bodyDecls)
      let ps' := ps.map fun (n, r, d) => (n, r, d.map (substExprAux fuel ren'))
      let b' := match body with
        | .inl ex => .inl (substExprAux fuel ren' ex)
        | .inr ss => .inr (ss.map (substStmtAux fuel ren'))
      .arrowExpr ps' b' ia ""
    | .awaitExpr a => .awaitExpr (substExprAux fuel ren a)
    | other => other

private def substStmtAux (fuel : Nat) (ren : Std.HashMap String String) (s : JsStmt) : JsStmt :=
  match fuel with
  | 0 => s
  | fuel + 1 =>
    match s with
    | .exprStmt e => .exprStmt (substExprAux fuel ren e)
    | .block ss => .block (ss.map (substStmtAux fuel ren))
    | .varDecl k ds => .varDecl k (ds.map fun (lv, init) => (renameLValue ren lv, init.map (substExprAux fuel ren)))
    | .funcDecl nm ps body ia _ =>
      let ren' := eraseKeys ren ((ps.map (·.1) |>.push nm) ++ collectDirectDeclaredNames body)
      let ps' := ps.map fun (n, r, d) => (n, r, d.map (substExprAux fuel ren'))
      .funcDecl nm ps' (body.map (substStmtAux fuel ren')) ia ""
    | .«if» t c a => .«if» (substExprAux fuel ren t) (substStmtAux fuel ren c) (a.map (substStmtAux fuel ren))
    | .«while» t b => .«while» (substExprAux fuel ren t) (substStmtAux fuel ren b)
    | .doWhile b t => .doWhile (substStmtAux fuel ren b) (substExprAux fuel ren t)
    | .forLoop i t u b =>
      let i' := i.map fun x => match x with | .inl st => .inl (substStmtAux fuel ren st) | .inr ex => .inr (substExprAux fuel ren ex)
      .forLoop i' (t.map (substExprAux fuel ren)) (u.map (substExprAux fuel ren)) (substStmtAux fuel ren b)
    | .forIn k lv o b => .forIn k (renameLValue ren lv) (substExprAux fuel ren o) (substStmtAux fuel ren b)
    | .forOf k lv o b => .forOf k (renameLValue ren lv) (substExprAux fuel ren o) (substStmtAux fuel ren b)
    | .«return» a => .«return» (a.map (substExprAux fuel ren))
    | .«throw» a => .«throw» (substExprAux fuel ren a)
    | .tryCatch tb cv cb fb =>
      .tryCatch (tb.map (substStmtAux fuel ren)) (cv.map fun v => ren.getD v v)
        (cb.map (·.map (substStmtAux fuel ren))) (fb.map (·.map (substStmtAux fuel ren)))
    | .«switch» d cs =>
      .«switch» (substExprAux fuel ren d) (cs.map fun (te, ss) => (te.map (substExprAux fuel ren), ss.map (substStmtAux fuel ren)))
    | .labeled l st => .labeled l (substStmtAux fuel ren st)
    | .exportDecl st => .exportDecl (substStmtAux fuel ren st)
    | .exportDefault e => .exportDefault (substExprAux fuel ren e)
    | other => other
end

private def buildLocalRenameMap (ps : Array (String × Bool × Option JsExpr)) (body : Array JsStmt)
    (extraFixed : Array String) (globalMap : Std.HashMap String String)
    (externs : Std.HashSet String := {}) : Option (Std.HashMap String String) := Id.run do
  let initLocals := ps.map (·.1)
  let mut scan : LocalScan := { locals := initLocals }
  for (pnm, _, defOpt) in ps do
    scan := { scan with allIdents := scan.allIdents.insert pnm }
    if let some d := defOpt then scan := scanExprLocalsAux defaultOptFuel scan d
  for stmt in body do
    scan := scanStmtLocalsAux defaultOptFuel scan stmt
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
      let ps' := ps.map fun (pnm, isRest, defOpt) => (ren.getD pnm pnm, isRest, defOpt.map (substExprAux defaultOptFuel ren))
      let body' := body.map (substStmtAux defaultOptFuel ren)
      .funcDecl nm ps' body' isAsync ""
  | .varDecl kind #[(.ident nm, some (.funcExpr fnOpt ps body isAsync _))] =>
    let fixed := match fnOpt with | some fn => #[nm, fn] | none => #[nm]
    match buildLocalRenameMap ps body fixed globalMap externs with
    | none => st
    | some ren =>
      let ps' := ps.map fun (pnm, isRest, defOpt) => (ren.getD pnm pnm, isRest, defOpt.map (substExprAux defaultOptFuel ren))
      let body' := body.map (substStmtAux defaultOptFuel ren)
      .varDecl kind #[(.ident nm, some (.funcExpr fnOpt ps' body' isAsync ""))]
  | .varDecl kind #[(.ident nm, some (.arrowExpr ps (.inr body) isAsync _))] =>
    match buildLocalRenameMap ps body #[nm] globalMap externs with
    | none => st
    | some ren =>
      let ps' := ps.map fun (pnm, isRest, defOpt) => (ren.getD pnm pnm, isRest, defOpt.map (substExprAux defaultOptFuel ren))
      let body' := body.map (substStmtAux defaultOptFuel ren)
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
private def hasHoistedDeclAux (fuel : Nat) (s : JsStmt) : Bool :=
  match fuel with
  | 0 => true -- conservative on fuel exhaustion
  | fuel + 1 =>
    match s with
    | .varDecl "var" _ => true
    | .funcDecl .. => true
    | .block ss => ss.any (hasHoistedDeclAux fuel)
    | .«if» _ c a => hasHoistedDeclAux fuel c || (a.map (hasHoistedDeclAux fuel) |>.getD false)
    | .«while» _ b | .doWhile b _ | .forIn _ _ _ b | .forOf _ _ _ b | .labeled _ b => hasHoistedDeclAux fuel b
    | .forLoop i _ _ b =>
      (match i with | some (.inl st) => hasHoistedDeclAux fuel st | _ => false) || hasHoistedDeclAux fuel b
    | .tryCatch tb _ cb fb =>
      tb.any (hasHoistedDeclAux fuel) || (cb.map (·.any (hasHoistedDeclAux fuel)) |>.getD false) || (fb.map (·.any (hasHoistedDeclAux fuel)) |>.getD false)
    | .«switch» _ cs => cs.any fun (_, ss) => ss.any (hasHoistedDeclAux fuel)
    | _ => false

private def hasHoistedDecl (s : JsStmt) : Bool :=
  hasHoistedDeclAux defaultOptFuel s

private def hasLexicalDecl : JsStmt → Bool
  | .varDecl "let" _ | .varDecl "const" _ | .classDecl .. => true
  | _ => false

mutual
def simplifyJsExprAux (fuel : Nat) (e : JsExpr) : JsExpr :=
  match fuel with
  | 0 => e
  | fuel + 1 =>
    match e with
    | .unary op a =>
      let a' := simplifyJsExprAux fuel a
      if op == "!" then
        match jsConstTruthy? a' with
        | some b => .bool (!b)
        | none => .unary "!" a'
      else if op == "-" then
        match jsIntLit? a' with
        | some v => if v == 0 then .num 0.0 "0" else .unary "-" a'
        | none => .unary "-" a'
      else .unary op a'
    | .update op pre a => .update op pre (simplifyJsExprAux fuel a)
    | .binary op l r =>
      let l' := simplifyJsExprAux fuel l
      let r' := simplifyJsExprAux fuel r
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
    | .assign op l r => .assign op (simplifyJsExprAux fuel l) (simplifyJsExprAux fuel r)
    | .cond t c a =>
      let t' := simplifyJsExprAux fuel t
      let c' := simplifyJsExprAux fuel c
      let a' := simplifyJsExprAux fuel a
      match jsConstTruthy? t' with
      | some true => c'
      | some false => a'
      | none => .cond t' c' a'
    | .seq xs => .seq (xs.map (simplifyJsExprAux fuel))
    | .member o p opt => .member (simplifyJsExprAux fuel o) p opt
    | .index o i opt => .index (simplifyJsExprAux fuel o) (simplifyJsExprAux fuel i) opt
    | .call c args opt => .call (simplifyJsExprAux fuel c) (args.map fun (sp, a) => (sp, simplifyJsExprAux fuel a)) opt
    | .newExpr c args => .newExpr (simplifyJsExprAux fuel c) (args.map fun (sp, a) => (sp, simplifyJsExprAux fuel a))
    | .array xs => .array (xs.map fun (sp, a) => (sp, simplifyJsExprAux fuel a))
    | .object ps => .object (ps.map fun p => match p with
        | .spread a => .spread (simplifyJsExprAux fuel a)
        | .prop k v pk ia =>
          let k' := match k with | .inl s => .inl s | .inr ke => .inr (simplifyJsExprAux fuel ke)
          .prop k' (simplifyJsExprAux fuel v) pk ia)
    | .template parts exprs => .template parts (exprs.map (simplifyJsExprAux fuel))
    | .taggedTemplate tag parts exprs =>
      .taggedTemplate (simplifyJsExprAux fuel tag) parts (exprs.map (simplifyJsExprAux fuel))
    | .funcExpr nm ps body ia raw =>
      let ps' := ps.map fun (n, r, d) => (n, r, d.map (simplifyJsExprAux fuel))
      let body' := simplifyJsStmtsAux fuel body
      let raw' := if raw.isEmpty then "" else if body'.size == body.size then raw else ""
      .funcExpr nm ps' body' ia raw'
    | .arrowExpr ps body ia _ =>
      let ps' := ps.map fun (n, r, d) => (n, r, d.map (simplifyJsExprAux fuel))
      let b' := match body with
        | .inl ex => .inl (simplifyJsExprAux fuel ex)
        | .inr ss => .inr (simplifyJsStmtsAux fuel ss)
      .arrowExpr ps' b' ia ""
    | .awaitExpr a => .awaitExpr (simplifyJsExprAux fuel a)
    | other => other

def simplifyJsStmtsAux (fuel : Nat) (stmts : Array JsStmt) : Array JsStmt :=
  match fuel with
  | 0 => stmts
  | fuel + 1 => Id.run do
    let mut out : Array JsStmt := Array.mkEmpty stmts.size
    let mut terminated := false
    for st in stmts do
      let s' := simplifyJsStmtAux fuel st
      match s' with
      | .empty => continue
      | _ =>
        if terminated then
          if hasHoistedDecl s' then
            out := out.push s'
        else
          out := out.push s'
          match s' with
          | .«return» _ | .«throw» _ | .«break» _ | .«continue» _ => terminated := true
          | _ => pure ()
    return out

def simplifyJsStmtAux (fuel : Nat) (s : JsStmt) : JsStmt :=
  match fuel with
  | 0 => s
  | fuel + 1 =>
    match s with
    | .exprStmt e => .exprStmt (simplifyJsExprAux fuel e)
    | .block ss =>
      let ss' := simplifyJsStmtsAux fuel ss
      match ss'.toList with
      | [] => .empty
      | [single] => if !hasLexicalDecl single then single else .block ss'
      | _ => .block ss'
    | .varDecl k ds => .varDecl k (ds.map fun (lv, init) => (lv, init.map (simplifyJsExprAux fuel)))
    | .funcDecl nm ps body ia _ =>
      let ps' := ps.map fun (n, r, d) => (n, r, d.map (simplifyJsExprAux fuel))
      .funcDecl nm ps' (simplifyJsStmtsAux fuel body) ia ""
    | .«if» t c a =>
      let t' := simplifyJsExprAux fuel t
      let c' := simplifyJsStmtAux fuel c
      let a' := a.map (simplifyJsStmtAux fuel)
      match jsConstTruthy? t' with
      | some true =>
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
      let t' := simplifyJsExprAux fuel t
      let b' := simplifyJsStmtAux fuel b
      match jsConstTruthy? t' with
      | some false => if hasHoistedDecl b' then .«while» t' b' else .empty
      | _ => .«while» t' b'
    | .doWhile b t => .doWhile (simplifyJsStmtAux fuel b) (simplifyJsExprAux fuel t)
    | .forLoop i t u b =>
      let i' := i.map fun x => match x with | .inl st => .inl (simplifyJsStmtAux fuel st) | .inr ex => .inr (simplifyJsExprAux fuel ex)
      .forLoop i' (t.map (simplifyJsExprAux fuel)) (u.map (simplifyJsExprAux fuel)) (simplifyJsStmtAux fuel b)
    | .forIn k lv o b => .forIn k lv (simplifyJsExprAux fuel o) (simplifyJsStmtAux fuel b)
    | .forOf k lv o b => .forOf k lv (simplifyJsExprAux fuel o) (simplifyJsStmtAux fuel b)
    | .«return» a => .«return» (a.map (simplifyJsExprAux fuel))
    | .«throw» a => .«throw» (simplifyJsExprAux fuel a)
    | .tryCatch tb cv cb fb =>
      .tryCatch (simplifyJsStmtsAux fuel tb) cv (cb.map (simplifyJsStmtsAux fuel)) (fb.map (simplifyJsStmtsAux fuel))
    | .«switch» d cs =>
      .«switch» (simplifyJsExprAux fuel d) (cs.map fun (te, ss) => (te.map (simplifyJsExprAux fuel), simplifyJsStmtsAux fuel ss))
    | .labeled l st => .labeled l (simplifyJsStmtAux fuel st)
    | .exportDecl st => .exportDecl (simplifyJsStmtAux fuel st)
    | .exportDefault e => .exportDefault (simplifyJsExprAux fuel e)
    | other => other
end

def simplifyJsExpr (e : JsExpr) : JsExpr := simplifyJsExprAux defaultOptFuel e
def simplifyJsStmts (stmts : Array JsStmt) : Array JsStmt := simplifyJsStmtsAux defaultOptFuel stmts
def simplifyJsStmt (s : JsStmt) : JsStmt := simplifyJsStmtAux defaultOptFuel s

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

/-- Fail-closed AST-based JS minifier (replaces raw-string whitespace minifier in `-O2`/`-O3`, #47/#48). -/
def minifyJsAstChecked (jsCode : String) : Except String String :=
  match parseJsProgram jsCode with
  | .error e => .error s!"minifyJsAst failed to parse JS: {e}"
  | .ok prog =>
    let simp := simplifyJsProgram prog
    let printed := printJsMinified simp
    match parseJsProgram printed with
    | .ok _ => .ok printed
    | .error e => .error s!"minifyJsAst round-trip verification failed: {e}"

/--
Collect all identifier names referenced in a `JsStmt` (including `${...}` template interpolations),
used by `JSDCE`/`AJSDCE` and `emitDCEGraph`.
-/
private def collectIdentsInJsAux (fuel : Nat) (src : String) : Std.HashSet String :=
  match fuel with
  | 0 => {}
  | fuel + 1 => Id.run do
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
          if charAt cs i == '\\' && i + 1 < n then i := i + 2
          else if charAt cs i == '$' && i + 1 < n && charAt cs (i + 1) == '{' then
            i := i + 2
            let start := i
            let mut depth : Nat := 1
            while i < n && depth > 0 do
              if charAt cs i == '\\' && i + 1 < n then i := i + 2
              else if charAt cs i == '{' then depth := depth + 1; i := i + 1
              else if charAt cs i == '}' then depth := depth - 1; i := i + 1
              else i := i + 1
            let endIdx := if depth == 0 && i > start then i - 1 else i
            let sub := String.ofList (cs.extract start endIdx).toList
            for nm in (collectIdentsInJsAux fuel sub).toList do ids := ids.insert nm
          else i := i + 1
      | _ => pure ()
    return ids

private def collectStmtIdents (stmt : JsStmt) : Std.HashSet String :=
  collectIdentsInJsAux 64 (printStmt stmt false)

/-- Extract declared top-level symbol name if a statement is a simple `function foo(...)` or `var foo = ...`. -/
private def topLevelDeclName? : JsStmt → Option String
  | .funcDecl nm .. => some nm
  | .varDecl _ #[(.ident nm, _)] => some nm
  | _ => none

/-- Recursively check whether a JS expression is guaranteed side-effect-free (safe for DCE). -/
private def isPureJsExprAux (fuel : Nat) (e : JsExpr) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match e with
    | .num .. | .str _ | .bool _ | .null | .undef | .regex .. | .ident _ | .thisExpr => true
    | .funcExpr .. | .arrowExpr .. => true
    | .array xs => xs.all fun (sp, el) => !sp && isPureJsExprAux fuel el
    | .object ps => ps.all fun p => match p with
      | .spread _ => false
      | .prop (.inl _) v _ _ => isPureJsExprAux fuel v
      | .prop (.inr ke) v _ _ => isPureJsExprAux fuel ke && isPureJsExprAux fuel v
    | .unary op a => (op == "!" || op == "~" || op == "+" || op == "-" || op == "typeof" || op == "void") && isPureJsExprAux fuel a
    | .binary op l r => (op != "in" && op != "instanceof") && isPureJsExprAux fuel l && isPureJsExprAux fuel r
    | .cond t c a => isPureJsExprAux fuel t && isPureJsExprAux fuel c && isPureJsExprAux fuel a
    | _ => false

/-- Check whether a top-level statement is pure/removable when unreferenced (`AJSDCE` / `JSDCE`). -/
private def isRemovableDecl : JsStmt → Bool
  | .funcDecl .. => true
  | .varDecl _ #[(.ident _, none)] => true
  | .varDecl _ #[(.ident _, some init)] => isPureJsExprAux defaultOptFuel init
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
    for st in stmts do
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
    for tk in toks do
      match tk.kind with
      | .ident nm =>
        if !jsReservedNames.contains nm then
          out := out.insert nm
      | .str sval _ =>
        if isJsIdentifier sval && !jsReservedNames.contains sval then
          out := out.insert sval
      | _ => pure ()
  return out

private def exprAstSizeAux (fuel : Nat) (e : JsExpr) : Nat :=
  match fuel with
  | 0 => 1000
  | fuel + 1 =>
    match e with
    | .unary _ a | .update _ _ a | .awaitExpr a => 1 + exprAstSizeAux fuel a
    | .binary _ l r | .assign _ l r => 1 + exprAstSizeAux fuel l + exprAstSizeAux fuel r
    | .cond t c a => 1 + exprAstSizeAux fuel t + exprAstSizeAux fuel c + exprAstSizeAux fuel a
    | .member o _ _ => 1 + exprAstSizeAux fuel o
    | .index o i _ => 1 + exprAstSizeAux fuel o + exprAstSizeAux fuel i
    | .call c args _ => args.foldl (init := 1 + exprAstSizeAux fuel c) fun acc (_, ex) => acc + exprAstSizeAux fuel ex
    | .array xs => xs.foldl (init := 1) fun acc (_, ex) => acc + exprAstSizeAux fuel ex
    | _ => 1

private def countIdentUsesAux (fuel : Nat) (nm : String) (e : JsExpr) : Nat :=
  match fuel with
  | 0 => 2
  | fuel + 1 =>
    match e with
    | .ident x => if x == nm then 1 else 0
    | .unary _ a | .update _ _ a | .awaitExpr a => countIdentUsesAux fuel nm a
    | .binary _ l r | .assign _ l r => countIdentUsesAux fuel nm l + countIdentUsesAux fuel nm r
    | .cond t c a => countIdentUsesAux fuel nm t + countIdentUsesAux fuel nm c + countIdentUsesAux fuel nm a
    | .member o _ _ => countIdentUsesAux fuel nm o
    | .index o i _ => countIdentUsesAux fuel nm o + countIdentUsesAux fuel nm i
    | .call c args _ => args.foldl (init := countIdentUsesAux fuel nm c) fun acc (_, ex) => acc + countIdentUsesAux fuel nm ex
    | .newExpr c args => args.foldl (init := countIdentUsesAux fuel nm c) fun acc (_, ex) => acc + countIdentUsesAux fuel nm ex
    | .array xs => xs.foldl (init := 0) fun acc (_, ex) => acc + countIdentUsesAux fuel nm ex
    | .object ps => ps.foldl (init := 0) fun acc p => match p with
        | .spread a => acc + countIdentUsesAux fuel nm a
        | .prop (.inl _) v _ _ => acc + countIdentUsesAux fuel nm v
        | .prop (.inr ke) v _ _ => acc + countIdentUsesAux fuel nm ke + countIdentUsesAux fuel nm v
    | .seq xs => xs.foldl (init := 0) fun acc ex => acc + countIdentUsesAux fuel nm ex
    | .template _ xs => xs.foldl (init := 0) fun acc ex => acc + countIdentUsesAux fuel nm ex
    | .taggedTemplate tag _ xs => xs.foldl (init := countIdentUsesAux fuel nm tag) fun acc ex => acc + countIdentUsesAux fuel nm ex
    | _ => 0

private def isInlineableBodyExprAux (fuel : Nat) (fnName : String) (e : JsExpr) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match e with
    | .num .. | .str _ | .bool _ | .null | .undef => true
    | .ident x => x != fnName && x != "arguments" && x != "eval"
    | .unary op a => (op == "!" || op == "~" || op == "+" || op == "-" || op == "typeof" || op == "void") && isInlineableBodyExprAux fuel fnName a
    | .binary op l r => (op != "in" && op != "instanceof") && isInlineableBodyExprAux fuel fnName l && isInlineableBodyExprAux fuel fnName r
    | .cond t c a => isInlineableBodyExprAux fuel fnName t && isInlineableBodyExprAux fuel fnName c && isInlineableBodyExprAux fuel fnName a
    | .member o _ false => isInlineableBodyExprAux fuel fnName o
    | .index o i false => isInlineableBodyExprAux fuel fnName o && isInlineableBodyExprAux fuel fnName i
    | _ => false

private def substExprMapAux (fuel : Nat) (env : Std.HashMap String JsExpr) (e : JsExpr) : JsExpr :=
  match fuel with
  | 0 => e
  | fuel + 1 =>
    match e with
    | .ident x => env.getD x (.ident x)
    | .unary op a => .unary op (substExprMapAux fuel env a)
    | .binary op l r => .binary op (substExprMapAux fuel env l) (substExprMapAux fuel env r)
    | .cond t c a => .cond (substExprMapAux fuel env t) (substExprMapAux fuel env c) (substExprMapAux fuel env a)
    | .member o p opt => .member (substExprMapAux fuel env o) p opt
    | .index o i opt => .index (substExprMapAux fuel env o) (substExprMapAux fuel env i) opt
    | other => other

mutual
private def inlineCallsInExprAux (fuel : Nat) (helpers : Std.HashMap String (Array String × JsExpr)) (e : JsExpr) : JsExpr :=
  match fuel with
  | 0 => e
  | fuel + 1 =>
    match e with
    | .call (.ident fn) args false =>
      let args' := args.map fun (sp, a) => (sp, inlineCallsInExprAux fuel helpers a)
      match helpers.get? fn with
      | some (ps, bodyExpr) =>
        if args'.size == ps.size && args'.all (fun (sp, _) => !sp) then
          let env : Std.HashMap String JsExpr := Id.run do
            let mut envAcc : Std.HashMap String JsExpr := {}
            for i in [:ps.size] do
              if let (some pn, some (_, av)) := (ps[i]?, args'[i]?) then
                envAcc := envAcc.insert pn av
            return envAcc
          substExprMapAux fuel env bodyExpr
        else .call (.ident fn) args' false
      | none => .call (.ident fn) args' false
    | .call c args opt => .call (inlineCallsInExprAux fuel helpers c) (args.map fun (sp, a) => (sp, inlineCallsInExprAux fuel helpers a)) opt
    | .newExpr c args => .newExpr (inlineCallsInExprAux fuel helpers c) (args.map fun (sp, a) => (sp, inlineCallsInExprAux fuel helpers a))
    | .unary op a => .unary op (inlineCallsInExprAux fuel helpers a)
    | .update op pre a => .update op pre (inlineCallsInExprAux fuel helpers a)
    | .binary op l r => .binary op (inlineCallsInExprAux fuel helpers l) (inlineCallsInExprAux fuel helpers r)
    | .assign op l r => .assign op (inlineCallsInExprAux fuel helpers l) (inlineCallsInExprAux fuel helpers r)
    | .cond t c a => .cond (inlineCallsInExprAux fuel helpers t) (inlineCallsInExprAux fuel helpers c) (inlineCallsInExprAux fuel helpers a)
    | .seq xs => .seq (xs.map (inlineCallsInExprAux fuel helpers))
    | .member o p opt => .member (inlineCallsInExprAux fuel helpers o) p opt
    | .index o i opt => .index (inlineCallsInExprAux fuel helpers o) (inlineCallsInExprAux fuel helpers i) opt
    | .array xs => .array (xs.map fun (sp, a) => (sp, inlineCallsInExprAux fuel helpers a))
    | .object ps => .object (ps.map fun p => match p with
        | .spread a => .spread (inlineCallsInExprAux fuel helpers a)
        | .prop (.inl s) v pk ia => .prop (.inl s) (inlineCallsInExprAux fuel helpers v) pk ia
        | .prop (.inr ke) v pk ia => .prop (.inr (inlineCallsInExprAux fuel helpers ke)) (inlineCallsInExprAux fuel helpers v) pk ia)
    | .template parts xs => .template parts (xs.map (inlineCallsInExprAux fuel helpers))
    | .taggedTemplate tag parts xs =>
      .taggedTemplate (inlineCallsInExprAux fuel helpers tag) parts (xs.map (inlineCallsInExprAux fuel helpers))
    | .funcExpr nm ps body ia _ =>
      let shadowed := ps.map (·.1) ++ (match nm with | some n => #[n] | none => #[]) ++ collectDirectDeclaredNames body
      let h' := shadowed.foldl (init := helpers) fun m k => m.erase k
      .funcExpr nm (ps.map fun (n, r, d) => (n, r, d.map (inlineCallsInExprAux fuel h'))) (body.map (inlineCallsInStmtAux fuel h')) ia ""
    | .arrowExpr ps body ia _ =>
      let shadowed := ps.map (·.1) ++ (match body with | .inr ss => collectDirectDeclaredNames ss | .inl _ => #[])
      let h' := shadowed.foldl (init := helpers) fun m k => m.erase k
      let b' := match body with
        | .inl ex => .inl (inlineCallsInExprAux fuel h' ex)
        | .inr ss => .inr (ss.map (inlineCallsInStmtAux fuel h'))
      .arrowExpr (ps.map fun (n, r, d) => (n, r, d.map (inlineCallsInExprAux fuel h'))) b' ia ""
    | .awaitExpr a => .awaitExpr (inlineCallsInExprAux fuel helpers a)
    | other => other

private def inlineCallsInStmtAux (fuel : Nat) (helpers : Std.HashMap String (Array String × JsExpr)) (s : JsStmt) : JsStmt :=
  match fuel with
  | 0 => s
  | fuel + 1 =>
    match s with
    | .exprStmt e => .exprStmt (inlineCallsInExprAux fuel helpers e)
    | .block ss => .block (ss.map (inlineCallsInStmtAux fuel helpers))
    | .varDecl k ds => .varDecl k (ds.map fun (lv, init) => (lv, init.map (inlineCallsInExprAux fuel helpers)))
    | .funcDecl nm ps body ia _ =>
      let shadowed := (ps.map (·.1) |>.push nm) ++ collectDirectDeclaredNames body
      let h' := shadowed.foldl (init := helpers) fun m k => m.erase k
      .funcDecl nm (ps.map fun (n, r, d) => (n, r, d.map (inlineCallsInExprAux fuel h'))) (body.map (inlineCallsInStmtAux fuel h')) ia ""
    | .«if» t c a => .«if» (inlineCallsInExprAux fuel helpers t) (inlineCallsInStmtAux fuel helpers c) (a.map (inlineCallsInStmtAux fuel helpers))
    | .«while» t b => .«while» (inlineCallsInExprAux fuel helpers t) (inlineCallsInStmtAux fuel helpers b)
    | .doWhile b t => .doWhile (inlineCallsInStmtAux fuel helpers b) (inlineCallsInExprAux fuel helpers t)
    | .forLoop i t u b =>
      let i' := i.map fun x => match x with | .inl st => .inl (inlineCallsInStmtAux fuel helpers st) | .inr ex => .inr (inlineCallsInExprAux fuel helpers ex)
      .forLoop i' (t.map (inlineCallsInExprAux fuel helpers)) (u.map (inlineCallsInExprAux fuel helpers)) (inlineCallsInStmtAux fuel helpers b)
    | .forIn k lv o b => .forIn k lv (inlineCallsInExprAux fuel helpers o) (inlineCallsInStmtAux fuel helpers b)
    | .forOf k lv o b => .forOf k lv (inlineCallsInExprAux fuel helpers o) (inlineCallsInStmtAux fuel helpers b)
    | .«return» a => .«return» (a.map (inlineCallsInExprAux fuel helpers))
    | .«throw» a => .«throw» (inlineCallsInExprAux fuel helpers a)
    | .tryCatch tb cv cb fb =>
      .tryCatch (tb.map (inlineCallsInStmtAux fuel helpers)) cv
        (cb.map (·.map (inlineCallsInStmtAux fuel helpers))) (fb.map (·.map (inlineCallsInStmtAux fuel helpers)))
    | .«switch» d cs =>
      .«switch» (inlineCallsInExprAux fuel helpers d) (cs.map fun (te, ss) => (te.map (inlineCallsInExprAux fuel helpers), ss.map (inlineCallsInStmtAux fuel helpers)))
    | .labeled l st => .labeled l (inlineCallsInStmtAux fuel helpers st)
    | .exportDecl st => .exportDecl (inlineCallsInStmtAux fuel helpers st)
    | .exportDefault e => .exportDefault (inlineCallsInExprAux fuel helpers e)
    | other => other
end

/--
Cross-function inlining of small pure single-`return` top-level JS helpers (zero side-effect duplication:
each parameter may be referenced at most once in the return expression, and externs/pinned roots are never inlined).
-/
def inlineSmallJsHelpers (prog : JsProgram) (protectedNames : Std.HashSet String := {}) : JsProgram := Id.run do
  let mut helpers : Std.HashMap String (Array String × JsExpr) := {}
  for st in prog.stmts do
    match st with
    | .funcDecl nm ps #[.«return» (some retExpr)] false _ =>
      if !dcePinnedRoots.contains nm && !protectedNames.contains nm &&
         !nm.startsWith "dynCall_" && !nm.startsWith "invoke_" &&
         ps.all (fun (_, isRest, defOpt) => !isRest && defOpt.isNone) &&
         exprAstSizeAux defaultOptFuel retExpr <= 12 && isInlineableBodyExprAux defaultOptFuel nm retExpr then
        let pNames := ps.map (·.1)
        if pNames.all (fun p => countIdentUsesAux defaultOptFuel p retExpr <= 1) then
          helpers := helpers.insert nm (pNames, retExpr)
    | _ => pure ()
  if helpers.isEmpty then return prog
  let mut safeHelpers : Std.HashMap String (Array String × JsExpr) := {}
  for (nm, (ps, body)) in helpers.toList do
    let mut usesOther := false
    for (otherNm, _) in helpers.toList do
      if countIdentUsesAux defaultOptFuel otherNm body > 0 then usesOther := true
    if !usesOther then
      safeHelpers := safeHelpers.insert nm (ps, body)
  if safeHelpers.isEmpty then return prog
  return { stmts := prog.stmts.map (inlineCallsInStmtAux defaultOptFuel safeHelpers) }

mutual
private def collectPropStatsExprAux (fuel : Nat) (propCounts : Std.HashMap String Nat) (strKeys : Std.HashSet String)
    (e : JsExpr) : Std.HashMap String Nat × Std.HashSet String :=
  match fuel with
  | 0 => (propCounts, strKeys)
  | fuel + 1 =>
    match e with
    | .str s => (propCounts, strKeys.insert s)
    | .member o p _ =>
      let (pc, sk) := collectPropStatsExprAux fuel propCounts strKeys o
      (pc.insert p (pc.getD p 0 + 1), sk)
    | .index o i _ =>
      let (pc1, sk1) := collectPropStatsExprAux fuel propCounts strKeys o
      collectPropStatsExprAux fuel pc1 sk1 i
    | .unary _ a | .update _ _ a | .awaitExpr a => collectPropStatsExprAux fuel propCounts strKeys a
    | .binary _ l r | .assign _ l r =>
      let (pc1, sk1) := collectPropStatsExprAux fuel propCounts strKeys l
      collectPropStatsExprAux fuel pc1 sk1 r
    | .cond t c a =>
      let (pc1, sk1) := collectPropStatsExprAux fuel propCounts strKeys t
      let (pc2, sk2) := collectPropStatsExprAux fuel pc1 sk1 c
      collectPropStatsExprAux fuel pc2 sk2 a
    | .seq xs | .template _ xs =>
      xs.foldl (init := (propCounts, strKeys)) fun (pc, sk) x => collectPropStatsExprAux fuel pc sk x
    | .taggedTemplate tag _ xs =>
      let (pc1, sk1) := collectPropStatsExprAux fuel propCounts strKeys tag
      xs.foldl (init := (pc1, sk1)) fun (pc, sk) x => collectPropStatsExprAux fuel pc sk x
    | .call c args _ | .newExpr c args =>
      let (pc1, sk1) := collectPropStatsExprAux fuel propCounts strKeys c
      args.foldl (init := (pc1, sk1)) fun (pc, sk) (_, x) => collectPropStatsExprAux fuel pc sk x
    | .array xs =>
      xs.foldl (init := (propCounts, strKeys)) fun (pc, sk) (_, x) => collectPropStatsExprAux fuel pc sk x
    | .object ps =>
      ps.foldl (init := (propCounts, strKeys)) fun (pc, sk) p =>
        match p with
        | .spread a => collectPropStatsExprAux fuel pc sk a
        | .prop (.inl k) v _ _ =>
          let pc' := pc.insert k (pc.getD k 0 + 1)
          collectPropStatsExprAux fuel pc' sk v
        | .prop (.inr ke) v _ _ =>
          let (pc1, sk1) := collectPropStatsExprAux fuel pc sk ke
          collectPropStatsExprAux fuel pc1 sk1 v
    | .funcExpr _ ps body _ _ =>
      let (pc1, sk1) := ps.foldl (init := (propCounts, strKeys)) fun (pc, sk) (_, _, d) =>
        match d with | some ex => collectPropStatsExprAux fuel pc sk ex | none => (pc, sk)
      body.foldl (init := (pc1, sk1)) fun (pc, sk) st => collectPropStatsStmtAux fuel pc sk st
    | .arrowExpr ps body _ _ =>
      let (pc1, sk1) := ps.foldl (init := (propCounts, strKeys)) fun (pc, sk) (_, _, d) =>
        match d with | some ex => collectPropStatsExprAux fuel pc sk ex | none => (pc, sk)
      match body with
      | .inl ex => collectPropStatsExprAux fuel pc1 sk1 ex
      | .inr ss => ss.foldl (init := (pc1, sk1)) fun (pc, sk) st => collectPropStatsStmtAux fuel pc sk st
    | _ => (propCounts, strKeys)

private def collectPropStatsStmtAux (fuel : Nat) (propCounts : Std.HashMap String Nat) (strKeys : Std.HashSet String)
    (s : JsStmt) : Std.HashMap String Nat × Std.HashSet String :=
  match fuel with
  | 0 => (propCounts, strKeys)
  | fuel + 1 =>
    match s with
    | .exprStmt e => collectPropStatsExprAux fuel propCounts strKeys e
    | .block ss => ss.foldl (init := (propCounts, strKeys)) fun (pc, sk) st => collectPropStatsStmtAux fuel pc sk st
    | .varDecl _ ds => ds.foldl (init := (propCounts, strKeys)) fun (pc, sk) (_, init) =>
        match init with | some ex => collectPropStatsExprAux fuel pc sk ex | none => (pc, sk)
    | .funcDecl _ ps body _ _ =>
      let (pc1, sk1) := ps.foldl (init := (propCounts, strKeys)) fun (pc, sk) (_, _, d) =>
        match d with | some ex => collectPropStatsExprAux fuel pc sk ex | none => (pc, sk)
      body.foldl (init := (pc1, sk1)) fun (pc, sk) st => collectPropStatsStmtAux fuel pc sk st
    | .«if» t c a =>
      let (pc1, sk1) := collectPropStatsExprAux fuel propCounts strKeys t
      let (pc2, sk2) := collectPropStatsStmtAux fuel pc1 sk1 c
      match a with | some alt => collectPropStatsStmtAux fuel pc2 sk2 alt | none => (pc2, sk2)
    | .«while» t b | .doWhile b t =>
      let (pc1, sk1) := collectPropStatsExprAux fuel propCounts strKeys t
      collectPropStatsStmtAux fuel pc1 sk1 b
    | .forLoop i t u b =>
      let (pc1, sk1) := match i with
        | some (.inl st) => collectPropStatsStmtAux fuel propCounts strKeys st
        | some (.inr ex) => collectPropStatsExprAux fuel propCounts strKeys ex
        | none => (propCounts, strKeys)
      let (pc2, sk2) := match t with | some ex => collectPropStatsExprAux fuel pc1 sk1 ex | none => (pc1, sk1)
      let (pc3, sk3) := match u with | some ex => collectPropStatsExprAux fuel pc2 sk2 ex | none => (pc2, sk2)
      collectPropStatsStmtAux fuel pc3 sk3 b
    | .forIn _ _ o b | .forOf _ _ o b =>
      let (pc1, sk1) := collectPropStatsExprAux fuel propCounts strKeys o
      collectPropStatsStmtAux fuel pc1 sk1 b
    | .«return» a => match a with | some ex => collectPropStatsExprAux fuel propCounts strKeys ex | none => (propCounts, strKeys)
    | .«throw» a => collectPropStatsExprAux fuel propCounts strKeys a
    | .tryCatch tb _ cb fb =>
      let (pc1, sk1) := tb.foldl (init := (propCounts, strKeys)) fun (pc, sk) st => collectPropStatsStmtAux fuel pc sk st
      let (pc2, sk2) := match cb with
        | some ss => ss.foldl (init := (pc1, sk1)) fun (pc, sk) st => collectPropStatsStmtAux fuel pc sk st
        | none => (pc1, sk1)
      match fb with
      | some ss => ss.foldl (init := (pc2, sk2)) fun (pc, sk) st => collectPropStatsStmtAux fuel pc sk st
      | none => (pc2, sk2)
    | .«switch» d cs =>
      let (pc1, sk1) := collectPropStatsExprAux fuel propCounts strKeys d
      cs.foldl (init := (pc1, sk1)) fun (pc, sk) (te, ss) =>
        let (pc2, sk2) := match te with | some ex => collectPropStatsExprAux fuel pc sk ex | none => (pc, sk)
        ss.foldl (init := (pc2, sk2)) fun (p3, s3) st => collectPropStatsStmtAux fuel p3 s3 st
    | .labeled _ st | .exportDecl st => collectPropStatsStmtAux fuel propCounts strKeys st
    | .exportDefault e => collectPropStatsExprAux fuel propCounts strKeys e
    | _ => (propCounts, strKeys)
end

mutual
private def renamePropsExprAux (fuel : Nat) (pm : Std.HashMap String String) (e : JsExpr) : JsExpr :=
  match fuel with
  | 0 => e
  | fuel + 1 =>
    match e with
    | .member o p opt => .member (renamePropsExprAux fuel pm o) (pm.getD p p) opt
    | .index o i opt => .index (renamePropsExprAux fuel pm o) (renamePropsExprAux fuel pm i) opt
    | .unary op a => .unary op (renamePropsExprAux fuel pm a)
    | .update op pre a => .update op pre (renamePropsExprAux fuel pm a)
    | .binary op l r => .binary op (renamePropsExprAux fuel pm l) (renamePropsExprAux fuel pm r)
    | .assign op l r => .assign op (renamePropsExprAux fuel pm l) (renamePropsExprAux fuel pm r)
    | .cond t c a => .cond (renamePropsExprAux fuel pm t) (renamePropsExprAux fuel pm c) (renamePropsExprAux fuel pm a)
    | .seq xs => .seq (xs.map (renamePropsExprAux fuel pm))
    | .call c args opt => .call (renamePropsExprAux fuel pm c) (args.map fun (sp, a) => (sp, renamePropsExprAux fuel pm a)) opt
    | .newExpr c args => .newExpr (renamePropsExprAux fuel pm c) (args.map fun (sp, a) => (sp, renamePropsExprAux fuel pm a))
    | .array xs => .array (xs.map fun (sp, a) => (sp, renamePropsExprAux fuel pm a))
    | .object ps => .object (ps.map fun p => match p with
        | .spread a => .spread (renamePropsExprAux fuel pm a)
        | .prop (.inl k) v pk ia => .prop (.inl (pm.getD k k)) (renamePropsExprAux fuel pm v) pk ia
        | .prop (.inr ke) v pk ia => .prop (.inr (renamePropsExprAux fuel pm ke)) (renamePropsExprAux fuel pm v) pk ia)
    | .template parts xs => .template parts (xs.map (renamePropsExprAux fuel pm))
    | .taggedTemplate tag parts xs =>
      .taggedTemplate (renamePropsExprAux fuel pm tag) parts (xs.map (renamePropsExprAux fuel pm))
    | .funcExpr nm ps body ia _ =>
      .funcExpr nm (ps.map fun (n, r, d) => (n, r, d.map (renamePropsExprAux fuel pm))) (body.map (renamePropsStmtAux fuel pm)) ia ""
    | .arrowExpr ps body ia _ =>
      let b' := match body with | .inl ex => .inl (renamePropsExprAux fuel pm ex) | .inr ss => .inr (ss.map (renamePropsStmtAux fuel pm))
      .arrowExpr (ps.map fun (n, r, d) => (n, r, d.map (renamePropsExprAux fuel pm))) b' ia ""
    | .awaitExpr a => .awaitExpr (renamePropsExprAux fuel pm a)
    | other => other

private def renamePropsStmtAux (fuel : Nat) (pm : Std.HashMap String String) (s : JsStmt) : JsStmt :=
  match fuel with
  | 0 => s
  | fuel + 1 =>
    match s with
    | .exprStmt e => .exprStmt (renamePropsExprAux fuel pm e)
    | .block ss => .block (ss.map (renamePropsStmtAux fuel pm))
    | .varDecl k ds => .varDecl k (ds.map fun (lv, init) => (lv, init.map (renamePropsExprAux fuel pm)))
    | .funcDecl nm ps body ia _ =>
      .funcDecl nm (ps.map fun (n, r, d) => (n, r, d.map (renamePropsExprAux fuel pm))) (body.map (renamePropsStmtAux fuel pm)) ia ""
    | .«if» t c a => .«if» (renamePropsExprAux fuel pm t) (renamePropsStmtAux fuel pm c) (a.map (renamePropsStmtAux fuel pm))
    | .«while» t b => .«while» (renamePropsExprAux fuel pm t) (renamePropsStmtAux fuel pm b)
    | .doWhile b t => .doWhile (renamePropsStmtAux fuel pm b) (renamePropsExprAux fuel pm t)
    | .forLoop i t u b =>
      let i' := i.map fun x => match x with | .inl st => .inl (renamePropsStmtAux fuel pm st) | .inr ex => .inr (renamePropsExprAux fuel pm ex)
      .forLoop i' (t.map (renamePropsExprAux fuel pm)) (u.map (renamePropsExprAux fuel pm)) (renamePropsStmtAux fuel pm b)
    | .forIn k lv o b => .forIn k lv (renamePropsExprAux fuel pm o) (renamePropsStmtAux fuel pm b)
    | .forOf k lv o b => .forOf k lv (renamePropsExprAux fuel pm o) (renamePropsStmtAux fuel pm b)
    | .«return» a => .«return» (a.map (renamePropsExprAux fuel pm))
    | .«throw» a => .«throw» (renamePropsExprAux fuel pm a)
    | .tryCatch tb cv cb fb =>
      .tryCatch (tb.map (renamePropsStmtAux fuel pm)) cv (cb.map (·.map (renamePropsStmtAux fuel pm))) (fb.map (·.map (renamePropsStmtAux fuel pm)))
    | .«switch» d cs =>
      .«switch» (renamePropsExprAux fuel pm d) (cs.map fun (te, ss) => (te.map (renamePropsExprAux fuel pm), ss.map (renamePropsStmtAux fuel pm)))
    | .labeled l st => .labeled l (renamePropsStmtAux fuel pm st)
    | .exportDecl st => .exportDecl (renamePropsStmtAux fuel pm st)
    | .exportDefault e => .exportDefault (renamePropsExprAux fuel pm e)
    | other => other
end

/--
Safe internal property mangling (`--closure 2` advanced mode, opt-in via `-sALLOW_UNVERIFIED_CLOSURE=1`).
-/
def mangleInternalProps (prog : JsProgram) (protectedProps : Std.HashSet String := {}) : JsProgram := Id.run do
  let (propCounts, strKeys) := prog.stmts.foldl (init := ({}, {})) fun (pc, sk) st =>
    collectPropStatsStmtAux defaultOptFuel pc sk st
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
  return { stmts := prog.stmts.map (renamePropsStmtAux defaultOptFuel pm) }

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

/-- Fail-closed whole-JS optimizer & minifier (`--closure 1/2`, opt-in via `-sALLOW_UNVERIFIED_CLOSURE=1`). -/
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
    match parseJsProgram printed with
    | .ok _ => .ok printed
    | .error _ => .ok (printProgram p3 false)

/-- Pure Lean whole-JS optimizer & minifier (legacy opt-in helper). -/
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
  let mut exportNodeNames : Std.HashMap String String := {}
  for exp in wasmExports do
    let nName := "emcc$export$" ++ exp
    exportNodeNames := exportNodeNames.insert exp nName
    let isRoot := rootExports.contains exp || rootExports.contains ("_" ++ exp) ||
                  exp == "memory" || exp == "__indirect_function_table" ||
                  exp == "__wasm_call_ctors" || exp == "main" || exp == "__main_argc_argv" ||
                  exp == "_start" || exp == "_initialize"
    nodes := nodes.push { name := nName, root := isRoot, «export» := some exp }

  let mut importNodeNames : Std.HashMap String String := {}
  for (modNm, fld) in wasmImports do
    let nName := "emcc$import$" ++ fld
    importNodeNames := importNodeNames.insert fld nName
    let reaches := if strContainsSubstr jsCode fld then #["emcc$def$" ++ fld] else #[]
    nodes := nodes.push { name := nName, «import» := some (modNm, fld), reaches := reaches }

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

private def tokAt (toks : Array Token) (idx : Nat) : Token :=
  toks.getD idx { kind := .eof }

/--
Pure Lean replacement for `acorn-optimizer.mjs:applyImportAndExportNameChanges`.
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

  let scanObjLiteral (braceIdx : Nat) (keyMap : Std.HashMap String String)
      (editsAcc : Array (Nat × Nat × String)) : Nat × Array (Nat × Nat × String) := Id.run do
    let mut ed := editsAcc
    let mut j := braceIdx + 1
    let mut depth : Nat := 1
    let mut expectKey := true
    while j < n && depth > 0 do
      let tk := tokAt toks j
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
          let nextIsColon := j + 1 < n && (tokAt toks (j + 1)).kind == .punct ":"
          if nextIsColon then
            if let some newKey := keyMap.get? sval then
              let qStr := String.singleton quote
              ed := ed.push (tk.startPos, tk.endPos, qStr ++ newKey ++ qStr)
          expectKey := false
        j := j + 1
      | .ident nm =>
        if depth == 1 && expectKey then
          let nextKind := if j + 1 < n then some (tokAt toks (j + 1)).kind else none
          if nextKind == some (.punct ":") then
            if let some newKey := keyMap.get? nm then
              ed := ed.push (tk.startPos, tk.endPos, formatObjKey newKey)
          else if nextKind == some (.punct ",") || nextKind == some (.punct "}") then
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
    let tk := tokAt toks i
    match tk.kind with
    | .ident "wasmImports" =>
      if !impMap.isEmpty && i + 2 < n && (tokAt toks (i + 1)).kind == .punct "=" && (tokAt toks (i + 2)).kind == .punct "{" then
        let (nextI, ed') := scanObjLiteral (i + 2) impMap edits
        edits := ed'; i := nextI
      else
        i := i + 1
    | .ident "info" =>
      if !modMap.isEmpty && i + 2 < n && (tokAt toks (i + 1)).kind == .punct "=" && (tokAt toks (i + 2)).kind == .punct "{" then
        let (nextI, ed') := scanObjLiteral (i + 2) modMap edits
        edits := ed'; i := nextI
      else
        i := i + 1
    | .ident "wasmExports" | .ident "origExports" =>
      if !expMap.isEmpty && i + 3 < n && (tokAt toks (i + 1)).kind == .punct "[" && (tokAt toks (i + 3)).kind == .punct "]" then
        let t2 := tokAt toks (i + 2)
        if let .str oldExp quote := t2.kind then
          if let some newExp := expMap.get? oldExp then
            let qStr := String.singleton quote
            edits := edits.push (t2.startPos, t2.endPos, qStr ++ newExp ++ qStr)
            i := i + 4
            continue
      else if !expMap.isEmpty && i + 2 < n && (tokAt toks (i + 1)).kind == .punct "." then
        let t1 := tokAt toks (i + 1)
        let t2 := tokAt toks (i + 2)
        if let .ident oldExp := t2.kind then
          if let some newExp := expMap.get? oldExp then
            if isJsIdentifier newExp && !jsReservedNames.contains newExp then
              edits := edits.push (t2.startPos, t2.endPos, newExp)
            else
              edits := edits.push (t1.startPos, t2.endPos, s!"['{newExp}']")
            i := i + 3
            continue
      i := i + 1
    | _ => i := i + 1

  return applySourceEdits jsCode edits

/--
Legacy whitespace & comment minifier (retained for unit tests; `-O2`/`-O3` now uses `minifyJsAstChecked`, #47/#48).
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
    let c := charAt cs i
    if c == '\'' || c == '"' || c == '`' then
      lineStart := false
      let q := c
      out := out.push c; i := i + 1
      while i < n && charAt cs i != q do
        let ch := charAt cs i
        out := out.push ch
        if ch == '\\' && i + 1 < n then
          out := out.push (charAt cs (i + 1)); i := i + 2
        else
          i := i + 1
      if i < n then out := out.push (charAt cs i); i := i + 1
      lastNonWs := q
    else if c == '/' && i + 1 < n && charAt cs (i + 1) == '/' then
      let isDirective := i + 2 < n && charAt cs (i + 2) == '#'
      if isDirective then
        while i < n && charAt cs i != '\n' do out := out.push (charAt cs i); i := i + 1
      else
        i := i + 2
        while i < n && charAt cs i != '\n' do i := i + 1
    else if c == '/' && i + 1 < n && charAt cs (i + 1) == '*' then
      let keepLicense := i + 2 < n && charAt cs (i + 2) == '!'
      if keepLicense then
        out := out.push '/' |>.push '*'; i := i + 2
        while i + 1 < n && !(charAt cs i == '*' && charAt cs (i + 1) == '/') do
          out := out.push (charAt cs i); i := i + 1
        if i + 1 < n then out := out.push '*' |>.push '/'; i := i + 2
      else
        i := i + 2
        while i + 1 < n && !(charAt cs i == '*' && charAt cs (i + 1) == '/') do i := i + 1
        i := min n (i + 2)
    else if c == '/' && canStartRegex lastNonWs then
      lineStart := false
      out := out.push '/'; i := i + 1
      let mut inClass := false
      while i < n do
        let ch := charAt cs i
        out := out.push ch
        if ch == '\\' && i + 1 < n then
          out := out.push (charAt cs (i + 1)); i := i + 2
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
      while i < n && (charAt cs i).isAlpha do
        out := out.push (charAt cs i); i := i + 1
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
        while i < n && (charAt cs i == ' ' || charAt cs i == '\t') do i := i + 1
    else
      lineStart := false
      out := out.push c
      lastNonWs := c
      i := i + 1
  return String.ofList out.toList

end LeanEmscripten.Js
