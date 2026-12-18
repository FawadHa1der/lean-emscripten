import Std.Data.HashMap

namespace LeanEmscripten.Js

/-- JavaScript lexical token with byte-offset span into original source (enables verbatim function-source extraction!). -/
inductive TokKind where
  | ident   (name : String)
  | number  (raw : String) (val : Float)
  | invalidNum (raw : String)
  | str     (val : String) (quote : Char)
  | template (raw : String)         -- full backtick template literal raw body (with ${...} evaluated at eval-time)
  | regex   (pattern : String) (flags : String)
  | kw      (word : String)
  | punct   (sym : String)
  | eof
  deriving BEq, Repr, Inhabited

structure Token where
  kind     : TokKind
  startPos : Nat := 0
  endPos   : Nat := 0
  line     : Nat := 1
  deriving BEq, Repr, Inhabited

/-- JavaScript parameter pattern (supports identifiers, default values, rest `...x`, destructuring). -/
inductive JsParam where
  | ident    (name : String) (defaultVal : Option (Thunk String) := none)
  | rest     (name : String)
  | destruct (raw : String)
  deriving Inhabited

/-- Property kind in an object literal (`{ k: v }`, `{ get k() {} }`, `{ set k(v) {} }`, `{ m() {} }`). -/
inductive JsPropKind where
  | init
  | get
  | set
  | method
  deriving BEq, Repr, Inhabited

mutual
/-- JavaScript AST Expression. -/
inductive JsExpr where
  | num        (v : Float) (raw : String)
  | str        (v : String)
  | bool       (v : Bool)
  | null
  | undef
  | regex      (pattern : String) (flags : String)
  | template   (parts : Array String) (exprs : Array JsExpr)
  | taggedTemplate (tag : JsExpr) (parts : Array String) (exprs : Array JsExpr)
  | ident      (name : String)
  | thisExpr
  | array      (elems : Array (Bool × JsExpr)) -- `(isSpread, expr)`
  | object     (props : Array JsObjProp)
  | unary      (op : String) (arg : JsExpr)
  | update     (op : String) (prefixOp : Bool) (arg : JsExpr)
  | binary     (op : String) (lhs rhs : JsExpr)
  | assign     (op : String) (lhs rhs : JsExpr)
  | cond       (test cons alt : JsExpr)
  | seq        (exprs : Array JsExpr)
  | member     (obj : JsExpr) (prop : String) (optional : Bool := false)
  | index      (obj : JsExpr) (idx : JsExpr) (optional : Bool := false)
  | call       (callee : JsExpr) (args : Array (Bool × JsExpr)) (optional : Bool := false) -- `(isSpread, expr)`
  | newExpr    (callee : JsExpr) (args : Array (Bool × JsExpr))
  | funcExpr   (name : Option String) (params : Array (String × Bool × Option JsExpr))
               (body : Array JsStmt) (isAsync : Bool) (rawSource : String)
  | arrowExpr  (params : Array (String × Bool × Option JsExpr))
               (body : Sum JsExpr (Array JsStmt)) (isAsync : Bool) (rawSource : String)
  | awaitExpr  (arg : JsExpr)
  | rawJs      (code : String)
  deriving Inhabited

/-- Object literal property entry (preserving computed keys, getters/setters, methods, spread). -/
inductive JsObjProp where
  | prop     (key : Sum String JsExpr) (val : JsExpr) (kind : JsPropKind := .init) (isAsync : Bool := false)
  | spread   (arg : JsExpr)
  deriving Inhabited

/-- JavaScript AST Statement. -/
inductive JsStmt where
  | empty
  | exprStmt   (e : JsExpr)
  | block      (stmts : Array JsStmt)
  | varDecl    (kind : String) (decls : Array (JsLValue × Option JsExpr))
  | funcDecl   (name : String) (params : Array (String × Bool × Option JsExpr))
               (body : Array JsStmt) (isAsync : Bool) (rawSource : String)
  | «if»       (test : JsExpr) (cons : JsStmt) (alt : Option JsStmt)
  | «while»    (test : JsExpr) (body : JsStmt)
  | doWhile    (body : JsStmt) (test : JsExpr)
  | forLoop    (init : Option (Sum JsStmt JsExpr)) (test : Option JsExpr)
               (update : Option JsExpr) (body : JsStmt)
  | forIn      (kind : Option String) (lhs : JsLValue) (obj : JsExpr) (body : JsStmt)
  | forOf      (kind : Option String) (lhs : JsLValue) (iter : JsExpr) (body : JsStmt)
  | «return»   (arg : Option JsExpr)
  | «break»    (label : Option String)
  | «continue» (label : Option String)
  | «throw»    (arg : JsExpr)
  | tryCatch   (tryBody : Array JsStmt) (catchVar : Option String) (catchBody : Option (Array JsStmt))
               (finallyBody : Option (Array JsStmt))
  | «switch»   (disc : JsExpr) (cases : Array (Option JsExpr × Array JsStmt))
  | labeled    (label : String) (stmt : JsStmt)
  | classDecl  (name : String) (rawSource : String)
  | exportDecl (stmt : JsStmt)
  | exportDefault (expr : JsExpr)
  | exportRaw  (rawSource : String)
  | importDecl (rawSource : String)
  deriving Inhabited

/-- Left-hand side declaration target (identifier or array/object destructuring). -/
inductive JsLValue where
  | ident       (name : String)
  | arrayPat    (names : Array (Option String × Bool × Option JsExpr)) -- `(name?, isRest, defaultVal?)`
  | objectPat   (props : Array (String × String × Bool × Option JsExpr)) -- `(propKey, localName, isRest, defaultVal?)`
  deriving Inhabited
end

/-- Parsed JavaScript program (top-level statement sequence). -/
structure JsProgram where
  stmts : Array JsStmt
  deriving Inhabited

end LeanEmscripten.Js
