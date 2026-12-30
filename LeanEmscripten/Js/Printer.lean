import LeanEmscripten.Js.Ast
import LeanEmscripten.Js.Manipulation

namespace LeanEmscripten.Js

def defaultPrintFuel : Nat := 65536

private def quoteJsStr (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n" |>.replace "\r" "\\r" |>.replace "\t" "\\t") ++ "\""

/-- Whether a space is required BEFORE binary operator `op` given the printed LHS string (#47). -/
def needsOpSpaceBefore (lhsStr op : String) : Bool :=
  op == "in" || op == "instanceof" ||
  (op == "+" && lhsStr.endsWith "+") ||
  (op == "-" && lhsStr.endsWith "-")

/-- Whether a space is required AFTER binary operator `op` given the printed RHS string (#47). -/
def needsOpSpaceAfter (op rhsStr : String) : Bool :=
  op == "in" || op == "instanceof" ||
  (op == "+" && rhsStr.startsWith "+") ||
  (op == "-" && rhsStr.startsWith "-") ||
  (op == "/" && (rhsStr.startsWith "/" || rhsStr.startsWith "*"))

/-- Join a binary operator safely so adjacent `+`/`++`, `-`/`--`, or `/`/`/` tokens never fuse (#47). -/
def joinBinOp (lhsStr op rhsStr : String) (minify : Bool) : String :=
  let pre := if !minify || needsOpSpaceBefore lhsStr op then " " else ""
  let post := if !minify || needsOpSpaceAfter op rhsStr then " " else ""
  lhsStr ++ pre ++ op ++ post ++ rhsStr

/-- Recursively check if a statement ends with an open (no-`else`) `if` statement.
    Used to wrap the `then`-branch of an `if ... else` in `{ ... }` to prevent dangling-`else` (#47). -/
def stmtEndsWithOpenIf : JsStmt → Bool
  | .«if» _ _ none => true
  | .«if» _ _ (some alt) => stmtEndsWithOpenIf alt
  | .«while» _ body => stmtEndsWithOpenIf body
  | .forLoop _ _ _ body => stmtEndsWithOpenIf body
  | .forIn _ _ _ body => stmtEndsWithOpenIf body
  | .forOf _ _ _ body => stmtEndsWithOpenIf body
  | .labeled _ body => stmtEndsWithOpenIf body
  | _ => false

private def escapeTemplatePart (p : String) : String :=
  p.replace "\\" "\\\\" |>.replace "`" "\\`" |>.replace "${" "\\${"

mutual

def printLValueAux (fuel : Nat) (lv : JsLValue) (minify : Bool := false) : String :=
  match fuel with
  | 0 => ""
  | fuel + 1 =>
    match lv with
    | .ident nm => nm
    | .arrayPat items =>
      "[" ++ ",".intercalate (items.toList.map fun (nmOpt, isRest, defOpt) =>
        match nmOpt with
        | some nm =>
          let base := (if isRest then "..." else "") ++ nm
          match defOpt with
          | some d => base ++ (if minify then "=" else " = ") ++ printExprAux fuel d minify
          | none => base
        | none => "") ++ "]"
    | .objectPat props =>
      "{" ++ ",".intercalate (props.toList.map fun (k, v, isRest, defOpt) =>
        if isRest then "..." ++ v
        else
          let base := if k == v then k else s!"{k}:{v}"
          match defOpt with
          | some d => base ++ (if minify then "=" else " = ") ++ printExprAux fuel d minify
          | none => base) ++ "}"

def printParamsAux (fuel : Nat) (params : Array (String × Bool × Option JsExpr)) (minify : Bool) : String :=
  match fuel with
  | 0 => ""
  | fuel + 1 =>
    let sep := if minify then "," else ", "
    sep.intercalate (params.toList.map fun (nm, isRest, defOpt) =>
      let base := (if isRest then "..." else "") ++ nm
      match defOpt with
      | some d => base ++ (if minify then "=" else " = ") ++ printExprAux fuel d minify
      | none => base)

def printArgsAux (fuel : Nat) (args : Array (Bool × JsExpr)) (minify : Bool) : String :=
  match fuel with
  | 0 => ""
  | fuel + 1 =>
    let sep := if minify then "," else ", "
    sep.intercalate (args.toList.map fun (isSp, e) =>
      (if isSp then "..." else "") ++ printExprAux fuel e minify)

def printTemplateBodyAux (fuel : Nat) (parts : Array String) (exprs : Array JsExpr) (minify : Bool) : String :=
  match fuel with
  | 0 => "``"
  | fuel + 1 => Id.run do
    let mut out := "`"
    for i in [:parts.size] do
      let p := escapeTemplatePart (parts.getD i "")
      out := out ++ p
      if let some ex := exprs[i]? then
        out := out ++ "${" ++ printExprAux fuel ex minify ++ "}"
    return out ++ "`"

def printExprAux (fuel : Nat) (e : JsExpr) (minify : Bool := false) : String :=
  match fuel with
  | 0 => ""
  | fuel + 1 =>
    let sp := if minify then "" else " "
    match e with
    | .num _ raw => raw
    | .str s => quoteJsStr s
    | .bool true => if minify then "!0" else "true"
    | .bool false => if minify then "!1" else "false"
    | .null => "null"
    | .undef => "undefined"
    | .regex pat flags => s!"/{pat}/{flags}"
    | .template parts exprs => printTemplateBodyAux fuel parts exprs minify
    | .taggedTemplate tag parts exprs =>
      let tStr := match tag with
        | .funcExpr .. | .arrowExpr .. | .binary .. | .assign .. | .cond .. | .unary .. | .awaitExpr .. =>
          s!"({printExprAux fuel tag minify})"
        | _ => printExprAux fuel tag minify
      tStr ++ printTemplateBodyAux fuel parts exprs minify
    | .ident nm => nm
    | .thisExpr => "this"
    | .array elems =>
      let sep := if minify then "," else ", "
      "[" ++ sep.intercalate (elems.toList.map fun (isSp, el) =>
        (if isSp then "..." else "") ++ printExprAux fuel el minify) ++ "]"
    | .object props =>
      let sep := if minify then "," else ", "
      "{" ++ sep.intercalate (props.toList.map fun p =>
        match p with
        | .spread arg => "..." ++ printExprAux fuel arg minify
        | .prop key val kind isAsync =>
          let kStr := match key with
            | .inl s => if isJsIdentifier s then s else quoteJsStr s
            | .inr ke => s!"[{printExprAux fuel ke minify}]"
          let nl := if minify then "" else "\n"
          match kind, val with
          | .get, .funcExpr _ ps body _ _ =>
            s!"get {kStr}({printParamsAux fuel ps minify}){sp}\{" ++ nl ++ printStmtsAux fuel body minify ++ "}"
          | .set, .funcExpr _ ps body _ _ =>
            s!"set {kStr}({printParamsAux fuel ps minify}){sp}\{" ++ nl ++ printStmtsAux fuel body minify ++ "}"
          | .method, .funcExpr _ ps body ia _ =>
            s!"{if isAsync || ia then "async " else ""}{kStr}({printParamsAux fuel ps minify}){sp}\{" ++ nl ++ printStmtsAux fuel body minify ++ "}"
          | _, _ =>
            s!"{kStr}:{sp}{printExprAux fuel val minify}") ++ "}"
    | .unary op arg =>
      if op == "typeof" || op == "void" || op == "delete" then
        s!"{op} {printExprAux fuel arg minify}"
      else if (op == "!" || op == "~") && match arg with
        | .ident _ | .num .. | .str _ | .null | .undef | .thisExpr | .member .. | .index .. | .call .. => true
        | _ => false then
        s!"{op}{printExprAux fuel arg minify}"
      else
        s!"{op}({printExprAux fuel arg minify})"
    | .update op isPre arg =>
      if isPre then s!"{op}{printExprAux fuel arg minify}" else s!"{printExprAux fuel arg minify}{op}"
    | .binary op lhs rhs =>
      "(" ++ joinBinOp (printExprAux fuel lhs minify) op (printExprAux fuel rhs minify) minify ++ ")"
    | .assign op lhs rhs =>
      s!"({printExprAux fuel lhs minify}{sp}{op}{sp}{printAssignRhsAux fuel rhs minify})"
    | .cond test cons alt =>
      s!"({printExprAux fuel test minify}{sp}?{sp}{printExprAux fuel cons minify}{sp}:{sp}{printExprAux fuel alt minify})"
    | .seq exprs =>
      let sep := if minify then "," else ", "
      "(" ++ sep.intercalate (exprs.toList.map fun x => printExprAux fuel x minify) ++ ")"
    | .member obj prop opt =>
      let oStr := match obj with
        | .funcExpr .. | .arrowExpr .. | .num .. | .bool .. | .unary .. | .awaitExpr .. => s!"({printExprAux fuel obj minify})"
        | _ => printExprAux fuel obj minify
      s!"{oStr}{if opt then "?." else "."}{prop}"
    | .index obj idx opt =>
      let oStr := match obj with
        | .funcExpr .. | .arrowExpr .. | .bool .. | .unary .. | .awaitExpr .. => s!"({printExprAux fuel obj minify})"
        | _ => printExprAux fuel obj minify
      s!"{oStr}{if opt then "?.[" else "["}{printExprAux fuel idx minify}]"
    | .call callee args opt =>
      let cStr := match callee with
        | .funcExpr .. | .arrowExpr .. | .bool .. | .unary .. | .awaitExpr .. => s!"({printExprAux fuel callee minify})"
        | _ => printExprAux fuel callee minify
      s!"{cStr}{if opt then "?.(" else "("}{printArgsAux fuel args minify})"
    | .newExpr callee args =>
      let cStr := match callee with
        | .funcExpr .. | .arrowExpr .. | .call .. => s!"({printExprAux fuel callee minify})"
        | _ => printExprAux fuel callee minify
      s!"new {cStr}({printArgsAux fuel args minify})"
    | .funcExpr nmOpt params body isAsync _ =>
      let hdr := (if isAsync then "async " else "") ++ "function" ++
        (match nmOpt with | some nm => " " ++ nm | none => "") ++
        s!"({printParamsAux fuel params minify})"
      let nl := if minify then "" else "\n"
      hdr ++ sp ++ "{" ++ nl ++ printStmtsAux fuel body minify ++ "}"
    | .arrowExpr params body isAsync _ =>
      let paramPart :=
        match params.toList with
        | [(nm, false, none)] => if isJsIdentifier nm then nm else s!"({nm})"
        | _ => s!"({printParamsAux fuel params minify})"
      let hdr := (if isAsync then "async " else "") ++ s!"{paramPart}{sp}=>{sp}"
      match body with
      | .inl ex =>
        let eStr := match ex with
          | .object .. => s!"({printExprAux fuel ex minify})"
          | _ => printExprAux fuel ex minify
        hdr ++ eStr
      | .inr bs => hdr ++ "{" ++ (if minify then "" else "\n") ++ printStmtsAux fuel bs minify ++ "}"
    | .awaitExpr arg => s!"await {printExprAux fuel arg minify}"
    | .rawJs code => code

def printAssignRhsAux (fuel : Nat) (e : JsExpr) (minify : Bool) : String :=
  match fuel with
  | 0 => ""
  | fuel + 1 =>
    let sp := if minify then "" else " "
    match e with
    | .assign op lhs rhs => s!"{printExprAux fuel lhs minify}{sp}{op}{sp}{printAssignRhsAux fuel rhs minify}"
    | other => printExprAux fuel other minify

def printCondTestAux (fuel : Nat) (e : JsExpr) (minify : Bool) : String :=
  match fuel with
  | 0 => ""
  | fuel + 1 =>
    match e with
    | .binary op lhs rhs =>
      if #["===", "!==", "==", "!=", "<", "<=", ">", ">="].contains op then
        joinBinOp (printExprAux fuel lhs minify) op (printExprAux fuel rhs minify) minify
      else
        printExprAux fuel e minify
    | other => printExprAux fuel other minify

def printTopExprAux (fuel : Nat) (e : JsExpr) (minify : Bool) : String :=
  match fuel with
  | 0 => ""
  | fuel + 1 =>
    let sp := if minify then "" else " "
    match e with
    | .assign op lhs rhs => s!"{printExprAux fuel lhs minify}{sp}{op}{sp}{printAssignRhsAux fuel rhs minify}"
    | .cond test cons alt => s!"{printCondTestAux fuel test minify}{sp}?{sp}{printExprAux fuel cons minify}{sp}:{sp}{printExprAux fuel alt minify}"
    | .binary op lhs rhs =>
      joinBinOp (printExprAux fuel lhs minify) op (printExprAux fuel rhs minify) minify
    | other => printExprAux fuel other minify

def printChildStmtAux (fuel : Nat) (s : JsStmt) (minify : Bool) : String :=
  match fuel with
  | 0 => ";"
  | fuel + 1 =>
    match s with
    | .empty => ";"
    | other => printStmtAux fuel other minify

def printStmtAux (fuel : Nat) (s : JsStmt) (minify : Bool := false) : String :=
  match fuel with
  | 0 => ""
  | fuel + 1 =>
    let sp := if minify then "" else " "
    let nl := if minify then "" else "\n"
    match s with
    | .empty => ""
    | .exprStmt e =>
      let s := printTopExprAux fuel e minify
      if s.startsWith "function" || s.startsWith "async function" || s.startsWith "{" then
        s!"({s});"
      else
        s ++ ";"
    | .block stmts => "{" ++ nl ++ printStmtsAux fuel stmts minify ++ "}"
    | .varDecl kind decls =>
      let sep := if minify then "," else ", "
      kind ++ " " ++ sep.intercalate (decls.toList.map fun (lv, initOpt) =>
        match initOpt with
        | some e => s!"{printLValueAux fuel lv minify}{sp}={sp}{printTopExprAux fuel e minify}"
        | none => printLValueAux fuel lv minify) ++ ";"
    | .funcDecl nm params body isAsync _ =>
      let hdr := (if isAsync then "async " else "") ++ s!"function {nm}({printParamsAux fuel params minify})"
      hdr ++ sp ++ "{" ++ nl ++ printStmtsAux fuel body minify ++ "}"
    | .«if» test cons altOpt =>
      let consStr :=
        if altOpt.isSome && stmtEndsWithOpenIf cons then
          "{" ++ printStmtAux fuel cons minify ++ "}"
        else
          printChildStmtAux fuel cons minify
      let base := s!"if{sp}({printTopExprAux fuel test minify}){sp}{consStr}"
      match altOpt with
      | some alt =>
        let altStr := printChildStmtAux fuel alt minify
        let elseSep := if altStr.startsWith "{" then sp else " "
        base ++ s!"{sp}else{elseSep}{altStr}"
      | none => base
    | .«while» test body =>
      s!"while{sp}({printTopExprAux fuel test minify}){sp}{printChildStmtAux fuel body minify}"
    | .doWhile body test =>
      s!"do {printChildStmtAux fuel body minify}{sp}while{sp}({printTopExprAux fuel test minify});"
    | .forLoop initOpt testOpt updOpt body =>
      let iStr := match initOpt with
        | some (.inl st) =>
          let s := printStmtAux fuel st minify
          if s.endsWith ";" then strDropEnd s 1 else s
        | some (.inr ex) => printTopExprAux fuel ex minify
        | none => ""
      let tStr := match testOpt with | some e => printTopExprAux fuel e minify | none => ""
      let uStr := match updOpt with | some e => printTopExprAux fuel e minify | none => ""
      s!"for{sp}({iStr};{sp}{tStr};{sp}{uStr}){sp}{printChildStmtAux fuel body minify}"
    | .forIn kindOpt lv obj body =>
      let k := match kindOpt with | some s => s ++ " " | none => ""
      s!"for{sp}({k}{printLValueAux fuel lv minify} in {printTopExprAux fuel obj minify}){sp}{printChildStmtAux fuel body minify}"
    | .forOf kindOpt lv iter body =>
      let k := match kindOpt with | some s => s ++ " " | none => ""
      s!"for{sp}({k}{printLValueAux fuel lv minify} of {printTopExprAux fuel iter minify}){sp}{printChildStmtAux fuel body minify}"
    | .«return» argOpt =>
      match argOpt with
      | some e => s!"return {printTopExprAux fuel e minify};"
      | none => "return;"
    | .«break» lblOpt =>
      match lblOpt with | some l => s!"break {l};" | none => "break;"
    | .«continue» lblOpt =>
      match lblOpt with | some l => s!"continue {l};" | none => "continue;"
    | .«throw» arg => s!"throw {printExprAux fuel arg minify};"
    | .tryCatch tryB catchVar catchB finallyB => Id.run do
      let mut res := "try{" ++ nl ++ printStmtsAux fuel tryB minify ++ "}"
      if let some cb := catchB then
        let cv := match catchVar with | some v => s!"({v})" | none => ""
        res := res ++ s!"catch{cv}\{" ++ nl ++ printStmtsAux fuel cb minify ++ "}"
      if let some fb := finallyB then
        res := res ++ "finally{" ++ nl ++ printStmtsAux fuel fb minify ++ "}"
      return res
    | .«switch» disc cases =>
      let body := nl.intercalate (cases.toList.map fun (tOpt, ss) =>
        let hdr := match tOpt with | some e => s!"case {printExprAux fuel e minify}:" | none => "default:"
        hdr ++ nl ++ printStmtsAux fuel ss minify)
      s!"switch({printExprAux fuel disc minify})\{" ++ nl ++ body ++ "}"
    | .labeled lbl st => s!"{lbl}:{printChildStmtAux fuel st minify}"
    | .classDecl _ raw => raw
    | .exportDecl st => "export " ++ printStmtAux fuel st minify
    | .exportDefault e => "export default " ++ printTopExprAux fuel e minify ++ ";"
    | .exportRaw raw =>
      let r := if raw.endsWith ";" then raw else raw ++ ";"
      "export " ++ r
    | .importDecl raw => if raw.endsWith ";" then raw else raw ++ ";"

def printStmtsAux (fuel : Nat) (stmts : Array JsStmt) (minify : Bool := false) : String :=
  match fuel with
  | 0 => ""
  | fuel + 1 =>
    if !minify then
      "\n".intercalate (stmts.toList.filterMap fun st =>
        let s := printStmtAux fuel st false
        if s.isEmpty then none else some s)
    else Id.run do
      let mut out := ""
      let mut prevEndsSep := true
      for st in stmts do
        let s := printStmtAux fuel st true
        if s.isEmpty then continue
        if !out.isEmpty && !prevEndsSep then
          out := out ++ "\n"
        out := out ++ s
        prevEndsSep := s.endsWith ";" || s.endsWith "}"
      return out

end

def printLValue (lv : JsLValue) (minify : Bool := false) : String :=
  printLValueAux defaultPrintFuel lv minify

def printParams (params : Array (String × Bool × Option JsExpr)) (minify : Bool) : String :=
  printParamsAux defaultPrintFuel params minify

def printArgs (args : Array (Bool × JsExpr)) (minify : Bool) : String :=
  printArgsAux defaultPrintFuel args minify

def printExpr (e : JsExpr) (minify : Bool := false) : String :=
  printExprAux defaultPrintFuel e minify

def printAssignRhs (e : JsExpr) (minify : Bool) : String :=
  printAssignRhsAux defaultPrintFuel e minify

def printCondTest (e : JsExpr) (minify : Bool) : String :=
  printCondTestAux defaultPrintFuel e minify

def printTopExpr (e : JsExpr) (minify : Bool) : String :=
  printTopExprAux defaultPrintFuel e minify

def printChildStmt (s : JsStmt) (minify : Bool) : String :=
  printChildStmtAux defaultPrintFuel s minify

def printStmt (s : JsStmt) (minify : Bool := false) : String :=
  printStmtAux defaultPrintFuel s minify

def printStmts (stmts : Array JsStmt) (minify : Bool := false) : String :=
  printStmtsAux defaultPrintFuel stmts minify

def printProgram (prog : JsProgram) (minify : Bool := false) : String :=
  printStmts prog.stmts minify

/-- AST-based JS minifier (replaces raw-string whitespace stripping, #47/#48). -/
def printJsMinified (prog : JsProgram) : String :=
  printProgram prog true

end LeanEmscripten.Js
