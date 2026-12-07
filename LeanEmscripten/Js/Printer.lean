import LeanEmscripten.Js.Ast
import LeanEmscripten.Js.Manipulation

namespace LeanEmscripten.Js

private def quoteJsStr (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n" |>.replace "\r" "\\r" |>.replace "\t" "\\t") ++ "\""

mutual

partial def printLValue : JsLValue → String
  | .ident nm => nm
  | .arrayPat items =>
    "[" ++ ",".intercalate (items.toList.map fun (nmOpt, isRest) =>
      match nmOpt with
      | some nm => (if isRest then "..." else "") ++ nm
      | none => "") ++ "]"
  | .objectPat props =>
    "{" ++ ",".intercalate (props.toList.map fun (k, v) =>
      if k == v then k else s!"{k}:{v}") ++ "}"

partial def printParams (params : Array (String × Bool × Option JsExpr)) (minify : Bool) : String :=
  let sep := if minify then "," else ", "
  sep.intercalate (params.toList.map fun (nm, isRest, defOpt) =>
    let base := (if isRest then "..." else "") ++ nm
    match defOpt with
    | some d => base ++ (if minify then "=" else " = ") ++ printExpr d minify
    | none => base)

partial def printArgs (args : Array (Bool × JsExpr)) (minify : Bool) : String :=
  let sep := if minify then "," else ", "
  sep.intercalate (args.toList.map fun (isSp, e) =>
    (if isSp then "..." else "") ++ printExpr e minify)

partial def printExpr (e : JsExpr) (minify : Bool := false) : String :=
  let sp := if minify then "" else " "
  match e with
  | .num _ raw => raw
  | .str s => quoteJsStr s
  | .bool true => "true"
  | .bool false => "false"
  | .null => "null"
  | .undef => "undefined"
  | .regex pat flags => s!"/{pat}/{flags}"
  | .template parts exprs => Id.run do
    let mut out := "`"
    for i in [:parts.size] do
      let p := parts[i]!.replace "\\" "\\\\" |>.replace "`" "\\`" |>.replace "${" "\\${"
      out := out ++ p
      if let some ex := exprs[i]? then
        out := out ++ "${" ++ printExpr ex minify ++ "}"
    return out ++ "`"
  | .ident nm => nm
  | .thisExpr => "this"
  | .array elems =>
    let sep := if minify then "," else ", "
    "[" ++ sep.intercalate (elems.toList.map fun (isSp, el) =>
      (if isSp then "..." else "") ++ printExpr el minify) ++ "]"
  | .object props =>
    let sep := if minify then "," else ", "
    "{" ++ sep.intercalate (props.toList.map fun p =>
      match p with
      | .spread arg => "..." ++ printExpr arg minify
      | .prop key val isMethod isAsync =>
        if isMethod then
          match val with
          | .funcExpr _ _ _ _ raw => if !raw.isEmpty then raw else
            let kStr := match key with | .inl s => s | .inr ke => s!"[{printExpr ke minify}]"
            s!"{if isAsync then "async " else ""}{kStr}()"
          | _ => printExpr val minify
        else
          let kStr := match key with
            | .inl s => if isJsIdentifier s then s else quoteJsStr s
            | .inr ke => s!"[{printExpr ke minify}]"
          s!"{kStr}:{sp}{printExpr val minify}") ++ "}"
  | .unary op arg =>
    if op == "typeof" || op == "void" || op == "delete" then
      s!"{op} {printExpr arg minify}"
    else
      s!"{op}({printExpr arg minify})"
  | .update op isPre arg =>
    if isPre then s!"{op}{printExpr arg minify}" else s!"{printExpr arg minify}{op}"
  | .binary op lhs rhs =>
    let opSp := if op == "in" || op == "instanceof" then s!" {op} " else s!"{sp}{op}{sp}"
    s!"({printExpr lhs minify}{opSp}{printExpr rhs minify})"
  | .assign op lhs rhs =>
    s!"({printExpr lhs minify}{sp}{op}{sp}{printExpr rhs minify})"
  | .cond test cons alt =>
    s!"({printExpr test minify}{sp}?{sp}{printExpr cons minify}{sp}:{sp}{printExpr alt minify})"
  | .seq exprs =>
    let sep := if minify then "," else ", "
    "(" ++ sep.intercalate (exprs.toList.map fun x => printExpr x minify) ++ ")"
  | .member obj prop opt =>
    let oStr := match obj with
      | .funcExpr .. | .arrowExpr .. | .num .. | .unary .. | .awaitExpr .. => s!"({printExpr obj minify})"
      | _ => printExpr obj minify
    s!"{oStr}{if opt then "?." else "."}{prop}"
  | .index obj idx opt =>
    let oStr := match obj with
      | .funcExpr .. | .arrowExpr .. | .unary .. | .awaitExpr .. => s!"({printExpr obj minify})"
      | _ => printExpr obj minify
    s!"{oStr}{if opt then "?.[" else "["}{printExpr idx minify}]"
  | .call callee args opt =>
    let cStr := match callee with
      | .funcExpr .. | .arrowExpr .. | .unary .. | .awaitExpr .. => s!"({printExpr callee minify})"
      | _ => printExpr callee minify
    s!"{cStr}{if opt then "?.(" else "("}{printArgs args minify})"
  | .newExpr callee args =>
    let cStr := match callee with
      | .funcExpr .. | .arrowExpr .. | .call .. => s!"({printExpr callee minify})"
      | _ => printExpr callee minify
    s!"new {cStr}({printArgs args minify})"
  | .funcExpr nmOpt params body isAsync _ =>
    let hdr := (if isAsync then "async " else "") ++ "function" ++
      (match nmOpt with | some nm => " " ++ nm | none => "") ++
      s!"({printParams params minify})"
    let nl := if minify then "" else "\n"
    hdr ++ sp ++ "{" ++ nl ++ printStmts body minify ++ "}"
  | .arrowExpr params body isAsync _ =>
    let hdr := (if isAsync then "async " else "") ++ s!"({printParams params minify}){sp}=>{sp}"
    match body with
    | .inl ex =>
      let eStr := match ex with
        | .object .. => s!"({printExpr ex minify})"
        | _ => printExpr ex minify
      hdr ++ eStr
    | .inr bs => hdr ++ "{" ++ (if minify then "" else "\n") ++ printStmts bs minify ++ "}"
  | .awaitExpr arg => s!"await {printExpr arg minify}"
  | .rawJs code => code

partial def printStmt (s : JsStmt) (minify : Bool := false) : String :=
  let sp := if minify then "" else " "
  let nl := if minify then "" else "\n"
  match s with
  | .empty => ""
  | .exprStmt e =>
    let s := printExpr e minify
    if s.startsWith "function" || s.startsWith "async function" || s.startsWith "{" then
      s!"({s});"
    else
      s ++ ";"
  | .block stmts => "{" ++ nl ++ printStmts stmts minify ++ "}"
  | .varDecl kind decls =>
    let sep := if minify then "," else ", "
    kind ++ " " ++ sep.intercalate (decls.toList.map fun (lv, initOpt) =>
      match initOpt with
      | some e => s!"{printLValue lv}{sp}={sp}{printExpr e minify}"
      | none => printLValue lv) ++ ";"
  | .funcDecl nm params body isAsync _ =>
    let hdr := (if isAsync then "async " else "") ++ s!"function {nm}({printParams params minify})"
    hdr ++ sp ++ "{" ++ nl ++ printStmts body minify ++ "}"
  | .«if» test cons altOpt =>
    let base := s!"if{sp}({printExpr test minify}){sp}{printStmt cons minify}"
    match altOpt with
    | some alt => base ++ s!"{sp}else {printStmt alt minify}"
    | none => base
  | .«while» test body =>
    s!"while{sp}({printExpr test minify}){sp}{printStmt body minify}"
  | .doWhile body test =>
    s!"do {printStmt body minify}{sp}while{sp}({printExpr test minify});"
  | .forLoop initOpt testOpt updOpt body =>
    let iStr := match initOpt with
      | some (.inl st) =>
        let s := printStmt st minify
        if s.endsWith ";" then strDropEnd s 1 else s
      | some (.inr ex) => printExpr ex minify
      | none => ""
    let tStr := match testOpt with | some e => printExpr e minify | none => ""
    let uStr := match updOpt with | some e => printExpr e minify | none => ""
    s!"for{sp}({iStr};{sp}{tStr};{sp}{uStr}){sp}{printStmt body minify}"
  | .forIn kindOpt lv obj body =>
    let k := match kindOpt with | some s => s ++ " " | none => ""
    s!"for{sp}({k}{printLValue lv} in {printExpr obj minify}){sp}{printStmt body minify}"
  | .forOf kindOpt lv iter body =>
    let k := match kindOpt with | some s => s ++ " " | none => ""
    s!"for{sp}({k}{printLValue lv} of {printExpr iter minify}){sp}{printStmt body minify}"
  | .«return» argOpt =>
    match argOpt with
    | some e => s!"return {printExpr e minify};"
    | none => "return;"
  | .«break» lblOpt =>
    match lblOpt with | some l => s!"break {l};" | none => "break;"
  | .«continue» lblOpt =>
    match lblOpt with | some l => s!"continue {l};" | none => "continue;"
  | .«throw» arg => s!"throw {printExpr arg minify};"
  | .tryCatch tryB catchVar catchB finallyB => Id.run do
    let mut res := "try{" ++ nl ++ printStmts tryB minify ++ "}"
    if let some cb := catchB then
      let cv := match catchVar with | some v => s!"({v})" | none => ""
      res := res ++ s!"catch{cv}\{" ++ nl ++ printStmts cb minify ++ "}"
    if let some fb := finallyB then
      res := res ++ "finally{" ++ nl ++ printStmts fb minify ++ "}"
    return res
  | .«switch» disc cases =>
    let body := nl.intercalate (cases.toList.map fun (tOpt, ss) =>
      let hdr := match tOpt with | some e => s!"case {printExpr e minify}:" | none => "default:"
      hdr ++ nl ++ printStmts ss minify)
    s!"switch({printExpr disc minify})\{" ++ nl ++ body ++ "}"
  | .labeled lbl st => s!"{lbl}:{printStmt st minify}"
  | .classDecl _ raw => raw
  | .exportDecl st => "export " ++ printStmt st minify
  | .importDecl raw => raw

partial def printStmts (stmts : Array JsStmt) (minify : Bool := false) : String :=
  let sep := if minify then "" else "\n"
  sep.intercalate (stmts.toList.filterMap fun st =>
    let s := printStmt st minify
    if s.isEmpty then none else some s)

end

def printProgram (prog : JsProgram) (minify : Bool := false) : String :=
  printStmts prog.stmts minify

end LeanEmscripten.Js
