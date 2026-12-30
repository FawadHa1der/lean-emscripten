import LeanEmscripten.Utils
import LeanEmscripten.Js.Ast
import LeanEmscripten.Js.Lexer

namespace LeanEmscripten.Js

def defaultParseFuel : Nat := 16384

private structure ParseState where
  srcChars : Array Char
  toks     : Array Token
  pos      : Nat := 0

abbrev ParseM := StateT ParseState (Except String)

private def charAt (cs : Array Char) (idx : Nat) : Char :=
  cs.getD idx '\x00'

private def peek (offset : Nat := 0) : ParseM Token := do
  let st ← get
  return st.toks.getD (st.pos + offset) { kind := .eof, startPos := st.srcChars.size, endPos := st.srcChars.size }

private def advance : ParseM Token := do
  let st ← get
  let t := st.toks.getD st.pos { kind := .eof, startPos := st.srcChars.size, endPos := st.srcChars.size }
  if st.pos < st.toks.size then
    set { st with pos := st.pos + 1 }
  return t

private def isAtEnd : ParseM Bool := do
  return (← peek).kind == .eof

private def matchPunct (sym : String) : ParseM Bool := do
  if (← peek).kind == .punct sym then
    let _ ← advance
    return true
  return false

private def matchKw (word : String) : ParseM Bool := do
  if (← peek).kind == .kw word then
    let _ ← advance
    return true
  return false

private def expectPunct (sym : String) : ParseM Unit := do
  let t ← peek
  if t.kind == .punct sym then
    let _ ← advance
  else
    throw s!"expected '{sym}' at line {t.line}, got {repr t.kind}"

private def expectIdentOrPropName : ParseM String := do
  let t ← advance
  match t.kind with
  | .ident nm => return nm
  | .kw w => return w
  | .str s _ => return s
  | .number raw _ => return raw
  | _ => throw s!"expected identifier/property at line {t.line}, got {repr t.kind}"

private def getSlice (startPos endPos : Nat) : ParseM String := do
  return sliceChars (← get).srcChars startPos endPos

private def lastEndPos : ParseM Nat := do
  let st ← get
  if st.pos > 0 then
    match st.toks[st.pos - 1]? with
    | some tk => return tk.endPos
    | none => return 0
  return 0

/-- Split a raw template string (inside backticks) into alternating static text parts and `${expr}` source snippets. -/
private def splitTemplateRaw (raw : String) : Array String × Array String := Id.run do
  let cs := raw.toList.toArray
  let n := cs.size
  let mut parts : Array String := #[]
  let mut exprs : Array String := #[]
  let mut cur : Array Char := #[]
  let mut i := 0
  while i < n do
    let c := charAt cs i
    if c == '\\' && i + 1 < n then
      let nxt := charAt cs (i + 1)
      match nxt with
      | 'n' => cur := cur.push '\n'
      | 'r' => cur := cur.push '\r'
      | 't' => cur := cur.push '\t'
      | '\\' => cur := cur.push '\\'
      | '`' => cur := cur.push '`'
      | '$' => cur := cur.push '$'
      | other => cur := cur.push other
      i := i + 2
    else if c == '$' && i + 1 < n && charAt cs (i + 1) == '{' then
      parts := parts.push (String.ofList cur.toList)
      cur := #[]
      i := i + 2
      let mut depth : Nat := 1
      let mut exprChars : Array Char := #[]
      while i < n && depth > 0 do
        let ch := charAt cs i
        if ch == '\'' || ch == '"' || ch == '`' then
          let q := ch
          exprChars := exprChars.push ch; i := i + 1
          while i < n && charAt cs i != q do
            if charAt cs i == '\\' && i + 1 < n then
              exprChars := exprChars.push (charAt cs i) |>.push (charAt cs (i + 1))
              i := i + 2
            else
              exprChars := exprChars.push (charAt cs i); i := i + 1
          if i < n then exprChars := exprChars.push (charAt cs i); i := i + 1
        else if ch == '{' then
          depth := depth + 1; exprChars := exprChars.push ch; i := i + 1
        else if ch == '}' then
          depth := depth - 1
          if depth > 0 then exprChars := exprChars.push ch
          i := i + 1
        else
          exprChars := exprChars.push ch; i := i + 1
      exprs := exprs.push (String.ofList exprChars.toList)
    else
      cur := cur.push c
      i := i + 1
  parts := parts.push (String.ofList cur.toList)
  return (parts, exprs)

/-- Skip a balanced `{ ... }` block (used for class bodies or skip-recovery). -/
private def skipBalancedBraces : ParseM Unit := do
  expectPunct "{"
  let mut depth : Nat := 1
  while depth > 0 && !(← isAtEnd) do
    let t ← advance
    if t.kind == .punct "{" then depth := depth + 1
    else if t.kind == .punct "}" then depth := depth - 1

/-- Check if current position `(` begins an arrow function `(...) =>` via token lookahead. -/
private def lookaheadIsArrowParams : ParseM Bool := do
  let st ← get
  let mut idx := st.pos
  if (st.toks.getD idx { kind := .eof }).kind != .punct "(" then return false
  let mut depth : Nat := 0
  while idx < st.toks.size do
    let k := (st.toks.getD idx { kind := .eof }).kind
    if k == .punct "(" then depth := depth + 1
    else if k == .punct ")" then
      depth := depth - 1
      if depth == 0 then
        return (st.toks.getD (idx + 1) { kind := .eof }).kind == .punct "=>"
    else if k == .eof then
      return false
    idx := idx + 1
  return false

private def isAssignOp : String → Bool
  | "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "**=" | "<<=" | ">>=" | ">>>="
  | "&=" | "|=" | "^=" | "&&=" | "||=" | "??=" => true
  | _ => false

private def binaryPrec : String → Option Nat
  | "??" => some 1
  | "||" => some 2
  | "&&" => some 3
  | "|"  => some 4
  | "^"  => some 5
  | "&"  => some 6
  | "==" | "!=" | "===" | "!==" => some 7
  | "<" | "<=" | ">" | ">=" | "in" | "instanceof" => some 8
  | "<<" | ">>" | ">>>" => some 9
  | "+" | "-" => some 10
  | "*" | "/" | "%" => some 11
  | "**" => some 12
  | _ => none

mutual

def parseParamsAux (fuel : Nat) : ParseM (Array (String × Bool × Option JsExpr)) := do
  match fuel with
  | 0 => throw "JS parser recursion limit exceeded in parameter list"
  | fuel + 1 =>
    expectPunct "("
    let mut params : Array (String × Bool × Option JsExpr) := #[]
    while !(← isAtEnd) && (← peek).kind != .punct ")" do
      let isRest ← matchPunct "..."
      let name ←
        if (← peek).kind == .punct "{" || (← peek).kind == .punct "[" then
          let startP := (← peek).startPos
          let openSym := match (← peek).kind with | .punct s => s | _ => "{"
          let closeSym := if openSym == "{" then "}" else "]"
          let _ ← advance
          let mut d : Nat := 1
          while d > 0 && !(← isAtEnd) do
            let tk ← advance
            if tk.kind == .punct openSym then d := d + 1
            else if tk.kind == .punct closeSym then d := d - 1
          getSlice startP (← lastEndPos)
        else
          expectIdentOrPropName
      let defVal ←
        if ← matchPunct "=" then
          some <$> parseAssignExprAux fuel
        else
          pure none
      params := params.push (name, isRest, defVal)
      if !(← matchPunct ",") then break
    expectPunct ")"
    return params

def parseArgListAux (fuel : Nat) : ParseM (Array (Bool × JsExpr)) := do
  match fuel with
  | 0 => throw "JS parser recursion limit exceeded in argument list"
  | fuel + 1 =>
    expectPunct "("
    let mut args : Array (Bool × JsExpr) := #[]
    while !(← isAtEnd) && (← peek).kind != .punct ")" do
      let isSpread ← matchPunct "..."
      let e ← parseAssignExprAux fuel
      args := args.push (isSpread, e)
      if !(← matchPunct ",") then break
    expectPunct ")"
    return args

def parseObjectLiteralAux (fuel : Nat) : ParseM JsExpr := do
  match fuel with
  | 0 => throw "JS parser recursion limit exceeded in object literal"
  | fuel + 1 =>
    expectPunct "{"
    let mut props : Array JsObjProp := #[]
    while !(← isAtEnd) && (← peek).kind != .punct "}" do
      if ← matchPunct "..." then
        let e ← parseAssignExprAux fuel
        props := props.push (.spread e)
      else
        let propStart := (← peek).startPos
        let mut isAsync := false
        if (← peek).kind == .kw "async" && (← peek 1).kind != .punct ":" && (← peek 1).kind != .punct "," && (← peek 1).kind != .punct "}" && (← peek 1).kind != .punct "(" then
          let _ ← advance
          isAsync := true
        -- Preserve getter/setter kind (`get foo() { ... }`, `set foo(v) { ... }`) (#46/#49)
        let mut propKind : JsPropKind := .init
        match (← peek).kind with
        | .ident "get" =>
          let nxt := (← peek 1).kind
          if nxt != .punct ":" && nxt != .punct "(" && nxt != .punct "," && nxt != .punct "}" then
            let _ ← advance
            propKind := .get
        | .ident "set" =>
          let nxt := (← peek 1).kind
          if nxt != .punct ":" && nxt != .punct "(" && nxt != .punct "," && nxt != .punct "}" then
            let _ ← advance
            propKind := .set
        | _ => pure ()
        let key : Sum String JsExpr ←
          if ← matchPunct "[" then
            let ke ← parseAssignExprAux fuel
            expectPunct "]"
            pure (.inr ke)
          else
            let k ← expectIdentOrPropName
            pure (.inl k)
        if (← peek).kind == .punct "(" then
          -- Shorthand method / getter / setter
          let params ← parseParamsAux fuel
          let body ← parseBlockStmtsAux fuel
          let rawSrc ← getSlice propStart (← lastEndPos)
          let fnVal := JsExpr.funcExpr (match key with | .inl s => some s | .inr _ => none) params body isAsync rawSrc
          let finalKind := if propKind == .init then .method else propKind
          props := props.push (.prop key fnVal finalKind isAsync)
        else if ← matchPunct ":" then
          let val ← parseAssignExprAux fuel
          props := props.push (.prop key val .init false)
        else
          -- Shorthand property `{ x }` -> `{ x: x }`
          match key with
          | .inl nm => props := props.push (.prop (.inl nm) (.ident nm) .init false)
          | .inr ke => props := props.push (.prop (.inr ke) .undef .init false)
      if !(← matchPunct ",") then break
    expectPunct "}"
    return .object props

def parsePrimaryExprAux (fuel : Nat) : ParseM JsExpr := do
  match fuel with
  | 0 => throw "JS parser recursion limit exceeded in primary expression"
  | fuel + 1 =>
    let t ← peek
    match t.kind with
    | .number raw val =>
      let _ ← advance; return .num val raw
    | .invalidNum raw =>
      throw s!"invalid JS numeric literal '{raw}' at line {t.line}"
    | .str s _ =>
      let _ ← advance; return .str s
    | .regex pat flags =>
      let _ ← advance; return .regex pat flags
    | .template raw =>
      let _ ← advance
      let (parts, exprSrcs) := splitTemplateRaw raw
      let mut exprs : Array JsExpr := Array.mkEmpty exprSrcs.size
      for es in exprSrcs do
        match parseJsExprAux fuel es with
        | .ok e => exprs := exprs.push e
        | .error _ => exprs := exprs.push (.str "")
      return .template parts exprs
    | .kw "true" => let _ ← advance; return .bool true
    | .kw "false" => let _ ← advance; return .bool false
    | .kw "null" => let _ ← advance; return .null
    | .kw "undefined" => let _ ← advance; return .undef
    | .kw "this" => let _ ← advance; return .thisExpr
    | .kw "super" => let _ ← advance; return .ident "super"
    | .kw "async" =>
      let nxt := (← peek 1).kind
      if nxt == .kw "function" then
        let startP := t.startPos
        let _ ← advance -- async
        let _ ← advance -- function
        let _ ← matchPunct "*"
        let nm ← match (← peek).kind with
          | .ident s => let _ ← advance; pure (some s)
          | _ => pure none
        let params ← parseParamsAux fuel
        let body ← parseBlockStmtsAux fuel
        let rawSrc ← getSlice startP (← lastEndPos)
        return .funcExpr nm params body true rawSrc
      else if nxt == .punct "(" then
        let startP := t.startPos
        let _ ← advance -- async
        if ← lookaheadIsArrowParams then
          let params ← parseParamsAux fuel
          expectPunct "=>"
          let body ←
            if (← peek).kind == .punct "{" then
              Sum.inr <$> parseBlockStmtsAux fuel
            else
              Sum.inl <$> parseAssignExprAux fuel
          let rawSrc ← getSlice startP (← lastEndPos)
          return .arrowExpr params body true rawSrc
        else
          let args ← parseArgListAux fuel
          return .call (.ident "async") args
      else if (← peek 2).kind == .punct "=>" then
        let startP := t.startPos
        let _ ← advance -- async
        let pName ← expectIdentOrPropName
        expectPunct "=>"
        let body ←
          if (← peek).kind == .punct "{" then
            Sum.inr <$> parseBlockStmtsAux fuel
          else
            Sum.inl <$> parseAssignExprAux fuel
        let rawSrc ← getSlice startP (← lastEndPos)
        return .arrowExpr #[(pName, false, none)] body true rawSrc
      else
        let _ ← advance; return .ident "async"
    | .kw "function" =>
      let startP := t.startPos
      let _ ← advance
      let _ ← matchPunct "*"
      let nm ← match (← peek).kind with
        | .ident s => let _ ← advance; pure (some s)
        | _ => pure none
      let params ← parseParamsAux fuel
      let body ← parseBlockStmtsAux fuel
      let rawSrc ← getSlice startP (← lastEndPos)
      return .funcExpr nm params body false rawSrc
    | .kw "class" =>
      let startP := t.startPos
      let _ ← advance
      while !(← isAtEnd) && (← peek).kind != .punct "{" do
        let _ ← advance
      if (← peek).kind == .punct "{" then skipBalancedBraces
      return .rawJs (← getSlice startP (← lastEndPos))
    | .kw "new" =>
      let _ ← advance
      if (← peek).kind == .punct "." then
        let _ ← advance
        let prop ← expectIdentOrPropName
        return .member (.ident "new") prop
      let callee ← parseMemberExprAux fuel false
      let args ← if (← peek).kind == .punct "(" then parseArgListAux fuel else pure #[]
      return .newExpr callee args
    | .kw "import" =>
      let _ ← advance
      if ← matchPunct "." then
        let prop ← expectIdentOrPropName
        return .member (.ident "import") prop
      else if (← peek).kind == .punct "(" then
        let args ← parseArgListAux fuel
        return .call (.ident "import") args
      else
        return .ident "import"
    | .ident nm =>
      if (← peek 1).kind == .punct "=>" then
        let startP := t.startPos
        let _ ← advance
        expectPunct "=>"
        let body ←
          if (← peek).kind == .punct "{" then
            Sum.inr <$> parseBlockStmtsAux fuel
          else
            Sum.inl <$> parseAssignExprAux fuel
        let rawSrc ← getSlice startP (← lastEndPos)
        return .arrowExpr #[(nm, false, none)] body false rawSrc
      else
        let _ ← advance
        return .ident nm
    | .punct "[" =>
      let _ ← advance
      let mut elems : Array (Bool × JsExpr) := #[]
      while !(← isAtEnd) && (← peek).kind != .punct "]" do
        if (← peek).kind == .punct "," then
          elems := elems.push (false, .undef)
          let _ ← advance
        else
          let isSpread ← matchPunct "..."
          let e ← parseAssignExprAux fuel
          elems := elems.push (isSpread, e)
          if !(← matchPunct ",") then break
      expectPunct "]"
      return .array elems
    | .punct "{" =>
      parseObjectLiteralAux fuel
    | .punct "(" =>
      if ← lookaheadIsArrowParams then
        let startP := t.startPos
        let params ← parseParamsAux fuel
        expectPunct "=>"
        let body ←
          if (← peek).kind == .punct "{" then
            Sum.inr <$> parseBlockStmtsAux fuel
          else
            Sum.inl <$> parseAssignExprAux fuel
        let rawSrc ← getSlice startP (← lastEndPos)
        return .arrowExpr params body false rawSrc
      else
        let _ ← advance
        let e ← parseExprAux fuel
        expectPunct ")"
        return e
    | _ =>
      throw s!"unexpected token {repr t.kind} in expression at line {t.line}"

def parseMemberExprAux (fuel : Nat) (allowCall : Bool := true) : ParseM JsExpr := do
  match fuel with
  | 0 => throw "JS parser recursion limit exceeded in member expression"
  | fuel + 1 =>
    let mut expr ← parsePrimaryExprAux fuel
    while !(← isAtEnd) do
      let k := (← peek).kind
      if k == .punct "." then
        let _ ← advance
        let prop ← expectIdentOrPropName
        expr := .member expr prop false
      else if k == .punct "?." then
        let _ ← advance
        if (← peek).kind == .punct "[" then
          let _ ← advance
          let idx ← parseExprAux fuel
          expectPunct "]"
          expr := .index expr idx true
        else if (← peek).kind == .punct "(" then
          let args ← parseArgListAux fuel
          expr := .call expr args true
        else
          let prop ← expectIdentOrPropName
          expr := .member expr prop true
      else if k == .punct "[" then
        let _ ← advance
        let idx ← parseExprAux fuel
        expectPunct "]"
        expr := .index expr idx false
      else if allowCall && k == .punct "(" then
        let args ← parseArgListAux fuel
        expr := .call expr args false
      else if let .template raw := k then
        -- Tagged template literal `tag`...`` (#46)
        let _ ← advance
        let (parts, exprSrcs) := splitTemplateRaw raw
        let mut tExprs : Array JsExpr := #[]
        for es in exprSrcs do
          match parseJsExprAux fuel es with
          | .ok e => tExprs := tExprs.push e
          | .error _ => tExprs := tExprs.push (.str "")
        expr := .taggedTemplate expr parts tExprs
      else
        break
    return expr

def parseUnaryExprAux (fuel : Nat) : ParseM JsExpr := do
  match fuel with
  | 0 => throw "JS parser recursion limit exceeded in unary expression"
  | fuel + 1 =>
    let t ← peek
    match t.kind with
    | .punct "!" | .punct "~" | .punct "+" | .punct "-" =>
      let op := match t.kind with | .punct s => s | _ => "!"
      let _ ← advance
      return .unary op (← parseUnaryExprAux fuel)
    | .punct "++" | .punct "--" =>
      let op := match t.kind with | .punct s => s | _ => "++"
      let _ ← advance
      return .update op true (← parseUnaryExprAux fuel)
    | .kw "typeof" | .kw "void" | .kw "delete" =>
      let op := match t.kind with | .kw w => w | _ => "typeof"
      let _ ← advance
      return .unary op (← parseUnaryExprAux fuel)
    | .kw "await" =>
      let _ ← advance
      return .awaitExpr (← parseUnaryExprAux fuel)
    | _ =>
      let e ← parseMemberExprAux fuel true
      match (← peek).kind with
      | .punct "++" => let _ ← advance; return .update "++" false e
      | .punct "--" => let _ ← advance; return .update "--" false e
      | _ => return e

def parseBinaryExprAux (fuel : Nat) (minPrec : Nat := 1) : ParseM JsExpr := do
  match fuel with
  | 0 => throw "JS parser recursion limit exceeded in binary expression"
  | fuel + 1 =>
    let mut lhs ← parseUnaryExprAux fuel
    while !(← isAtEnd) do
      let opOpt : Option String := match (← peek).kind with
        | .punct s => some s
        | .kw "in" => some "in"
        | .kw "instanceof" => some "instanceof"
        | _ => none
      match opOpt.bind fun op => (binaryPrec op).map (op, ·) with
      | some (op, prec) =>
        if prec < minPrec then break
        let _ ← advance
        let nextMin := if op == "**" then prec else prec + 1
        let rhs ← parseBinaryExprAux fuel nextMin
        lhs := .binary op lhs rhs
      | none => break
    return lhs

def parseCondExprAux (fuel : Nat) : ParseM JsExpr := do
  match fuel with
  | 0 => throw "JS parser recursion limit exceeded in conditional expression"
  | fuel + 1 =>
    let test ← parseBinaryExprAux fuel 1
    if ← matchPunct "?" then
      let cons ← parseAssignExprAux fuel
      expectPunct ":"
      let alt ← parseAssignExprAux fuel
      return .cond test cons alt
    return test

def parseAssignExprAux (fuel : Nat) : ParseM JsExpr := do
  match fuel with
  | 0 => throw "JS parser recursion limit exceeded in assignment expression"
  | fuel + 1 =>
    let lhs ← parseCondExprAux fuel
    match (← peek).kind with
    | .punct op =>
      if isAssignOp op then
        let _ ← advance
        let rhs ← parseAssignExprAux fuel
        return .assign op lhs rhs
      else
        return lhs
    | _ => return lhs

def parseExprAux (fuel : Nat) : ParseM JsExpr := do
  match fuel with
  | 0 => throw "JS parser recursion limit exceeded in expression"
  | fuel + 1 =>
    let first ← parseAssignExprAux fuel
    if (← peek).kind != .punct "," then
      return first
    let mut seq : Array JsExpr := #[first]
    while ← matchPunct "," do
      seq := seq.push (← parseAssignExprAux fuel)
    return .seq seq

def parseLValueAux (fuel : Nat) : ParseM JsLValue := do
  match fuel with
  | 0 => throw "JS parser recursion limit exceeded in destructuring lvalue"
  | fuel + 1 =>
    if ← matchPunct "[" then
      let mut names : Array (Option String × Bool × Option JsExpr) := #[]
      while !(← isAtEnd) && (← peek).kind != .punct "]" do
        if (← peek).kind == .punct "," then
          names := names.push (none, false, none)
          let _ ← advance
        else
          let isRest ← matchPunct "..."
          let nm ← expectIdentOrPropName
          let defVal ←
            if !isRest && (← matchPunct "=") then some <$> parseAssignExprAux fuel
            else pure none
          names := names.push (some nm, isRest, defVal)
          if !(← matchPunct ",") then break
      expectPunct "]"
      return .arrayPat names
    else if ← matchPunct "{" then
      let mut props : Array (String × String × Bool × Option JsExpr) := #[]
      while !(← isAtEnd) && (← peek).kind != .punct "}" do
        let isRest ← matchPunct "..."
        let key ← expectIdentOrPropName
        let localNm ←
          if !isRest && (← matchPunct ":") then expectIdentOrPropName
          else pure key
        let defVal ←
          if !isRest && (← matchPunct "=") then some <$> parseAssignExprAux fuel
          else pure none
        props := props.push (key, localNm, isRest, defVal)
        if !(← matchPunct ",") then break
      expectPunct "}"
      return .objectPat props
    else
      return .ident (← expectIdentOrPropName)

def parseVarDeclAux (fuel : Nat) (kind : String) (consumeSemi : Bool := true) : ParseM JsStmt := do
  match fuel with
  | 0 => throw "JS parser recursion limit exceeded in variable declaration"
  | fuel + 1 =>
    let mut decls : Array (JsLValue × Option JsExpr) := #[]
    while !(← isAtEnd) do
      let lv ← parseLValueAux fuel
      let init ←
        if ← matchPunct "=" then some <$> parseAssignExprAux fuel else pure none
      decls := decls.push (lv, init)
      if !(← matchPunct ",") then break
    if consumeSemi then
      let _ ← matchPunct ";"
    return .varDecl kind decls

def parseBlockStmtsAux (fuel : Nat) : ParseM (Array JsStmt) := do
  match fuel with
  | 0 => throw "JS parser recursion limit exceeded in block"
  | fuel + 1 =>
    expectPunct "{"
    let mut stmts : Array JsStmt := #[]
    while !(← isAtEnd) && (← peek).kind != .punct "}" do
      stmts := stmts.push (← parseStmtAux fuel)
    expectPunct "}"
    return stmts

def parseStmtAux (fuel : Nat) : ParseM JsStmt := do
  match fuel with
  | 0 => throw "JS parser recursion limit exceeded in statement"
  | fuel + 1 =>
    let t ← peek
    match t.kind with
    | .punct ";" => let _ ← advance; return .empty
    | .punct "{" => return .block (← parseBlockStmtsAux fuel)
    | .kw "var" | .kw "let" | .kw "const" =>
      let kind := match t.kind with | .kw k => k | _ => "var"
      let _ ← advance
      parseVarDeclAux fuel kind true
    | .kw "async" =>
      if (← peek 1).kind == .kw "function" then
        let startP := t.startPos
        let _ ← advance; let _ ← advance
        let _ ← matchPunct "*"
        let nm ← expectIdentOrPropName
        let params ← parseParamsAux fuel
        let body ← parseBlockStmtsAux fuel
        let rawSrc ← getSlice startP (← lastEndPos)
        return .funcDecl nm params body true rawSrc
      else
        let e ← parseExprAux fuel
        let _ ← matchPunct ";"
        return .exprStmt e
    | .kw "function" =>
      let startP := t.startPos
      let _ ← advance
      let _ ← matchPunct "*"
      let nm ← expectIdentOrPropName
      let params ← parseParamsAux fuel
      let body ← parseBlockStmtsAux fuel
      let rawSrc ← getSlice startP (← lastEndPos)
      return .funcDecl nm params body false rawSrc
    | .kw "if" =>
      let _ ← advance
      expectPunct "("
      let test ← parseExprAux fuel
      expectPunct ")"
      let cons ← parseStmtAux fuel
      let alt ← if ← matchKw "else" then some <$> parseStmtAux fuel else pure none
      return .«if» test cons alt
    | .kw "while" =>
      let _ ← advance
      expectPunct "("
      let test ← parseExprAux fuel
      expectPunct ")"
      let body ← parseStmtAux fuel
      return .«while» test body
    | .kw "do" =>
      let _ ← advance
      let body ← parseStmtAux fuel
      let _ ← matchKw "while"
      expectPunct "("
      let test ← parseExprAux fuel
      expectPunct ")"
      let _ ← matchPunct ";"
      return .doWhile body test
    | .kw "for" =>
      let _ ← advance
      let _ ← matchKw "await"
      expectPunct "("
      let firstTok ← peek
      if firstTok.kind == .kw "var" || firstTok.kind == .kw "let" || firstTok.kind == .kw "const" then
        let kind := match firstTok.kind with | .kw k => k | _ => "var"
        let saved ← get
        let _ ← advance
        let lv ← parseLValueAux fuel
        if ← matchKw "of" then
          let iter ← parseExprAux fuel
          expectPunct ")"
          let body ← parseStmtAux fuel
          return .forOf (some kind) lv iter body
        else if ← matchKw "in" then
          let obj ← parseExprAux fuel
          expectPunct ")"
          let body ← parseStmtAux fuel
          return .forIn (some kind) lv obj body
        else
          set saved
          let _ ← advance
          let initDecl ← parseVarDeclAux fuel kind false
          expectPunct ";"
          let test ← if (← peek).kind == .punct ";" then pure none else some <$> parseExprAux fuel
          expectPunct ";"
          let upd ← if (← peek).kind == .punct ")" then pure none else some <$> parseExprAux fuel
          expectPunct ")"
          let body ← parseStmtAux fuel
          return .forLoop (some (.inl initDecl)) test upd body
      else if (← peek).kind == .punct ";" then
        let _ ← advance
        let test ← if (← peek).kind == .punct ";" then pure none else some <$> parseExprAux fuel
        expectPunct ";"
        let upd ← if (← peek).kind == .punct ")" then pure none else some <$> parseExprAux fuel
        expectPunct ")"
        let body ← parseStmtAux fuel
        return .forLoop none test upd body
      else
        let saved ← get
        let isInOrOf : Option JsStmt ←
          try
            let lv ← parseLValueAux fuel
            if ← matchKw "of" then
              let iter ← parseExprAux fuel
              expectPunct ")"
              let body ← parseStmtAux fuel
              pure (some (JsStmt.forOf none lv iter body))
            else if ← matchKw "in" then
              let obj ← parseExprAux fuel
              expectPunct ")"
              let body ← parseStmtAux fuel
              pure (some (JsStmt.forIn none lv obj body))
            else
              pure none
          catch _ => pure none
        match isInOrOf with
        | some s => return s
        | none =>
          set saved
          let initE ← parseExprAux fuel
          expectPunct ";"
          let test ← if (← peek).kind == TokKind.punct ";" then pure none else some <$> parseExprAux fuel
          expectPunct ";"
          let upd ← if (← peek).kind == TokKind.punct ")" then pure none else some <$> parseExprAux fuel
          expectPunct ")"
          let body ← parseStmtAux fuel
          return .forLoop (some (.inr initE)) test upd body
    | .kw "return" =>
      let retLine := t.line
      let _ ← advance
      let nxt ← peek
      if nxt.kind == .punct ";" || nxt.kind == .punct "}" || nxt.kind == .eof || nxt.line > retLine then
        let _ ← matchPunct ";"
        return .«return» none
      else
        let e ← parseExprAux fuel
        let _ ← matchPunct ";"
        return .«return» (some e)
    | .kw "break" =>
      let ln := t.line; let _ ← advance
      let lbl ← match (← peek).kind with
        | .ident nm => if (← peek).line == ln then let _ ← advance; pure (some nm) else pure none
        | _ => pure none
      let _ ← matchPunct ";"
      return .«break» lbl
    | .kw "continue" =>
      let ln := t.line; let _ ← advance
      let lbl ← match (← peek).kind with
        | .ident nm => if (← peek).line == ln then let _ ← advance; pure (some nm) else pure none
        | _ => pure none
      let _ ← matchPunct ";"
      return .«continue» lbl
    | .kw "throw" =>
      let _ ← advance
      let e ← parseExprAux fuel
      let _ ← matchPunct ";"
      return .«throw» e
    | .kw "try" =>
      let _ ← advance
      let tryB ← parseBlockStmtsAux fuel
      let mut catchVar : Option String := none
      let mut catchB : Option (Array JsStmt) := none
      if ← matchKw "catch" then
        if ← matchPunct "(" then
          catchVar := some (← expectIdentOrPropName)
          expectPunct ")"
        catchB := some (← parseBlockStmtsAux fuel)
      let finallyB ← if ← matchKw "finally" then some <$> parseBlockStmtsAux fuel else pure none
      return .tryCatch tryB catchVar catchB finallyB
    | .kw "switch" =>
      let _ ← advance
      expectPunct "("
      let disc ← parseExprAux fuel
      expectPunct ")"
      expectPunct "{"
      let mut cases : Array (Option JsExpr × Array JsStmt) := #[]
      while !(← isAtEnd) && (← peek).kind != .punct "}" do
        let testOpt ←
          if ← matchKw "case" then
            let e ← parseExprAux fuel; expectPunct ":"; pure (some e)
          else if ← matchKw "default" then
            expectPunct ":"; pure none
          else
            break
        let mut stmts : Array JsStmt := #[]
        while !(← isAtEnd) && (← peek).kind != .kw "case" && (← peek).kind != .kw "default" && (← peek).kind != .punct "}" do
          stmts := stmts.push (← parseStmtAux fuel)
        cases := cases.push (testOpt, stmts)
      expectPunct "}"
      return .«switch» disc cases
    | .kw "class" =>
      let startP := t.startPos
      let _ ← advance
      let nm ← match (← peek).kind with | .ident s => let _ ← advance; pure s | _ => pure ""
      while !(← isAtEnd) && (← peek).kind != .punct "{" do let _ ← advance
      if (← peek).kind == .punct "{" then skipBalancedBraces
      return .classDecl nm (← getSlice startP (← lastEndPos))
    | .kw "export" =>
      let _ ← advance
      if ← matchKw "default" then
        let e ← parseAssignExprAux fuel
        let _ ← matchPunct ";"
        return .exportDefault e
      else if (← peek).kind == .punct "{" then
        let startP := (← peek).startPos
        skipBalancedBraces
        if ← matchKw "from" then let _ ← advance
        let _ ← matchPunct ";"
        return .exportRaw (← getSlice startP (← lastEndPos))
      else if (← peek).kind == .punct "*" then
        let startP := (← peek).startPos
        let _ ← advance
        while !(← isAtEnd) && (← peek).kind != .punct ";" do
          let tk ← advance
          if let .str _ _ := tk.kind then break
        let _ ← matchPunct ";"
        return .exportRaw (← getSlice startP (← lastEndPos))
      else
        return .exportDecl (← parseStmtAux fuel)
    | .kw "import" =>
      if (← peek 1).kind == .punct "(" || (← peek 1).kind == .punct "." then
        let e ← parseExprAux fuel
        let _ ← matchPunct ";"
        return .exprStmt e
      else
        let startP := t.startPos
        let _ ← advance
        while !(← isAtEnd) && (← peek).kind != .punct ";" do
          let tk ← advance
          if let .str _ _ := tk.kind then break
        let _ ← matchPunct ";"
        return .importDecl (← getSlice startP (← lastEndPos))
    | .kw "debugger" =>
      let _ ← advance; let _ ← matchPunct ";"; return .empty
    | .ident nm =>
      if (← peek 1).kind == .punct ":" then
        let _ ← advance; let _ ← advance
        return .labeled nm (← parseStmtAux fuel)
      else
        let e ← parseExprAux fuel
        let _ ← matchPunct ";"
        return .exprStmt e
    | _ =>
      let e ← parseExprAux fuel
      let _ ← matchPunct ";"
      return .exprStmt e

def parseJsExprAux (fuel : Nat) (src : String) : Except String JsExpr :=
  match fuel with
  | 0 => .error "JS parser recursion limit exceeded"
  | fuel + 1 =>
    let st : ParseState := { srcChars := src.toList.toArray, toks := lexJs src, pos := 0 }
    match (parseExprAux fuel).run st with
    | .ok (e, st') =>
      let nextPos :=
        if (st'.toks[st'.pos]?.map (·.kind)) == some (.punct ";") then st'.pos + 1 else st'.pos
      let atEnd :=
        nextPos >= st'.toks.size || (st'.toks[nextPos]?.map (·.kind)) == some .eof
      if atEnd then
        .ok e
      else
        .error s!"trailing tokens after expression at pos {nextPos}"
    | .error err => .error err

end

/-- Parse a standalone JavaScript expression. -/
def parseJsExpr (src : String) : Except String JsExpr :=
  parseJsExprAux defaultParseFuel src

/-- Parse a complete JavaScript program into `JsProgram`. -/
def parseJsProgram (src : String) : Except String JsProgram :=
  let st : ParseState := { srcChars := src.toList.toArray, toks := lexJs src, pos := 0 }
  let action : ParseM JsProgram := do
    let mut stmts : Array JsStmt := #[]
    while !(← isAtEnd) do
      stmts := stmts.push (← parseStmtAux defaultParseFuel)
    return { stmts := stmts }
  match action.run st with
  | .ok (prog, _) => .ok prog
  | .error err => .error err

end LeanEmscripten.Js
