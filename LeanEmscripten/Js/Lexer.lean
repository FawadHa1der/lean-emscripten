import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Js.Ast

namespace LeanEmscripten.Js

def jsKeywords : Std.HashSet String :=
  Std.HashSet.ofList [
    "async", "await", "break", "case", "catch", "class", "const", "continue",
    "debugger", "default", "delete", "do", "else", "export", "extends", "false",
    "finally", "for", "function", "if", "import", "in", "instanceof", "let",
    "new", "null", "of", "return", "static", "super", "switch", "this", "throw",
    "true", "try", "typeof", "undefined", "var", "void", "while", "with", "yield"
  ]

private def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_' || c == '$'

private def isIdentPart (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '$'

private def isHexDigit (c : Char) : Bool :=
  c.isDigit || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')

private def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' <= c && c <= 'f' then c.toNat - 'a'.toNat + 10
  else c.toNat - 'A'.toNat + 10

/-- Decide whether `/` starts a RegExp literal based on the previous token. -/
private def prevAllowsRegex (prev : Option TokKind) : Bool :=
  match prev with
  | none => true
  | some (.punct s) =>
    !(s == ")" || s == "]" || s == "++" || s == "--")
  | some (.kw w) =>
    w == "return" || w == "throw" || w == "case" || w == "in" || w == "of" ||
    w == "typeof" || w == "void" || w == "delete" || w == "new" || w == "else" ||
    w == "do" || w == "await" || w == "yield"
  | _ => false

/-- Tokenize JavaScript source into `Array Token` (recording exact character spans). -/
def lexJs (src : String) : Array Token := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut toks : Array Token := Array.mkEmpty (n / 4)
  let mut i : Nat := 0
  let mut line : Nat := 1
  let mut prevKind : Option TokKind := none

  while i < n do
    let c := cs[i]!
    -- Whitespace
    if c == ' ' || c == '\t' || c == '\r' || c == '\x0c' then
      i := i + 1; continue
    if c == '\n' then
      line := line + 1; i := i + 1; continue

    -- Single-line comment `//` or hashbang `#!`
    if (c == '/' && i + 1 < n && cs[i + 1]! == '/') || (i == 0 && c == '#' && i + 1 < n && cs[i + 1]! == '!') then
      i := i + 2
      while i < n && cs[i]! != '\n' do i := i + 1
      continue

    -- Multi-line comment `/* ... */`
    if c == '/' && i + 1 < n && cs[i + 1]! == '*' then
      i := i + 2
      while i + 1 < n && !(cs[i]! == '*' && cs[i + 1]! == '/') do
        if cs[i]! == '\n' then line := line + 1
        i := i + 1
      i := min n (i + 2)
      continue

    let startPos := i
    let startLine := line

    -- String literal `'...'` or `"..."`
    if c == '\'' || c == '"' then
      let q := c
      i := i + 1
      let mut chars : Array Char := #[]
      while i < n && cs[i]! != q do
        let ch := cs[i]!
        if ch == '\\' && i + 1 < n then
          let esc := cs[i + 1]!
          i := i + 2
          match esc with
          | 'n'  => chars := chars.push '\n'
          | 'r'  => chars := chars.push '\r'
          | 't'  => chars := chars.push '\t'
          | '\\' => chars := chars.push '\\'
          | '\'' => chars := chars.push '\''
          | '"'  => chars := chars.push '"'
          | '0'  => chars := chars.push (Char.ofNat 0)
          | '\n' => line := line + 1
          | 'x'  =>
            if i + 2 <= n && isHexDigit cs[i]! && isHexDigit cs[i + 1]! then
              let code := hexVal cs[i]! * 16 + hexVal cs[i + 1]!
              chars := chars.push (Char.ofNat code)
              i := i + 2
            else chars := chars.push 'x'
          | 'u'  =>
            if i + 4 <= n && isHexDigit cs[i]! && isHexDigit cs[i + 1]! && isHexDigit cs[i + 2]! && isHexDigit cs[i + 3]! then
              let code := hexVal cs[i]! * 4096 + hexVal cs[i + 1]! * 256 + hexVal cs[i + 2]! * 16 + hexVal cs[i + 3]!
              chars := chars.push (Char.ofNat code)
              i := i + 4
            else chars := chars.push 'u'
          | other => chars := chars.push other
        else
          if ch == '\n' then line := line + 1
          chars := chars.push ch
          i := i + 1
      if i < n then i := i + 1
      let k := TokKind.str (String.ofList chars.toList) q
      toks := toks.push { kind := k, startPos := startPos, endPos := i, line := startLine }
      prevKind := some k
      continue

    -- Template literal `` `...` `` (preserving balanced `${ ... }` nesting!)
    if c == '`' then
      i := i + 1
      let mut chars : Array Char := #[]
      let mut braceDepth : Nat := 0
      while i < n do
        let ch := cs[i]!
        if braceDepth == 0 && ch == '`' then
          i := i + 1; break
        if ch == '\\' && i + 1 < n then
          chars := chars.push ch
          chars := chars.push cs[i + 1]!
          if cs[i + 1]! == '\n' then line := line + 1
          i := i + 2
        else
          if ch == '$' && i + 1 < n && cs[i + 1]! == '{' then
            braceDepth := braceDepth + 1
            chars := chars.push '$'
            chars := chars.push '{'
            i := i + 2
          else if ch == '{' && braceDepth > 0 then
            braceDepth := braceDepth + 1
            chars := chars.push ch
            i := i + 1
          else if ch == '}' && braceDepth > 0 then
            braceDepth := braceDepth - 1
            chars := chars.push ch
            i := i + 1
          else
            if ch == '\n' then line := line + 1
            chars := chars.push ch
            i := i + 1
      let k := TokKind.template (String.ofList chars.toList)
      toks := toks.push { kind := k, startPos := startPos, endPos := i, line := startLine }
      prevKind := some k
      continue

    -- Regex literal `/pattern/flags` when context allows
    if c == '/' && prevAllowsRegex prevKind && !(i + 1 < n && (cs[i + 1]! == '/' || cs[i + 1]! == '*' || cs[i + 1]! == '=')) then
      i := i + 1
      let mut pat : Array Char := #[]
      let mut inClass := false
      while i < n do
        let ch := cs[i]!
        if ch == '\\' && i + 1 < n then
          pat := pat.push ch |>.push cs[i + 1]!
          i := i + 2
        else if ch == '[' then
          inClass := true; pat := pat.push ch; i := i + 1
        else if ch == ']' then
          inClass := false; pat := pat.push ch; i := i + 1
        else if ch == '/' && !inClass then
          i := i + 1; break
        else if ch == '\n' then
          break
        else
          pat := pat.push ch; i := i + 1
      let mut flags : Array Char := #[]
      while i < n && cs[i]!.isAlpha do
        flags := flags.push cs[i]!; i := i + 1
      let k := TokKind.regex (String.ofList pat.toList) (String.ofList flags.toList)
      toks := toks.push { kind := k, startPos := startPos, endPos := i, line := startLine }
      prevKind := some k
      continue

    -- Number literal (decimal, hex, binary, octal, float, scientific, bigint `n`)
    if c.isDigit || (c == '.' && i + 1 < n && cs[i + 1]!.isDigit) then
      let mut rawChars : Array Char := #[]
      if c == '0' && i + 1 < n && (cs[i + 1]! == 'x' || cs[i + 1]! == 'X') then
        rawChars := rawChars.push '0' |>.push cs[i + 1]!
        i := i + 2
        while i < n && (isHexDigit cs[i]! || cs[i]! == '_') do
          if cs[i]! != '_' then rawChars := rawChars.push cs[i]!
          i := i + 1
      else if c == '0' && i + 1 < n && (cs[i + 1]! == 'b' || cs[i + 1]! == 'B' || cs[i + 1]! == 'o' || cs[i + 1]! == 'O') then
        rawChars := rawChars.push '0' |>.push cs[i + 1]!
        i := i + 2
        while i < n && (cs[i]!.isDigit || cs[i]! == '_') do
          if cs[i]! != '_' then rawChars := rawChars.push cs[i]!
          i := i + 1
      else
        while i < n && (cs[i]!.isDigit || cs[i]! == '_') do
          if cs[i]! != '_' then rawChars := rawChars.push cs[i]!
          i := i + 1
        if i < n && cs[i]! == '.' && !(i + 1 < n && cs[i + 1]! == '.') then
          rawChars := rawChars.push '.'
          i := i + 1
          while i < n && (cs[i]!.isDigit || cs[i]! == '_') do
            if cs[i]! != '_' then rawChars := rawChars.push cs[i]!
            i := i + 1
        if i < n && (cs[i]! == 'e' || cs[i]! == 'E') then
          rawChars := rawChars.push cs[i]!
          i := i + 1
          if i < n && (cs[i]! == '+' || cs[i]! == '-') then
            rawChars := rawChars.push cs[i]!; i := i + 1
          while i < n && (cs[i]!.isDigit || cs[i]! == '_') do
            if cs[i]! != '_' then rawChars := rawChars.push cs[i]!
            i := i + 1
      if i < n && cs[i]! == 'n' then
        rawChars := rawChars.push 'n'; i := i + 1
      let raw := String.ofList rawChars.toList
      let cleanNum := if raw.endsWith "n" then strDropEnd raw 1 else raw
      let val : Float :=
        match parseIntAuto cleanNum with
        | some iv => Float.ofInt iv
        | none => (parseFloat? cleanNum).getD 0.0
      let k := TokKind.number raw val
      toks := toks.push { kind := k, startPos := startPos, endPos := i, line := startLine }
      prevKind := some k
      continue

    -- Identifier or keyword
    if isIdentStart c then
      let mut chars : Array Char := #[]
      while i < n && isIdentPart cs[i]! do
        chars := chars.push cs[i]!; i := i + 1
      let word := String.ofList chars.toList
      let k := if jsKeywords.contains word then TokKind.kw word else TokKind.ident word
      toks := toks.push { kind := k, startPos := startPos, endPos := i, line := startLine }
      prevKind := some k
      continue

    -- Multi-character operators & punctuation (longest match first)
    let rem4 := if i + 4 <= n then String.ofList [cs[i]!, cs[i+1]!, cs[i+2]!, cs[i+3]!] else ""
    let rem3 := if i + 3 <= n then String.ofList [cs[i]!, cs[i+1]!, cs[i+2]!] else ""
    let rem2 := if i + 2 <= n then String.ofList [cs[i]!, cs[i+1]!] else ""
    let (sym, step) : String × Nat :=
      if rem4 == ">>>=" then (">>>=", 4)
      else if rem3 == "===" || rem3 == "!==" || rem3 == ">>>" || rem3 == "..." ||
              rem3 == "<<=" || rem3 == ">>=" || rem3 == "**=" || rem3 == "&&=" ||
              rem3 == "||=" || rem3 == "??=" then (rem3, 3)
      else if rem2 == "==" || rem2 == "!=" || rem2 == "<=" || rem2 == ">=" ||
              rem2 == "&&" || rem2 == "||" || rem2 == "??" || rem2 == "?." ||
              rem2 == "=>" || rem2 == "++" || rem2 == "--" || rem2 == "<<" ||
              rem2 == ">>" || rem2 == "**" || rem2 == "+=" || rem2 == "-=" ||
              rem2 == "*=" || rem2 == "/=" || rem2 == "%=" || rem2 == "&=" ||
              rem2 == "|=" || rem2 == "^=" then (rem2, 2)
      else (String.singleton c, 1)
    i := i + step
    let k := TokKind.punct sym
    toks := toks.push { kind := k, startPos := startPos, endPos := i, line := startLine }
    prevKind := some k

  toks := toks.push { kind := .eof, startPos := n, endPos := n, line := line }
  return toks

/-- Extract exact source substring by character offsets `[startPos, endPos)`. -/
def sliceChars (srcChars : Array Char) (startPos endPos : Nat) : String :=
  String.ofList (srcChars.extract startPos (min endPos srcChars.size)).toList

end LeanEmscripten.Js
