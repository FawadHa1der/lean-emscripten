namespace LeanEmscripten.Js.Spec

/-!
# Verified HTML, Inline-`<script>`, JSON Escaping & Single-Pass Template Splicing

Zero `partial def`, zero `!` panics, zero `IO`.
Shared by `Html.lean` (#37, #45) and `Tools/Profiler.lean` (#55), with direct kernel
proofs in `LeanEmscripten/Proofs/Security.lean`.
-/

/-- ASCII lowercase conversion for a single `Char` (total, fast, proof-friendly). -/
def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/--
Pure character-list escaper for HTML text / attribute contexts (`&`, `<`, `>`, `"`, `'`).
Eliminates HTML injection / XSS in `Tools/Profiler.lean` and HTML templates (#55).
-/
def escapeHtmlChars : List Char → List Char
  | [] => []
  | '&' :: rest => '&' :: 'a' :: 'm' :: 'p' :: ';' :: escapeHtmlChars rest
  | '<' :: rest => '&' :: 'l' :: 't' :: ';' :: escapeHtmlChars rest
  | '>' :: rest => '&' :: 'g' :: 't' :: ';' :: escapeHtmlChars rest
  | '"' :: rest => '&' :: 'q' :: 'u' :: 'o' :: 't' :: ';' :: escapeHtmlChars rest
  | '\'' :: rest => '&' :: '#' :: '3' :: '9' :: ';' :: escapeHtmlChars rest
  | c :: rest => c :: escapeHtmlChars rest

/-- Escape a string for safe inclusion in HTML text or quoted attribute values. -/
def escapeHtml (s : String) : String :=
  String.ofList (escapeHtmlChars s.toList)

/--
Pure character-list escaper for JSON embedded inside HTML `<script>` blocks:
replaces `<`, `>`, `&`, U+2028, U+2029 with standard `\uXXXX` JSON unicode escapes.
Valid JSON by RFC 8259 AND provably contains ZERO `<` or `>` characters!
-/
def escapeJsonForScriptChars : List Char → List Char
  | [] => []
  | '<' :: rest => '\\' :: 'u' :: '0' :: '0' :: '3' :: 'c' :: escapeJsonForScriptChars rest
  | '>' :: rest => '\\' :: 'u' :: '0' :: '0' :: '3' :: 'e' :: escapeJsonForScriptChars rest
  | '&' :: rest => '\\' :: 'u' :: '0' :: '0' :: '2' :: '6' :: escapeJsonForScriptChars rest
  | c :: rest =>
    if c.toNat == 0x2028 then
      '\\' :: 'u' :: '2' :: '0' :: '2' :: '8' :: escapeJsonForScriptChars rest
    else if c.toNat == 0x2029 then
      '\\' :: 'u' :: '2' :: '0' :: '2' :: '9' :: escapeJsonForScriptChars rest
    else
      c :: escapeJsonForScriptChars rest

/-- Escape a serialized JSON string for safe embedding inside `<script>...</script>`. -/
def escapeJsonForScript (s : String) : String :=
  String.ofList (escapeJsonForScriptChars s.toList)

/-- Check if `cs` begins with `</script` case-insensitively (HTML5 script-data close-tag prefix). -/
def startsWithCloseScriptCI : List Char → Bool
  | '<' :: '/' :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: _ =>
    asciiLowerChar c1 == 's' &&
    asciiLowerChar c2 == 'c' &&
    asciiLowerChar c3 == 'r' &&
    asciiLowerChar c4 == 'i' &&
    asciiLowerChar c5 == 'p' &&
    asciiLowerChar c6 == 't'
  | _ => false

/-- Check if `cs` contains `</script` case-insensitively anywhere. -/
def containsCloseScriptCI : List Char → Bool
  | [] => false
  | c :: rest => startsWithCloseScriptCI (c :: rest) || containsCloseScriptCI rest

/--
Pure, total, structurally-recursive inline-`<script>` sanitizer (#37):
rewrites every case-insensitive `</script` occurrence into `<\/script` (preserving
exact original casing of `script` and valid JS string/regex escaping) while
mathematically guaranteeing zero remaining `</script` close-tag sequences!
-/
def escapeInlineScriptChars : List Char → List Char
  | [] => []
  | '<' :: '/' :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: rest =>
    if asciiLowerChar c1 == 's' &&
       asciiLowerChar c2 == 'c' &&
       asciiLowerChar c3 == 'r' &&
       asciiLowerChar c4 == 'i' &&
       asciiLowerChar c5 == 'p' &&
       asciiLowerChar c6 == 't' then
      '<' :: '\\' :: '/' :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: escapeInlineScriptChars rest
    else
      '<' :: escapeInlineScriptChars ('/' :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: rest)
  | c :: rest => c :: escapeInlineScriptChars rest

/-- Fast O(N) UTF-8 byte scan checking whether `</script` (ASCII case-insensitive) occurs in `bs`. -/
def hasCloseScriptBytes (bs : ByteArray) : Bool := Id.run do
  let arr := bs.data
  let n := arr.size
  if n < 8 then return false
  let mut i := 0
  while i + 8 <= n do
    if arr.getD i 0 == 0x3c && arr.getD (i + 1) 0 == 0x2f then -- "</"
      let lower (b : UInt8) : UInt8 := if b >= 0x41 && b <= 0x5a then b + 32 else b
      if lower (arr.getD (i + 2) 0) == 0x73 && -- s
         lower (arr.getD (i + 3) 0) == 0x63 && -- c
         lower (arr.getD (i + 4) 0) == 0x72 && -- r
         lower (arr.getD (i + 5) 0) == 0x69 && -- i
         lower (arr.getD (i + 6) 0) == 0x70 && -- p
         lower (arr.getD (i + 7) 0) == 0x74 then -- t
        return true
    i := i + 1
  return false

/-- Sanitize JS code for embedding inside `<script>...</script>` (`SINGLE_FILE=1`, #37).
    Fast-paths via O(N) UTF-8 byte scan when no `</script` sequence is present (avoids multi-MB `List Char` overhead). -/
def escapeInlineScript (js : String) : String :=
  if !hasCloseScriptBytes js.toUTF8 then js
  else String.ofList (escapeInlineScriptChars js.toList)

/-- Escape a string for safe inclusion inside a single-quoted JS string literal inside `<script>` (`Html.lean`). -/
def escapeJsSingleQuoteChars : List Char → List Char
  | [] => []
  | '\\' :: rest => '\\' :: '\\' :: escapeJsSingleQuoteChars rest
  | '\'' :: rest => '\\' :: '\'' :: escapeJsSingleQuoteChars rest
  | '\n' :: rest => '\\' :: 'n' :: escapeJsSingleQuoteChars rest
  | '\r' :: rest => '\\' :: 'r' :: escapeJsSingleQuoteChars rest
  | '<' :: rest => '\\' :: 'u' :: '0' :: '0' :: '3' :: 'c' :: escapeJsSingleQuoteChars rest
  | '>' :: rest => '\\' :: 'u' :: '0' :: '0' :: '3' :: 'e' :: escapeJsSingleQuoteChars rest
  | c :: rest =>
    if c.toNat == 0x2028 then
      '\\' :: 'u' :: '2' :: '0' :: '2' :: '8' :: escapeJsSingleQuoteChars rest
    else if c.toNat == 0x2029 then
      '\\' :: 'u' :: '2' :: '0' :: '2' :: '9' :: escapeJsSingleQuoteChars rest
    else
      c :: escapeJsSingleQuoteChars rest

/-- Escape a string for single-quoted JS string literals inside `<script>` (escapes `'`, `\`, `<`, `>`, newlines). -/
def escapeJsSingleQuote (s : String) : String :=
  String.ofList (escapeJsSingleQuoteChars s.toList)

-- ============================================================================
-- Single-Pass Structural Placeholder Splicer (Eliminates Chained-Replace Bugs #37)
-- ============================================================================

/-- Check if `pat` is a prefix of `src`, returning the remaining tail if matched. -/
def stripPrefixChars : List Char → List Char → Option (List Char)
  | [], ys => some ys
  | _ :: _, [] => none
  | x :: xs, y :: ys => if x == y then stripPrefixChars xs ys else none

/-- Find the first matching `(key, val)` pair at the current position of `src`. -/
def matchAnyPlaceholder : List (List Char × List Char) → List Char → Option (List Char × List Char)
  | [], _ => none
  | (k, v) :: rest, src =>
    if k.isEmpty then matchAnyPlaceholder rest src
    else
      match stripPrefixChars k src with
      | some rem => some (v, rem)
      | none => matchAnyPlaceholder rest src

/--
Fuel-bounded single-pass left-to-right placeholder splicer over `List Char` (spec kernel).
Crucial invariant (#37): replacement values `v` are emitted directly to the output and
**NEVER rescanned**, so arbitrary JS/Wasm payloads containing `{{{ EXPORT_NAME }}}`,
`{{{ SHELL_CSS }}}`, or `{{{ SHELL_LOGO }}}` are preserved bit-for-bit verbatim!
-/
def spliceCharsSinglePass (repls : List (List Char × List Char)) : Nat → List Char → List Char
  | 0, src => src
  | _ + 1, [] => []
  | fuel + 1, c :: rest =>
    match matchAnyPlaceholder repls (c :: rest) with
    | some (val, rem) => val ++ spliceCharsSinglePass repls fuel rem
    | none => c :: spliceCharsSinglePass repls fuel rest

/--
Single-pass placeholder substitution over `String` without converting replacement payloads `v`
into `List Char` (critical for multi-MB `SINGLE_FILE=1` HTML builds: scans only the small
HTML template and concatenates untouched `String` chunks in O(|template| + Σ|v|)!).
-/
def splicePlaceholdersSinglePass (template : String) (repls : List (String × String)) : String := Id.run do
  let tplChars := template.toList.toArray
  let keyPairs : Array (Array Char × String) :=
    (repls.filter (fun kv => !kv.1.isEmpty)).map (fun (k, v) => (k.toList.toArray, v)) |>.toArray
  let n := tplChars.size
  let mut chunks : Array String := #[]
  let mut litBuf : Array Char := #[]
  let mut i := 0
  while i < n do
    let mut matched : Option (Nat × String) := none
    for (kArr, vStr) in keyPairs do
      let kLen := kArr.size
      if i + kLen <= n then
        let mut eq := true
        for j in [:kLen] do
          if tplChars[i + j]? != kArr[j]? then
            eq := false
            break
        if eq then
          matched := some (kLen, vStr)
          break
    match matched with
    | some (kLen, vStr) =>
      if !litBuf.isEmpty then
        chunks := chunks.push (String.ofList litBuf.toList)
        litBuf := #[]
      chunks := chunks.push vStr
      i := i + kLen
    | none =>
      if let some ch := tplChars[i]? then
        litBuf := litBuf.push ch
      i := i + 1
  if !litBuf.isEmpty then
    chunks := chunks.push (String.ofList litBuf.toList)
  return String.join chunks.toList

-- ============================================================================
-- HTML5-Safe Binary JS String Encoding (`SINGLE_FILE_BINARY_ENCODE=1`, #27600)
-- ============================================================================

/-- Pure byte-level character encoder for `SINGLE_FILE_BINARY_ENCODE=1` (`upstream #27600`):
    Escapes `quoteByte` (`'` or `"`), NUL (`\x00`), CR (`\r`), LF (`\n`), backslash (`\\`),
    and `<` (`\x3c`) so embedded Wasm JS string literals are NUL-free, single-line, and
    contain zero `<` characters (eliminating `</script`, `</style`, `<!--`, and `<script`
    HTML5 script-state hazards while decoding losslessly via `charCodeAt`). -/
def binaryEncodeByteChars (quoteByte : UInt8) (b : UInt8) : List Char :=
  if b == quoteByte then ['\\', Char.ofNat quoteByte.toNat]
  else if b == 0x00 then ['\\', 'x', '0', '0']
  else if b == 0x0d then ['\\', 'r']
  else if b == 0x0a then ['\\', 'n']
  else if b == 0x5c then ['\\', '\\']
  else if b == 0x3c then ['\\', 'x', '3', 'c']
  else [Char.ofNat b.toNat]

/-- Pure list-level binary-to-JS-string body encoder (directly proved in `Proofs/Security.lean`). -/
def binaryEncodeBytesChars (quoteByte : UInt8) (bs : List UInt8) : List Char :=
  bs.flatMap (binaryEncodeByteChars quoteByte)

/-- Pure JS string-escape decoder for `binaryEncodeByteChars` output (used to prove
    exact byte-for-byte round-trip recovery in `Proofs/Security.lean`). -/
def decodeBinaryJsStringChars : List Char → List UInt8
  | [] => []
  | '\\' :: 'x' :: '0' :: '0' :: rest => 0x00 :: decodeBinaryJsStringChars rest
  | '\\' :: 'x' :: '3' :: 'c' :: rest => 0x3c :: decodeBinaryJsStringChars rest
  | '\\' :: 'r' :: rest => 0x0d :: decodeBinaryJsStringChars rest
  | '\\' :: 'n' :: rest => 0x0a :: decodeBinaryJsStringChars rest
  | '\\' :: '\\' :: rest => 0x5c :: decodeBinaryJsStringChars rest
  | '\\' :: c :: rest => UInt8.ofNat c.toNat :: decodeBinaryJsStringChars rest
  | c :: rest => UInt8.ofNat c.toNat :: decodeBinaryJsStringChars rest

end LeanEmscripten.Js.Spec
