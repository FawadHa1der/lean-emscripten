namespace LeanEmscripten.Encoding

def base64Chars : Array Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

def base64CharOfVal (d : Nat) : Char :=
  if d < 26 then Char.ofNat ('A'.toNat + d)
  else if d < 52 then Char.ofNat ('a'.toNat + (d - 26))
  else if d < 62 then Char.ofNat ('0'.toNat + (d - 52))
  else if d == 62 then '+'
  else if d == 63 then '/'
  else '='

def base64Val (c : Char) : Option Nat :=
  let n := c.toNat
  if n >= 'A'.toNat && n <= 'Z'.toNat then some (n - 'A'.toNat)
  else if n >= 'a'.toNat && n <= 'z'.toNat then some (n - 'a'.toNat + 26)
  else if n >= '0'.toNat && n <= '9'.toNat then some (n - '0'.toNat + 52)
  else if c == '+' then some 62
  else if c == '/' then some 63
  else none

/-- Standard RFC 4648 Base64 encoding. -/
def base64Encode (ba : ByteArray) : String := Id.run do
  let mut chars : Array Char := Array.mkEmpty ((ba.size + 2) / 3 * 4)
  let mut i := 0
  while i + 3 <= ba.size do
    let b0 := ba[i]!.toNat
    let b1 := ba[i + 1]!.toNat
    let b2 := ba[i + 2]!.toNat
    chars := chars.push base64Chars[b0 >>> 2]!
    chars := chars.push base64Chars[((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)]!
    chars := chars.push base64Chars[((b1 &&& 0x0f) <<< 2) ||| (b2 >>> 6)]!
    chars := chars.push base64Chars[b2 &&& 0x3f]!
    i := i + 3
  let rem := ba.size - i
  if rem == 1 then
    let b0 := ba[i]!.toNat
    chars := chars.push base64Chars[b0 >>> 2]!
    chars := chars.push base64Chars[(b0 &&& 0x03) <<< 4]!
    chars := chars.push '='
    chars := chars.push '='
  else if rem == 2 then
    let b0 := ba[i]!.toNat
    let b1 := ba[i + 1]!.toNat
    chars := chars.push base64Chars[b0 >>> 2]!
    chars := chars.push base64Chars[((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)]!
    chars := chars.push base64Chars[(b1 &&& 0x0f) <<< 2]!
    chars := chars.push '='
  return String.ofList chars.toList

/-- Standard RFC 4648 Base64 decoding (ignores ASCII whitespace). -/
def base64Decode (s : String) : Option ByteArray := Id.run do
  let filtered : Array Char := s.toList.foldl (init := #[]) fun acc c =>
    if c == ' ' || c == '\n' || c == '\r' || c == '\t' then acc else acc.push c
  if filtered.size % 4 != 0 then
    return none
  let mut out := ByteArray.emptyWithCapacity (filtered.size / 4 * 3)
  let mut i := 0
  while i < filtered.size do
    let c0 := filtered[i]!
    let c1 := filtered[i + 1]!
    let c2 := filtered[i + 2]!
    let c3 := filtered[i + 3]!
    match base64Val c0, base64Val c1 with
    | some v0, some v1 =>
      out := out.push (UInt8.ofNat ((v0 <<< 2) ||| (v1 >>> 4)))
      let isLastQuantum := i + 4 == filtered.size
      if c2 != '=' then
        match base64Val c2 with
        | some v2 =>
          out := out.push (UInt8.ofNat (((v1 &&& 0x0f) <<< 4) ||| (v2 >>> 2)))
          if c3 != '=' then
            match base64Val c3 with
            | some v3 =>
              out := out.push (UInt8.ofNat (((v2 &&& 0x03) <<< 6) ||| v3))
            | none => return none
          else if !isLastQuantum then
            return none
        | none => return none
      else if c3 != '=' || !isLastQuantum then
        return none
    | _, _ => return none
    i := i + 4
  return some out

/--
Emscripten compact UTF-8 binary encoding used for `SINGLE_FILE_BINARY_ENCODE=1`
(matches `src/binaryDecode.js` and `tools/link.py:binary_encode` byte-for-byte).
Chooses `'` or `"` to minimize escapes, escapes only quote, `\r`, `\n`, and `\`,
and emits every other byte `d ∈ [0, 255]` as Unicode codepoint `U+00d` in UTF-8.
-/
def binaryEncode (ba : ByteArray) : String := Id.run do
  let mut numSingle := 0
  let mut numDouble := 0
  for i in [:ba.size] do
    let b := ba[i]!.toNat
    if b == '\''.toNat then numSingle := numSingle + 1
    else if b == '"'.toNat then numDouble := numDouble + 1
  let quoteByte : Nat := if numSingle < numDouble then '\''.toNat else '"'.toNat
  let quoteChar : Char := Char.ofNat quoteByte
  let mut chars : Array Char := Array.mkEmpty (ba.size + ba.size / 8 + 2)
  chars := chars.push quoteChar
  for i in [:ba.size] do
    let b := ba[i]!.toNat
    if b == quoteByte then
      chars := chars.push '\\'
      chars := chars.push quoteChar
    else if b == '\r'.toNat then
      chars := chars.push '\\'
      chars := chars.push 'r'
    else if b == '\n'.toNat then
      chars := chars.push '\\'
      chars := chars.push 'n'
    else if b == '\\'.toNat then
      chars := chars.push '\\'
      chars := chars.push '\\'
    else
      chars := chars.push (Char.ofNat b)
  chars := chars.push quoteChar
  return String.ofList chars.toList

end LeanEmscripten.Encoding
