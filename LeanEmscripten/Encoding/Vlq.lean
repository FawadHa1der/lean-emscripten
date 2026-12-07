namespace LeanEmscripten.Encoding

def vlqAlphabet : String :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

def vlqDigitToChar (d : Nat) : Char :=
  if d < 26 then Char.ofNat (d + 'A'.toNat)
  else if d < 52 then Char.ofNat (d - 26 + 'a'.toNat)
  else if d < 62 then Char.ofNat (d - 52 + '0'.toNat)
  else if d == 62 then '+'
  else '/'

def charToVlqDigit (c : Char) : Option Nat :=
  let n := c.toNat
  if 'A'.toNat <= n && n <= 'Z'.toNat then some (n - 'A'.toNat)
  else if 'a'.toNat <= n && n <= 'z'.toNat then some (n - 'a'.toNat + 26)
  else if '0'.toNat <= n && n <= '9'.toNat then some (n - '0'.toNat + 52)
  else if c == '+' then some 62
  else if c == '/' then some 63
  else none

/-- Zigzag sign encoding for Source Map v3 VLQ: bit 0 is sign (1 for negative, 0 for non-negative). -/
def toVlqSign (z : Int) : Nat :=
  if z < 0 then
    ((-z).toNat * 2) + 1
  else
    z.toNat * 2

/-- Inverse of `toVlqSign`. -/
def fromVlqSign (n : Nat) : Int :=
  if n % 2 == 1 then
    -((n / 2 : Nat) : Int)
  else
    ((n / 2 : Nat) : Int)

/-- Encode a non-negative VLQ-shifted integer into 5-bit Base64 digits (LSB first, bit 5 = continuation). -/
def encodeVlqNatList (n : Nat) : List Char :=
  if h : n < 32 then
    [vlqDigitToChar n]
  else
    vlqDigitToChar (n % 32 + 32) :: encodeVlqNatList (n / 32)
termination_by n
decreasing_by omega

/-- Decode a non-negative VLQ-shifted integer from the front of a char list. -/
def decodeVlqNatList : List Char → Option (Nat × List Char)
  | [] => none
  | c :: rest =>
    match charToVlqDigit c with
    | none => none
    | some d =>
      if d < 32 then
        some (d, rest)
      else
        match decodeVlqNatList rest with
        | none => none
        | some (v, rem) => some (d - 32 + 32 * v, rem)

/-- Encode a signed integer into a Base64-VLQ char list. -/
def encodeVlqIntList (z : Int) : List Char :=
  encodeVlqNatList (toVlqSign z)

/-- Decode a signed integer from the front of a Base64-VLQ char list. -/
def decodeVlqIntList (cs : List Char) : Option (Int × List Char) :=
  match decodeVlqNatList cs with
  | none => none
  | some (n, rem) => some (fromVlqSign n, rem)

/-- Encode a single signed integer as a Base64-VLQ string. -/
def encodeVlqInt (z : Int) : String :=
  String.ofList (encodeVlqIntList z)

/-- Decode a single signed integer from a Base64-VLQ string (must consume entire string). -/
def decodeVlqInt (s : String) : Option Int :=
  match decodeVlqIntList s.toList with
  | some (z, []) => some z
  | _ => none

/-- Encode a sequence of integers (one Source Map segment) into Base64-VLQ. -/
def encodeVlqSegment (vals : List Int) : String :=
  String.ofList (vals.flatMap encodeVlqIntList)

/-- Decode all integers in a single Source Map VLQ segment. -/
def decodeVlqSegment (seg : String) : Option (List Int) :=
  let rec go (cs : List Char) (acc : List Int) (fuel : Nat) : Option (List Int) :=
    match cs, fuel with
    | [], _ => some acc.reverse
    | _ :: _, 0 => none
    | cs, fuel' + 1 =>
      match decodeVlqIntList cs with
      | none => none
      | some (z, rem) => go rem (z :: acc) fuel'
  go seg.toList [] (seg.length + 1)

end LeanEmscripten.Encoding
