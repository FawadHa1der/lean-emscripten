namespace LeanEmscripten.Encoding

/-- Encode a natural number into unsigned LEB128 bytes (list representation for verification). -/
def encodeUlebList (n : Nat) : List UInt8 :=
  if h : n < 128 then
    [UInt8.ofNat n]
  else
    UInt8.ofNat (n % 128 + 128) :: encodeUlebList (n / 128)
termination_by n
decreasing_by omega

/-- Decode an unsigned LEB128 integer from the front of a byte list, returning `(value, remaining)`. -/
def decodeUlebList : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then
      some (b.toNat, rest)
    else
      match decodeUlebList rest with
      | none => none
      | some (v, rem) => some (b.toNat - 128 + 128 * v, rem)

/-- Encode a natural number into unsigned LEB128 as a `ByteArray`. -/
def encodeUleb (n : Nat) : ByteArray :=
  ByteArray.mk (encodeUlebList n).toArray

/-- Decode an unsigned LEB128 integer from `ba` starting at `offset`, returning `(value, nextOffset)`. -/
def decodeUleb (ba : ByteArray) (offset : Nat) : Option (Nat × Nat) :=
  let rec go (pos shift acc fuel : Nat) : Option (Nat × Nat) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      if h : pos < ba.size then
        let b := ba[pos].toNat
        let acc' := acc + (b &&& 0x7f) * (1 <<< shift)
        if b < 128 then
          some (acc', pos + 1)
        else
          go (pos + 1) (shift + 7) acc' fuel'
      else
        none
  go offset 0 0 (ba.size - offset)

/-- Encode a signed integer into signed LEB128 bytes (list representation for verification). -/
def encodeSlebList (z : Int) : List UInt8 :=
  let q := z / 128
  let r := (z % 128).toNat
  if h : (q = 0 ∧ r < 64) ∨ (q = -1 ∧ r ≥ 64) then
    [UInt8.ofNat r]
  else
    UInt8.ofNat (r + 128) :: encodeSlebList q
termination_by z.natAbs
decreasing_by
  omega

/-- Decode a signed LEB128 integer from the front of a byte list, returning `(value, remaining)`. -/
def decodeSlebList : List UInt8 → Option (Int × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then
      if b.toNat < 64 then
        some ((b.toNat : Int), rest)
      else
        some ((b.toNat : Int) - 128, rest)
    else
      match decodeSlebList rest with
      | none => none
      | some (v, rem) => some (((b.toNat - 128 : Nat) : Int) + 128 * v, rem)

/-- Encode a signed integer into signed LEB128 as a `ByteArray`. -/
def encodeSleb (z : Int) : ByteArray :=
  ByteArray.mk (encodeSlebList z).toArray

/-- Decode a signed LEB128 integer from `ba` starting at `offset`, returning `(value, nextOffset)`. -/
def decodeSleb (ba : ByteArray) (offset : Nat) : Option (Int × Nat) :=
  let rec go (pos shift : Nat) (acc : Int) (fuel : Nat) : Option (Int × Nat) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      if h : pos < ba.size then
        let b := ba[pos].toNat
        let low : Int := ((b &&& 0x7f : Nat) : Int)
        let pow : Int := ((1 <<< shift : Nat) : Int)
        let acc' := acc + low * pow
        if b < 128 then
          let finalVal :=
            if (b &&& 0x40) != 0 then
              acc' - ((1 <<< (shift + 7) : Nat) : Int)
            else
              acc'
          some (finalVal, pos + 1)
        else
          go (pos + 1) (shift + 7) acc' fuel'
      else
        none
  go offset 0 0 (ba.size - offset)

/-- Number of bytes in the unsigned LEB128 encoding of `n`. -/
def ulebSize (n : Nat) : Nat :=
  (encodeUlebList n).length

end LeanEmscripten.Encoding
