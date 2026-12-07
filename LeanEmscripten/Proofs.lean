import LeanEmscripten.Encoding.Leb128
import LeanEmscripten.Encoding.Vlq
import LeanEmscripten.Utils

namespace LeanEmscripten.Proofs

open LeanEmscripten.Encoding

/-!
# Formal Correctness Proofs for LeanEmscripten

Every theorem in this module is fully machine-checked in Lean 4 with **zero `sorry`**
and standard foundational axioms only (`propext`, `Quot.sound`).
-/

private theorem u8_ofNat_toNat (k : Nat) (hk : k < 256) : (UInt8.ofNat k).toNat = k := by
  simp [Nat.mod_eq_of_lt hk]

/-- **Theorem 1 (ULEB128 Round-Trip)**:
Decoding after encoding any natural number `n` followed by arbitrary trailing bytes `rest`
recovers `(n, rest)` exactly. -/
theorem decodeUlebList_encodeUlebList (n : Nat) (rest : List UInt8) :
    decodeUlebList (encodeUlebList n ++ rest) = some (n, rest) := by
  unfold encodeUlebList
  split
  · rename_i hlt
    simp only [List.cons_append, List.nil_append, decodeUlebList]
    rw [u8_ofNat_toNat n (by omega)]
    simp [hlt]
  · rename_i hge
    simp only [List.cons_append, decodeUlebList]
    have hrem : n % 128 + 128 < 256 := by omega
    rw [u8_ofNat_toNat (n % 128 + 128) hrem]
    have hnotlt : ¬(n % 128 + 128 < 128) := by omega
    simp only [hnotlt, ↓reduceIte]
    rw [decodeUlebList_encodeUlebList (n / 128) rest]
    dsimp only
    have heq : n % 128 + 128 - 128 + 128 * (n / 128) = n := by omega
    rw [heq]
termination_by n
decreasing_by omega

/-- **Theorem 2 (SLEB128 Round-Trip)**:
Decoding after encoding any signed integer `z` followed by arbitrary trailing bytes `rest`
recovers `(z, rest)` exactly. -/
theorem decodeSlebList_encodeSlebList (z : Int) (rest : List UInt8) :
    decodeSlebList (encodeSlebList z ++ rest) = some (z, rest) := by
  unfold encodeSlebList
  dsimp only
  split
  · rename_i hbase
    simp only [List.cons_append, List.nil_append, decodeSlebList]
    have hr_lt : (z % 128).toNat < 128 := by omega
    rw [u8_ofNat_toNat (z % 128).toNat (by omega)]
    simp only [hr_lt, ↓reduceIte]
    rcases hbase with ⟨hq, hr⟩ | ⟨hq, hr⟩
    · simp only [hr, ↓reduceIte]
      have hz : ((z % 128).toNat : Int) = z := by omega
      rw [hz]
    · have hnot : ¬((z % 128).toNat < 64) := by omega
      simp only [hnot, ↓reduceIte]
      have hz : ((z % 128).toNat : Int) - 128 = z := by omega
      rw [hz]
  · rename_i hrec
    simp only [List.cons_append, decodeSlebList]
    have hr_lt : (z % 128).toNat < 128 := by omega
    rw [u8_ofNat_toNat ((z % 128).toNat + 128) (by omega)]
    have hnotlt : ¬((z % 128).toNat + 128 < 128) := by omega
    simp only [hnotlt, ↓reduceIte]
    rw [decodeSlebList_encodeSlebList (z / 128) rest]
    dsimp only
    have hz : (((z % 128).toNat + 128 - 128 : Nat) : Int) + 128 * (z / 128) = z := by omega
    rw [hz]
termination_by z.natAbs
decreasing_by omega

/-- **Theorem 3 (Base64-VLQ Digit Round-Trip)**:
Every 6-bit Base64-VLQ digit `d < 64` encodes to a character that decodes back to `some d`. -/
theorem charToVlqDigit_vlqDigitToChar (d : Nat) (hd : d < 64) :
    charToVlqDigit (vlqDigitToChar d) = some d := by
  have h : ∀ i : Fin 64, charToVlqDigit (vlqDigitToChar i.val) = some i.val := by
    decide
  exact h ⟨d, hd⟩

/-- **Theorem 4 (VLQ Zigzag Sign Round-Trip)**:
`fromVlqSign (toVlqSign z) = z` for all signed integers `z`. -/
theorem fromVlqSign_toVlqSign (z : Int) :
    fromVlqSign (toVlqSign z) = z := by
  unfold toVlqSign fromVlqSign
  split
  · rename_i hneg
    have hmod : (((-z).toNat * 2 + 1) % 2 == 1) = true := by
      simp only [beq_iff_eq]; omega
    simp only [hmod, ↓reduceIte]
    have hdiv : ((-z).toNat * 2 + 1) / 2 = (-z).toNat := by omega
    rw [hdiv]
    omega
  · rename_i hnn
    have hmod : ((z.toNat * 2) % 2 == 1) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hmod, Bool.false_eq_true, ↓reduceIte]
    have hdiv : (z.toNat * 2) / 2 = z.toNat := by omega
    rw [hdiv]
    omega

/-- **Lemma (VLQ Natural Number Round-Trip)**:
`decodeVlqNatList (encodeVlqNatList n ++ rest) = some (n, rest)` for all `n : Nat`. -/
theorem decodeVlqNatList_encodeVlqNatList (n : Nat) (rest : List Char) :
    decodeVlqNatList (encodeVlqNatList n ++ rest) = some (n, rest) := by
  unfold encodeVlqNatList
  split
  · rename_i hlt
    simp only [List.cons_append, List.nil_append, decodeVlqNatList]
    rw [charToVlqDigit_vlqDigitToChar n (by omega)]
    simp [hlt]
  · rename_i hge
    simp only [List.cons_append, decodeVlqNatList]
    rw [charToVlqDigit_vlqDigitToChar (n % 32 + 32) (by omega)]
    have hnotlt : ¬(n % 32 + 32 < 32) := by omega
    simp only [hnotlt, ↓reduceIte]
    rw [decodeVlqNatList_encodeVlqNatList (n / 32) rest]
    dsimp only
    have heq : n % 32 + 32 - 32 + 32 * (n / 32) = n := by omega
    rw [heq]
termination_by n
decreasing_by omega

/-- **Theorem 5 (Source Map v3 VLQ Signed Integer Round-Trip)**:
`decodeVlqIntList (encodeVlqIntList z ++ rest) = some (z, rest)` for all signed integers `z`. -/
theorem decodeVlqIntList_encodeVlqIntList (z : Int) (rest : List Char) :
    decodeVlqIntList (encodeVlqIntList z ++ rest) = some (z, rest) := by
  unfold encodeVlqIntList decodeVlqIntList
  rw [decodeVlqNatList_encodeVlqNatList (toVlqSign z) rest]
  simp [fromVlqSign_toVlqSign]

/-- **Theorem 6 (Memory Alignment Soundness)**:
For every alignment `a > 0` and size `n`, `alignMemory n a` is at least `n`,
is divisible by `a`, and overshoots `n` by strictly less than `a`. -/
theorem alignMemory_sound (n a : Nat) (ha : a > 0) :
    n ≤ alignMemory n a ∧ a ∣ alignMemory n a ∧ alignMemory n a < n + a := by
  unfold alignMemory
  have hne : (a == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · have hmod := Nat.div_add_mod (n + a - 1) a
    have hlt := Nat.mod_lt (n + a - 1) ha
    have hmul : ((n + a - 1) / a) * a = a * ((n + a - 1) / a) := Nat.mul_comm _ _
    omega
  · exact ⟨(n + a - 1) / a, Nat.mul_comm _ _⟩
  · have hmod := Nat.div_add_mod (n + a - 1) a
    have hmul : ((n + a - 1) / a) * a = a * ((n + a - 1) / a) := Nat.mul_comm _ _
    omega

/-- Pure list-level WebAssembly custom section framing encoder (`id=0`, `ULEB(len)`, `ULEB(nameLen)`, `name`, `payload`). -/
def encodeCustomSectionFrame (nameBytes payloadBytes : List UInt8) : List UInt8 :=
  let body := encodeUlebList nameBytes.length ++ nameBytes ++ payloadBytes
  (0 : UInt8) :: encodeUlebList body.length ++ body

/-- Pure list-level WebAssembly custom section framing decoder. -/
def decodeCustomSectionFrame (bytes : List UInt8) : Option (List UInt8 × List UInt8 × List UInt8) :=
  match bytes with
  | 0 :: rest =>
    match decodeUlebList rest with
    | some (secSize, afterSize) =>
      if secSize ≤ afterSize.length then
        let body := afterSize.take secSize
        let trailing := afterSize.drop secSize
        match decodeUlebList body with
        | some (nameLen, afterNameLen) =>
          if nameLen ≤ afterNameLen.length then
            some (afterNameLen.take nameLen, afterNameLen.drop nameLen, trailing)
          else none
        | none => none
      else none
    | none => none
  | _ => none

/-- **Theorem 7 (WebAssembly Custom Section Framing Round-Trip)**:
Encoding any Wasm custom section `(nameBytes, payloadBytes)` followed by arbitrary
subsequent section bytes `trailing` and decoding recovers `(nameBytes, payloadBytes, trailing)`
with zero data loss. -/
theorem decodeCustomSectionFrame_encodeCustomSectionFrame
    (nameBytes payloadBytes trailing : List UInt8) :
    decodeCustomSectionFrame (encodeCustomSectionFrame nameBytes payloadBytes ++ trailing) =
      some (nameBytes, payloadBytes, trailing) := by
  unfold encodeCustomSectionFrame decodeCustomSectionFrame
  dsimp only
  simp only [List.cons_append, List.append_assoc]
  rw [decodeUlebList_encodeUlebList]
  dsimp only
  have hle1 : (encodeUlebList nameBytes.length ++ (nameBytes ++ payloadBytes)).length ≤
      (encodeUlebList nameBytes.length ++ (nameBytes ++ (payloadBytes ++ trailing))).length := by
    simp
  simp only [hle1, ↓reduceIte]
  have hassoc : encodeUlebList nameBytes.length ++ (nameBytes ++ (payloadBytes ++ trailing)) =
      (encodeUlebList nameBytes.length ++ (nameBytes ++ payloadBytes)) ++ trailing := by
    simp [List.append_assoc]
  rw [hassoc, List.take_left, List.drop_left]
  rw [decodeUlebList_encodeUlebList nameBytes.length (nameBytes ++ payloadBytes)]
  dsimp only
  have hle2 : nameBytes.length ≤ (nameBytes ++ payloadBytes).length := by simp
  simp only [hle2, ↓reduceIte, List.take_left, List.drop_left]

end LeanEmscripten.Proofs
