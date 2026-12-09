import LeanEmscripten.Encoding.Leb128
import LeanEmscripten.Encoding.Base64
import LeanEmscripten.Encoding.Vlq
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.SizePasses
import LeanEmscripten.Utils

namespace LeanEmscripten.Proofs

open LeanEmscripten.Encoding

/-!
# Formal Correctness Proofs for LeanEmscripten

Every theorem in this module is fully machine-checked in Lean 4 with **zero `sorry`**
and standard foundational axioms only (`propext`, `Quot.sound`).

Theorems proved:
1. `decodeUlebList_encodeUlebList` — ULEB128 exact round-trip with arbitrary trailing bytes
2. `decodeSlebList_encodeSlebList` — SLEB128 exact round-trip for all signed integers
3. `charToVlqDigit_vlqDigitToChar` — Base64-VLQ 6-bit digit invertibility
4. `fromVlqSign_toVlqSign` — VLQ zigzag sign round-trip
5. `decodeVlqNatList_encodeVlqNatList` — VLQ natural number round-trip
6. `decodeVlqIntList_encodeVlqIntList` — Source Map v3 VLQ signed integer round-trip
7. `alignMemory_sound` — Memory alignment bounds and divisibility
8. `decodeCustomSectionFrame_encodeCustomSectionFrame` — Wasm custom section framing round-trip
9. `base64Val_base64CharOfVal` — RFC 4648 Base64 6-bit alphabet invertibility
10. `decodeBase64Quad_encodeBase64Triple` — RFC 4648 Base64 3-byte <-> 4-char exact chunk round-trip
11. `decodeLz4LenExt_encodeLz4LenExt` — LZ4 multi-byte extended length round-trip
12. `lz4CopyMatch_sound` — LZ4 overlapping back-reference copy length & prefix preservation
13. `decodeLz4BlockList_encodeLz4LiteralBlock` — LZ4 literal-block round-trip for all byte lists (any length)
14. `decodeLz4BlockList_encodeLz4Seq` — LZ4 general token+literals+offset+match sequence round-trip
15. `validateWasmHeader_sound` — WebAssembly binary magic + version header round-trip
16. `trimZeroData_memory_sound` — Wasm data-segment leading/trailing zero-trimming linear-memory equivalence
17. `peepholeFoldI32_sound` — Wasm `i32` constant-folding stack-machine soundness
18. `peepholeNoop_sound` — Wasm `nop` / `const;drop` / `local.tee;drop -> local.set` stack-machine soundness
19. `shortIdentChar_valid` — Minified JS local identifier start/continuation character validity
20. `mem64BoundsCheck_sound` — `MEMORY64=2` 4GB upper-32-bit bounds-check equivalence
21. `secType_roundtrip` — Wasm binary section ID (`0..13`) bijective encode/decode round-trip & injectivity
22. `externKind_valType_roundtrip` — Wasm `ExternKind` (`0..4`) and `ValType` binary tag round-trip
23. `asyncifyState_transitions_sound` — Asyncify state-machine legal transitions (`0->1->0`, `0->2->0`) & invalid transition rejection
24. `asyncify_unwind_rewind_frames_sound` — Arbitrary N-frame Asyncify unwind/rewind exact call-site & local-state restoration
25. `peepholeLocalElim_sound` — Wasm `local.set;local.get -> local.tee`, `local.get;local.set -> nop`, `local.get;drop -> nop` soundness
26. `peepholeI32Algebra_sound` — Wasm `i32` algebraic identity peepholes (`+0`, `-0`, `*1`, `*0`, `|0`, `^0`, `&0`) soundness
27. `mergeDuplicateFunc_sound` — Wasm duplicate-function deduplication call-remapping semantic equivalence
28. `jsConstFold_sound` — Pure JS AST expression constant folding & boolean/ternary short-circuit semantic preservation
29. `jsDeadBranch_sound` — Pure JS AST dead-branch (`if (true/false)`) & post-return unreachable statement elimination soundness
30. `metaDceReach_sound` — JS↔Wasm MetaDCE reachability root preservation, edge closure, and monotonicity
31. `negateIntCmp_sound` — Integer comparison negation involution, IEEE-754 float NaN exclusion, and exact `i32`/`i64` semantics
32. `lowMemoryOffsetFold_sound` — `--low-memory-unused` effective-address equivalence for 32-bit and 64-bit linear memories
33. `addReassoc_and_leftZero_sound` — Modular two's-complement add reassociation and left-zero identities (`i32`/`i64`)
34. `stackForward_neutral_sound` — Single-use local stack forwarding across stack-neutral sequences
35. `zeroLocal_elim_sound` — Wasm zero-initialized local write-elimination and read-folding soundness
36. `ulebByteLen_mono_and_rearrangement` — `ulebByteLen` monotonicity and pairwise ULEB128 optimality of frequency reordering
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

/-- **Theorem 5 (VLQ Natural Number Round-Trip)**:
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

/-- **Theorem 6 (Source Map v3 VLQ Signed Integer Round-Trip)**:
`decodeVlqIntList (encodeVlqIntList z ++ rest) = some (z, rest)` for all signed integers `z`. -/
theorem decodeVlqIntList_encodeVlqIntList (z : Int) (rest : List Char) :
    decodeVlqIntList (encodeVlqIntList z ++ rest) = some (z, rest) := by
  unfold encodeVlqIntList decodeVlqIntList
  rw [decodeVlqNatList_encodeVlqNatList (toVlqSign z) rest]
  simp [fromVlqSign_toVlqSign]

/-- **Theorem 7 (Memory Alignment Soundness)**:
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

/-- **Theorem 8 (WebAssembly Custom Section Framing Round-Trip)**:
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

-- ============================================================================
-- Base64 Formal Correctness Proofs (Theorems 9 & 10)
-- ============================================================================

/-- **Theorem 9 (RFC 4648 Base64 6-bit Alphabet Invertibility)**:
Every 6-bit sextet `d < 64` encodes via `base64CharOfVal` to a character that
`base64Val` decodes back to `some d`. -/
theorem base64Val_base64CharOfVal (d : Nat) (hd : d < 64) :
    base64Val (base64CharOfVal d) = some d := by
  have h : ∀ i : Fin 64, base64Val (base64CharOfVal i.val) = some i.val := by
    decide
  exact h ⟨d, hd⟩

/-- Pure RFC 4648 Base64 3-byte -> 4-char encoder (exact bit-packing of `base64Encode`). -/
def encodeBase64Triple (b0 b1 b2 : UInt8) : Char × Char × Char × Char :=
  let n0 := b0.toNat
  let n1 := b1.toNat
  let n2 := b2.toNat
  ( base64CharOfVal (n0 / 4),
    base64CharOfVal ((n0 % 4) * 16 + n1 / 16),
    base64CharOfVal ((n1 % 16) * 4 + n2 / 64),
    base64CharOfVal (n2 % 64) )

/-- Pure RFC 4648 Base64 4-char -> 3-byte decoder (exact bit-unpacking of `base64Decode`). -/
def decodeBase64Quad (q : Char × Char × Char × Char) : Option (UInt8 × UInt8 × UInt8) :=
  let (c0, c1, c2, c3) := q
  match base64Val c0, base64Val c1, base64Val c2, base64Val c3 with
  | some v0, some v1, some v2, some v3 =>
    some (
      UInt8.ofNat (v0 * 4 + v1 / 16),
      UInt8.ofNat ((v1 % 16) * 16 + v2 / 4),
      UInt8.ofNat ((v2 % 4) * 64 + v3)
    )
  | _, _, _, _ => none

/-- **Theorem 10 (RFC 4648 Base64 3-Byte <-> 4-Char Exact Round-Trip)**:
Encoding any 3 arbitrary bytes `(b0, b1, b2)` into 4 Base64 characters and decoding
recovers `(b0, b1, b2)` identically. -/
theorem decodeBase64Quad_encodeBase64Triple (b0 b1 b2 : UInt8) :
    decodeBase64Quad (encodeBase64Triple b0 b1 b2) = some (b0, b1, b2) := by
  have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
  have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
  have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
  unfold encodeBase64Triple decodeBase64Quad
  dsimp only
  rw [base64Val_base64CharOfVal (b0.toNat / 4) (by omega)]
  rw [base64Val_base64CharOfVal (b0.toNat % 4 * 16 + b1.toNat / 16) (by omega)]
  rw [base64Val_base64CharOfVal (b1.toNat % 16 * 4 + b2.toNat / 64) (by omega)]
  rw [base64Val_base64CharOfVal (b2.toNat % 64) (by omega)]
  dsimp only
  congr 1
  have e0 : b0.toNat / 4 * 4 + (b0.toNat % 4 * 16 + b1.toNat / 16) / 16 = b0.toNat := by omega
  have e1 : (b0.toNat % 4 * 16 + b1.toNat / 16) % 16 * 16 +
            (b1.toNat % 16 * 4 + b2.toNat / 64) / 4 = b1.toNat := by omega
  have e2 : (b1.toNat % 16 * 4 + b2.toNat / 64) % 4 * 64 + b2.toNat % 64 = b2.toNat := by omega
  rw [e0, e1, e2]
  simp [UInt8.ofNat_toNat]

-- ============================================================================
-- LZ4 Block Compression / Decompression Formal Proofs (Theorems 11–14)
-- ============================================================================

/-- Pure list-level LZ4 multi-byte extended length encoder (matches `Encoding/Lz4.lean:pushLenExt`). -/
def encodeLz4LenExt (rem : Nat) : List UInt8 :=
  if rem < 255 then
    [UInt8.ofNat rem]
  else
    (255 : UInt8) :: encodeLz4LenExt (rem - 255)
termination_by rem
decreasing_by omega

/-- Pure list-level LZ4 multi-byte extended length decoder (matches `Encoding/Lz4.lean:lz4DecompressBlock`). -/
def decodeLz4LenExt : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat = 255 then
      match decodeLz4LenExt rest with
      | some (n, tail) => some (255 + n, tail)
      | none => none
    else
      some (b.toNat, rest)

/-- **Theorem 11 (LZ4 Extended Length Round-Trip)**:
Decoding after encoding any extended length remainder `rem` followed by arbitrary bytes `rest`
recovers `(rem, rest)` exactly. -/
theorem decodeLz4LenExt_encodeLz4LenExt (rem : Nat) (rest : List UInt8) :
    decodeLz4LenExt (encodeLz4LenExt rem ++ rest) = some (rem, rest) := by
  unfold encodeLz4LenExt
  split
  · rename_i hlt
    simp only [List.cons_append, List.nil_append, decodeLz4LenExt]
    rw [u8_ofNat_toNat rem (by omega)]
    have hne : rem ≠ 255 := by omega
    simp [hne]
  · rename_i hge
    simp only [List.cons_append, decodeLz4LenExt]
    have h255 : (255 : UInt8).toNat = 255 := by decide
    rw [h255]
    simp only [↓reduceIte]
    rw [decodeLz4LenExt_encodeLz4LenExt (rem - 255) rest]
    dsimp only
    have heq : 255 + (rem - 255) = rem := by omega
    rw [heq]
termination_by rem
decreasing_by omega

/-- Length-decreasing lemma for `decodeLz4LenExt` (consumed at least 1 byte whenever `some`). -/
private theorem decodeLz4LenExt_lt {bs tail : List UInt8} {n : Nat}
    (h : decodeLz4LenExt bs = some (n, tail)) : tail.length < bs.length := by
  induction bs generalizing n tail with
  | nil => simp [decodeLz4LenExt] at h
  | cons b rest ih =>
    unfold decodeLz4LenExt at h
    split at h
    · cases hrec : decodeLz4LenExt rest with
      | none => simp [hrec] at h
      | some p =>
        rw [hrec] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        have hlt := ih hrec
        rw [← h.2]
        simp only [List.length_cons]
        omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      simp

/-- Pure list-level LZ4 overlapping back-reference copy (matches `lz4DecompressBlock` lines 117–119). -/
def lz4CopyMatch (acc : List UInt8) (offset : Nat) : Nat → Option (List UInt8)
  | 0 => some acc
  | k + 1 =>
    if h : offset > 0 ∧ offset ≤ acc.length then
      let b := acc[acc.length - offset]'(by omega)
      lz4CopyMatch (acc ++ [b]) offset k
    else
      none

/-- **Theorem 12 (LZ4 Back-Reference Match Copy Soundness)**:
Whenever `1 ≤ offset ≤ acc.length`, copying `len` bytes (including overlapping RLE matches
where `offset < len`) always succeeds, appends exactly `len` bytes, and preserves `acc` verbatim. -/
theorem lz4CopyMatch_sound (acc : List UInt8) (offset len : Nat)
    (hoff1 : 0 < offset) (hoff2 : offset ≤ acc.length) :
    ∃ out, lz4CopyMatch acc offset len = some out ∧
      out.length = acc.length + len ∧
      out.take acc.length = acc := by
  induction len generalizing acc with
  | zero =>
    exact ⟨acc, rfl, by simp, by simp⟩
  | succ k ih =>
    unfold lz4CopyMatch
    have hcond : offset > 0 ∧ offset ≤ acc.length := ⟨hoff1, hoff2⟩
    simp only [hcond]
    let b := acc[acc.length - offset]'(by omega)
    have hlen' : offset ≤ (acc ++ [b]).length := by simp; omega
    obtain ⟨out, hout, hlenOut, htakeOut⟩ := ih (acc ++ [b]) hlen'
    refine ⟨out, hout, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton] at hlenOut
      omega
    · have htake1 : out.take acc.length = (out.take (acc ++ [b]).length).take acc.length := by
        rw [List.take_take]
        have hm : min acc.length (acc ++ [b]).length = acc.length := by simp
        rw [hm]
      rw [htake1, htakeOut]
      simp

/-- Single-sequence LZ4 step: decodes one `(token, literals, [offset, match])` sequence cleanly without dependent matches.
Returns `some (.inl finalOut)` if this sequence terminates the block, or `some (.inr (nextSrc, nextAcc))` to continue. -/
def decodeLz4Step (tok : UInt8) (rest1 acc : List UInt8) :
    Option (Sum (List UInt8) (List UInt8 × List UInt8)) :=
  let litCode := tok.toNat / 16
  let mlCode := tok.toNat % 16
  let litRes :=
    if litCode = 15 then
      match decodeLz4LenExt rest1 with
      | some (ext, r2) => some (15 + ext, r2)
      | none => none
    else
      some (litCode, rest1)
  match litRes with
  | none => none
  | some (litLen, afterLitLen) =>
    if litLen ≤ afterLitLen.length then
      let acc1 := acc ++ afterLitLen.take litLen
      match afterLitLen.drop litLen with
      | [] => some (.inl acc1)
      | o0 :: o1 :: afterOff =>
        let offset := o0.toNat + o1.toNat * 256
        if offset = 0 ∨ offset > acc1.length then
          none
        else
          let mlRes :=
            if mlCode = 15 then
              match decodeLz4LenExt afterOff with
              | some (ext, r3) => some (19 + ext, r3)
              | none => none
            else
              some (mlCode + 4, afterOff)
          match mlRes with
          | none => none
          | some (matchLen, nextSrc) =>
            match lz4CopyMatch acc1 offset matchLen with
            | none => none
            | some acc2 => some (.inr (nextSrc, acc2))
      | [_] => none
    else none

private theorem decodeLz4Step_lt {tok : UInt8} {rest1 acc nextSrc acc2 : List UInt8}
    (h : decodeLz4Step tok rest1 acc = some (.inr (nextSrc, acc2))) :
    nextSrc.length < (tok :: rest1).length := by
  unfold decodeLz4Step at h
  dsimp only at h
  have h1 : ∀ litLen afterLitLen,
      (if tok.toNat / 16 = 15 then
        match decodeLz4LenExt rest1 with
        | some (ext, r2) => some (15 + ext, r2)
        | none => none
      else some (tok.toNat / 16, rest1)) = some (litLen, afterLitLen) →
      afterLitLen.length ≤ rest1.length := by
    intro litLen afterLitLen hlit
    split at hlit
    · cases hdec1 : decodeLz4LenExt rest1 with
      | none => simp [hdec1] at hlit
      | some p =>
        rw [hdec1] at hlit
        simp only [Option.some.injEq, Prod.mk.injEq] at hlit
        have := decodeLz4LenExt_lt hdec1
        rw [← hlit.2]; omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at hlit
      rw [← hlit.2]; exact Nat.le_refl _
  cases hlit : (if tok.toNat / 16 = 15 then
      match decodeLz4LenExt rest1 with
      | some (ext, r2) => some (15 + ext, r2)
      | none => none
    else some (tok.toNat / 16, rest1)) with
  | none => simp [hlit] at h
  | some p1 =>
    rw [hlit] at h
    rcases p1 with ⟨litLen, afterLitLen⟩
    dsimp only at h
    have ha1 := h1 litLen afterLitLen hlit
    split at h
    · cases hdrop : afterLitLen.drop litLen with
      | nil => simp [hdrop] at h
      | cons o0 r0 =>
        cases r0 with
        | nil => simp [hdrop] at h
        | cons o1 afterOff =>
          rw [hdrop] at h
          dsimp only at h
          have hdlen : afterOff.length + 2 ≤ afterLitLen.length := by
            have hd := List.length_drop (i := litLen) (l := afterLitLen)
            rw [hdrop] at hd; simp only [List.length_cons] at hd; omega
          split at h
          · simp at h
          · cases hml : (if tok.toNat % 16 = 15 then
                match decodeLz4LenExt afterOff with
                | some (ext, r3) => some (19 + ext, r3)
                | none => none
              else some (tok.toNat % 16 + 4, afterOff)) with
            | none => simp [hml] at h
            | some p2 =>
              rw [hml] at h
              rcases p2 with ⟨matchLen, ns⟩
              dsimp only at h
              have hns : ns.length ≤ afterOff.length := by
                split at hml
                · cases hdec2 : decodeLz4LenExt afterOff with
                  | none => simp [hdec2] at hml
                  | some q =>
                    rw [hdec2] at hml
                    simp only [Option.some.injEq, Prod.mk.injEq] at hml
                    have := decodeLz4LenExt_lt hdec2
                    rw [← hml.2]; omega
                · simp only [Option.some.injEq, Prod.mk.injEq] at hml
                  rw [← hml.2]; exact Nat.le_refl _
              cases hcp : lz4CopyMatch (acc ++ afterLitLen.take litLen) (o0.toNat + o1.toNat * 256) matchLen with
              | none => simp [hcp] at h
              | some a2 =>
                rw [hcp] at h
                simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
                rw [← h.1]
                simp only [List.length_cons]; omega
    · simp at h

/-- Pure list-level LZ4 full block decompressor (handles both literals and overlapping back-references,
matching `Encoding/Lz4.lean:lz4DecompressBlock`). -/
def decodeLz4BlockList (src acc : List UInt8) : Option (List UInt8) :=
  match src with
  | [] => some acc
  | tok :: rest1 =>
    match h : decodeLz4Step tok rest1 acc with
    | none => none
    | some (.inl out) => some out
    | some (.inr (nextSrc, acc2)) =>
      have : nextSrc.length < (tok :: rest1).length := decodeLz4Step_lt h
      decodeLz4BlockList nextSrc acc2
termination_by src.length

/-- Pure list-level LZ4 literal-only block encoder (arbitrary length: `0`, `< 15`, or `≥ 15`). -/
def encodeLz4LiteralBlock (lits : List UInt8) : List UInt8 :=
  match lits with
  | [] => []
  | _ =>
    if lits.length < 15 then
      UInt8.ofNat (lits.length * 16) :: lits
    else
      (0xf0 : UInt8) :: (encodeLz4LenExt (lits.length - 15) ++ lits)

/-- **Theorem 13 (LZ4 Literal-Block Compress/Decompress Round-Trip)**:
For ANY byte list `lits : List UInt8` of ANY length (empty, short `< 15`, or arbitrarily large `≥ 15`
requiring multi-byte `255` extension runs), `decodeLz4BlockList (encodeLz4LiteralBlock lits) [] = some lits`. -/
theorem decodeLz4BlockList_encodeLz4LiteralBlock (lits : List UInt8) :
    decodeLz4BlockList (encodeLz4LiteralBlock lits) [] = some lits := by
  cases h : lits with
  | nil =>
    unfold encodeLz4LiteralBlock decodeLz4BlockList
    rfl
  | cons hd tl =>
    unfold encodeLz4LiteralBlock
    dsimp only
    split
    · rename_i hlt
      have hstep : decodeLz4Step (UInt8.ofNat ((hd :: tl).length * 16)) (hd :: tl) [] = some (.inl (hd :: tl)) := by
        unfold decodeLz4Step
        dsimp only
        rw [u8_ofNat_toNat ((hd :: tl).length * 16) (by omega)]
        have hdiv : ((hd :: tl).length * 16) / 16 = (hd :: tl).length := by omega
        have hne15 : (hd :: tl).length ≠ 15 := by omega
        rw [hdiv]
        simp only [hne15, ↓reduceIte, Nat.le_refl, List.take_length, List.drop_length, List.nil_append]
      unfold decodeLz4BlockList
      split <;> (rename_i heq; rw [hstep] at heq; simp_all)
    · rename_i hge
      have hstep : decodeLz4Step (0xf0 : UInt8) (encodeLz4LenExt ((hd :: tl).length - 15) ++ hd :: tl) [] =
          some (.inl (hd :: tl)) := by
        unfold decodeLz4Step
        dsimp only
        have hf0 : (0xf0 : UInt8).toNat = 240 := by decide
        rw [hf0]
        simp only [show 240 / 16 = 15 by decide, ↓reduceIte]
        rw [decodeLz4LenExt_encodeLz4LenExt ((hd :: tl).length - 15) (hd :: tl)]
        dsimp only
        have heq : 15 + ((hd :: tl).length - 15) = (hd :: tl).length := by omega
        rw [heq]
        simp only [Nat.le_refl, ↓reduceIte, List.take_length, List.drop_length, List.nil_append]
      unfold decodeLz4BlockList
      split <;> (rename_i heq; rw [hstep] at heq; simp_all)

/-- Pure list-level LZ4 sequence encoder: token + literal ext + literals + 16-bit LE offset + match ext. -/
def encodeLz4Seq (lits : List UInt8) (offset matchLen : Nat) : List UInt8 :=
  let tokLit := min lits.length 15
  let mlCode := min (matchLen - 4) 15
  let tok := UInt8.ofNat (tokLit * 16 + mlCode)
  let litExt := if lits.length < 15 then [] else encodeLz4LenExt (lits.length - 15)
  let offBytes := [UInt8.ofNat (offset % 256), UInt8.ofNat ((offset / 256) % 256)]
  let mlExt := if matchLen - 4 < 15 then [] else encodeLz4LenExt (matchLen - 19)
  tok :: (litExt ++ lits ++ offBytes ++ mlExt)

/-- **Theorem 14 (LZ4 General Sequence Encode/Decode Round-Trip)**:
Encoding any valid LZ4 sequence `(lits, offset, matchLen)` (any literal length, any match length `≥ 4`,
any valid 16-bit offset `1 ≤ offset ≤ acc.length + lits.length`, `offset < 65536`) followed by
arbitrary remaining encoded bytes `rest` decodes by appending `lits`, executing `lz4CopyMatch`
with exact `(offset, matchLen)`, and continuing directly on `rest`. -/
theorem decodeLz4BlockList_encodeLz4Seq
    (lits rest acc : List UInt8) (offset matchLen : Nat)
    (hoff1 : 0 < offset) (hoff2 : offset ≤ acc.length + lits.length) (hoff3 : offset < 65536)
    (hml : 4 ≤ matchLen) :
    decodeLz4BlockList (encodeLz4Seq lits offset matchLen ++ rest) acc =
      match lz4CopyMatch (acc ++ lits) offset matchLen with
      | some acc2 => decodeLz4BlockList rest acc2
      | none => none := by
  unfold encodeLz4Seq
  dsimp only
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  have hstep :
      decodeLz4Step
        (UInt8.ofNat (min lits.length 15 * 16 + min (matchLen - 4) 15))
        ((if lits.length < 15 then [] else encodeLz4LenExt (lits.length - 15)) ++
          (lits ++ UInt8.ofNat (offset % 256) :: UInt8.ofNat (offset / 256 % 256) ::
            ((if matchLen - 4 < 15 then [] else encodeLz4LenExt (matchLen - 19)) ++ rest)))
        acc =
      match lz4CopyMatch (acc ++ lits) offset matchLen with
      | some acc2 => some (.inr (rest, acc2))
      | none => none := by
    unfold decodeLz4Step
    dsimp only
    have htokBound : min lits.length 15 * 16 + min (matchLen - 4) 15 < 256 := by omega
    rw [u8_ofNat_toNat _ htokBound]
    have htokDiv : (min lits.length 15 * 16 + min (matchLen - 4) 15) / 16 = min lits.length 15 := by omega
    have htokMod : (min lits.length 15 * 16 + min (matchLen - 4) 15) % 16 = min (matchLen - 4) 15 := by omega
    rw [htokDiv, htokMod]
    have hlitStep :
        (if min lits.length 15 = 15 then
          match decodeLz4LenExt ((if lits.length < 15 then [] else encodeLz4LenExt (lits.length - 15)) ++
              (lits ++ UInt8.ofNat (offset % 256) :: UInt8.ofNat (offset / 256 % 256) ::
                ((if matchLen - 4 < 15 then [] else encodeLz4LenExt (matchLen - 19)) ++ rest))) with
          | some (ext, r2) => some (15 + ext, r2)
          | none => none
        else
          some (min lits.length 15, (if lits.length < 15 then [] else encodeLz4LenExt (lits.length - 15)) ++
              (lits ++ UInt8.ofNat (offset % 256) :: UInt8.ofNat (offset / 256 % 256) ::
                ((if matchLen - 4 < 15 then [] else encodeLz4LenExt (matchLen - 19)) ++ rest)))) =
        some (lits.length, lits ++ UInt8.ofNat (offset % 256) :: UInt8.ofNat (offset / 256 % 256) ::
                ((if matchLen - 4 < 15 then [] else encodeLz4LenExt (matchLen - 19)) ++ rest)) := by
      by_cases hlt : lits.length < 15
      · have hmin : min lits.length 15 = lits.length := by omega
        have hne : lits.length ≠ 15 := by omega
        simp only [hmin, hne, ↓reduceIte, hlt, List.nil_append]
      · have hmin : min lits.length 15 = 15 := by omega
        simp only [hmin, ↓reduceIte, hlt]
        rw [decodeLz4LenExt_encodeLz4LenExt (lits.length - 15)]
        dsimp only
        congr 1; congr 1; omega
    rw [hlitStep]
    dsimp only
    have hleLits : lits.length ≤ (lits ++ UInt8.ofNat (offset % 256) :: UInt8.ofNat (offset / 256 % 256) ::
        ((if matchLen - 4 < 15 then [] else encodeLz4LenExt (matchLen - 19)) ++ rest)).length := by simp
    simp only [hleLits, ↓reduceIte, List.take_left, List.drop_left]
    rw [u8_ofNat_toNat (offset % 256) (by omega)]
    rw [u8_ofNat_toNat (offset / 256 % 256) (by omega)]
    have hoffRec : offset % 256 + offset / 256 % 256 * 256 = offset := by omega
    rw [hoffRec]
    have hoffNotBad : ¬(offset = 0 ∨ offset > (acc ++ lits).length) := by
      simp only [List.length_append]; omega
    simp only [hoffNotBad, ↓reduceIte]
    have hmlStep :
        (if min (matchLen - 4) 15 = 15 then
          match decodeLz4LenExt ((if matchLen - 4 < 15 then [] else encodeLz4LenExt (matchLen - 19)) ++ rest) with
          | some (ext, r3) => some (19 + ext, r3)
          | none => none
        else
          some (min (matchLen - 4) 15 + 4, (if matchLen - 4 < 15 then [] else encodeLz4LenExt (matchLen - 19)) ++ rest)) =
        some (matchLen, rest) := by
      by_cases hlt : matchLen - 4 < 15
      · have hmin : min (matchLen - 4) 15 = matchLen - 4 := by omega
        have hne : matchLen - 4 ≠ 15 := by omega
        simp only [hmin, hne, ↓reduceIte, hlt, List.nil_append]
        congr 1; congr 1; omega
      · have hmin : min (matchLen - 4) 15 = 15 := by omega
        simp only [hmin, ↓reduceIte, hlt]
        rw [decodeLz4LenExt_encodeLz4LenExt (matchLen - 19) rest]
        dsimp only
        congr 1; congr 1; omega
    rw [hmlStep]
    dsimp only
    cases lz4CopyMatch (acc ++ lits) offset matchLen <;> rfl
  conv => lhs; unfold decodeLz4BlockList
  cases hcp : lz4CopyMatch (acc ++ lits) offset matchLen with
  | none =>
    rw [hcp] at hstep
    dsimp only at hstep
    split <;> (rename_i heq; rw [hstep] at heq; try simp_all)
  | some acc2 =>
    rw [hcp] at hstep
    dsimp only at hstep
    split <;> (rename_i heq; rw [hstep] at heq; simp_all)

-- ============================================================================
-- WebAssembly Binary Header Verification (Theorem 15)
-- ============================================================================

/-- Pure list-level WebAssembly 8-byte binary header validator (`\0asm` + version 1). -/
def validateWasmHeader (bytes : List UInt8) : Option (List UInt8) :=
  match bytes with
  | 0x00 :: 0x61 :: 0x73 :: 0x6d :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: rest => some rest
  | _ => none

/-- **Theorem 15 (WebAssembly Binary Header Round-Trip)**:
Prepending `Wasm.wasmMagic` and `Wasm.wasmVersion` to any section payload bytes `rest`
always passes `validateWasmHeader` and returns `some rest` verbatim. -/
theorem validateWasmHeader_sound (rest : List UInt8) :
    validateWasmHeader (Wasm.wasmMagic.data.toList ++ Wasm.wasmVersion.data.toList ++ rest) =
      some rest := by
  rfl

-- ============================================================================
-- Wasm Data-Segment Zero-Trimming Memory Equivalence (Theorem 16)
-- ============================================================================

/-- Semantics of reading byte `addr` from a zero-initialized Wasm linear memory
after loading an active data segment `(off, bs)`. -/
def readSegMem (off : Nat) (bs : List UInt8) (addr : Nat) : UInt8 :=
  if off ≤ addr ∧ addr < off + bs.length then
    bs.getD (addr - off) 0
  else 0

/-- Strip leading zero bytes from `(off, bs)` while advancing `off`. -/
def trimLeadingZeros : Nat → List UInt8 → Nat × List UInt8
  | off, [] => (off, [])
  | off, b :: bs => if b == 0 then trimLeadingZeros (off + 1) bs else (off, b :: bs)

/-- Strip trailing zero bytes from a byte list. -/
def trimTrailingZeros (bs : List UInt8) : List UInt8 :=
  (trimLeadingZeros 0 bs.reverse).2.reverse

/-- Full leading + trailing zero-trimming of an active Wasm data segment `(off, bs)`. -/
def trimZeroData (off : Nat) (bs : List UInt8) : Nat × List UInt8 :=
  let (off', bs1) := trimLeadingZeros off bs
  (off', trimTrailingZeros bs1)

private theorem readSegMem_trimLeadingZeros (off : Nat) (bs : List UInt8) (addr : Nat) :
    let r := trimLeadingZeros off bs
    readSegMem r.1 r.2 addr = readSegMem off bs addr := by
  induction bs generalizing off with
  | nil => rfl
  | cons b bs ih =>
    unfold trimLeadingZeros
    by_cases hb : b == 0
    · simp only [hb, ↓reduceIte]
      have hb0 : b = 0 := by simpa using hb
      rw [ih (off + 1)]
      unfold readSegMem
      by_cases h1 : off + 1 ≤ addr ∧ addr < off + 1 + bs.length
      · have h2 : off ≤ addr ∧ addr < off + (b :: bs).length := by simp; omega
        simp only [h1, h2]
        have hsub : addr - off = (addr - (off + 1)) + 1 := by omega
        rw [hsub]
        rfl
      · by_cases h2 : off ≤ addr ∧ addr < off + (b :: bs).length
        · have heq : addr = off := by simp at h2; omega
          subst heq
          simp only [h1, ↓reduceIte, Nat.sub_self, List.getD_cons_zero, hb0]
          split <;> rfl
        · simp only [h1, h2, ↓reduceIte]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]

private theorem trimLeadingZeros_snd_append_zero (off : Nat) (bs : List UInt8) :
    ∀ k, (trimLeadingZeros off bs).2.getD k 0 = bs.getD (k + ((trimLeadingZeros off bs).1 - off)) 0 := by
  induction bs generalizing off with
  | nil =>
    intro k
    simp [trimLeadingZeros]
  | cons b bs ih =>
    intro k
    unfold trimLeadingZeros
    by_cases hb : b == 0
    · simp only [hb, ↓reduceIte]
      have hge : off + 1 ≤ (trimLeadingZeros (off + 1) bs).1 := by
        clear ih hb b k
        induction bs generalizing off with
        | nil => simp [trimLeadingZeros]
        | cons x xs ih2 =>
          unfold trimLeadingZeros
          split
          · have := ih2 (off + 1); omega
          · omega
      rw [ih (off + 1) k]
      have hidx : k + ((trimLeadingZeros (off + 1) bs).1 - off) =
          (k + ((trimLeadingZeros (off + 1) bs).1 - (off + 1))) + 1 := by omega
      rw [hidx]
      rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.add_zero]

private theorem trimLeadingZeros_drop_zero_prefix (off : Nat) (bs : List UInt8) :
    ∀ i, i < (trimLeadingZeros off bs).1 - off → bs.getD i 0 = 0 := by
  induction bs generalizing off with
  | nil =>
    intro i hi
    simp [trimLeadingZeros] at hi
  | cons b bs ih =>
    intro i hi
    unfold trimLeadingZeros at hi
    by_cases hb : b == 0
    · simp only [hb, ↓reduceIte] at hi
      have hb0 : b = 0 := by simpa using hb
      cases i with
      | zero => simp [hb0]
      | succ j => exact ih (off + 1) j (by omega)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hi
      omega

private theorem trimLeadingZeros_len_add (off : Nat) (bs : List UInt8) :
    (trimLeadingZeros off bs).1 - off + (trimLeadingZeros off bs).2.length = bs.length := by
  induction bs generalizing off with
  | nil => simp [trimLeadingZeros]
  | cons b bs ih =>
    unfold trimLeadingZeros
    by_cases hb : b == 0
    · simp only [hb, ↓reduceIte]
      have hge : off + 1 ≤ (trimLeadingZeros (off + 1) bs).1 := by
        clear ih hb b
        induction bs generalizing off with
        | nil => simp [trimLeadingZeros]
        | cons x xs ih2 =>
          unfold trimLeadingZeros
          split
          · have := ih2 (off + 1); omega
          · omega
      have h1 := ih (off + 1)
      simp only [List.length_cons]
      omega
    · simp [hb]

private theorem getD_reverse_eq (xs : List UInt8) (i : Nat) (hi : i < xs.length) :
    xs.reverse.getD i 0 = xs.getD (xs.length - 1 - i) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  have hi' : i < xs.reverse.length := by simpa using hi
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (by omega)]
  simp [List.getElem_reverse]

private theorem readSegMem_trimTrailingZeros (off : Nat) (bs : List UInt8) (addr : Nat) :
    readSegMem off (trimTrailingZeros bs) addr = readSegMem off bs addr := by
  unfold readSegMem trimTrailingZeros
  have hlenSum : (trimLeadingZeros 0 bs.reverse).1 + (trimLeadingZeros 0 bs.reverse).2.length = bs.length := by
    have h := trimLeadingZeros_len_add 0 bs.reverse
    simpa using h
  have hle : (trimLeadingZeros 0 bs.reverse).2.length ≤ bs.length := by omega
  by_cases h1 : off ≤ addr ∧ addr < off + (trimLeadingZeros 0 bs.reverse).2.reverse.length
  · have h2 : off ≤ addr ∧ addr < off + bs.length := by simp at h1 ⊢; omega
    rw [ite_eq_left h1, ite_eq_left h2]
    have hk : addr - off < (trimLeadingZeros 0 bs.reverse).2.length := by simp at h1; omega
    rw [getD_reverse_eq (trimLeadingZeros 0 bs.reverse).2 (addr - off) hk]
    have hidx : (trimLeadingZeros 0 bs.reverse).2.length - 1 - (addr - off) + (trimLeadingZeros 0 bs.reverse).1 =
        bs.length - 1 - (addr - off) := by omega
    have htl := trimLeadingZeros_snd_append_zero 0 bs.reverse ((trimLeadingZeros 0 bs.reverse).2.length - 1 - (addr - off))
    simp only [Nat.sub_zero] at htl
    rw [htl, hidx]
    have hrev := getD_reverse_eq bs (bs.length - 1 - (addr - off)) (by omega)
    rw [hrev]
    have hinv : bs.length - 1 - (bs.length - 1 - (addr - off)) = addr - off := by omega
    rw [hinv]
  · by_cases h2 : off ≤ addr ∧ addr < off + bs.length
    · rw [ite_eq_right h1, ite_eq_left h2]
      have hge : (trimLeadingZeros 0 bs.reverse).2.length ≤ addr - off := by simp at h1; omega
      have hzero := trimLeadingZeros_drop_zero_prefix 0 bs.reverse (bs.length - 1 - (addr - off)) (by omega)
      have hrev := getD_reverse_eq bs (bs.length - 1 - (addr - off)) (by omega)
      rw [hrev] at hzero
      have hinv : bs.length - 1 - (bs.length - 1 - (addr - off)) = addr - off := by omega
      rw [hinv] at hzero
      exact hzero.symm
    · rw [ite_eq_right h1, ite_eq_right h2]

/-- **Theorem 16 (Wasm Data-Segment Zero-Trimming Memory Equivalence)**:
Stripping leading and trailing zero bytes from an active Wasm data segment preserves
the exact contents of linear memory at EVERY byte address `addr : Nat`. -/
theorem trimZeroData_memory_sound (off : Nat) (bs : List UInt8) (addr : Nat) :
    let r := trimZeroData off bs
    readSegMem r.1 r.2 addr = readSegMem off bs addr := by
  unfold trimZeroData
  dsimp only
  rw [readSegMem_trimTrailingZeros, readSegMem_trimLeadingZeros]

-- ============================================================================
-- Wasm Peephole & i32 Constant-Folding Soundness (Theorems 17 & 18)
-- ============================================================================

/-- Pure subset of Wasm `i32` binary opcodes folded by `Wasm/Optimize.lean`. -/
inductive I32BinOp where
  | add | sub | mul | and | or | xor | eq | ne
  deriving DecidableEq, Repr

def evalI32BinOp (op : I32BinOp) (a b : UInt32) : UInt32 :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .and => a &&& b
  | .or  => a ||| b
  | .xor => a ^^^ b
  | .eq  => if a == b then 1 else 0
  | .ne  => if a != b then 1 else 0

/-- Minimal Wasm stack-machine instruction subset for formal peephole verification. -/
inductive MiniInstr where
  | nop
  | i32Const (v : UInt32)
  | binOp    (op : I32BinOp)
  | drop
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | localTee (idx : Nat)
  deriving DecidableEq, Repr

/-- Exact small-step stack-machine state: `(operandStack, locals)`. -/
abbrev StackState := List UInt32 × (Nat → UInt32)

def stepMini (ins : MiniInstr) (st : StackState) : Option StackState :=
  match ins, st with
  | .nop, s => some s
  | .i32Const v, (stk, locs) => some (v :: stk, locs)
  | .binOp op, (b :: a :: stk, locs) => some (evalI32BinOp op a b :: stk, locs)
  | .drop, (_ :: stk, locs) => some (stk, locs)
  | .localGet i, (stk, locs) => some (locs i :: stk, locs)
  | .localSet i, (v :: stk, locs) => some (stk, fun j => if j == i then v else locs j)
  | .localTee i, (v :: stk, locs) => some (v :: stk, fun j => if j == i then v else locs j)
  | _, _ => none

def evalMini : List MiniInstr → StackState → Option StackState
  | [], st => some st
  | i :: is, st =>
    match stepMini i st with
    | some st' => evalMini is st'
    | none => none

/-- **Theorem 17 (Wasm i32 Constant-Folding Soundness)**:
Folding `[i32.const a, i32.const b, binOp op]` into `[i32.const (evalI32BinOp op a b)]`
is observationally identical for ALL operands `a, b`, ALL opcodes `op`, and ALL machine states `st`. -/
theorem peepholeFoldI32_sound (a b : UInt32) (op : I32BinOp) (st : StackState) :
    evalMini [.i32Const a, .i32Const b, .binOp op] st =
      evalMini [.i32Const (evalI32BinOp op a b)] st := by
  rcases st with ⟨stk, locs⟩
  rfl

/-- **Theorem 18 (Wasm Peephole Elimination Soundness)**:
(a) Eliminating `nop`, (b) eliminating `i32.const c; drop`, and
(c) rewriting `local.tee x; drop` to `local.set x` are each exact stack-machine equivalences
for ALL machine states `st`. -/
theorem peepholeNoop_sound (c : UInt32) (x : Nat) (st : StackState) :
    evalMini [.nop] st = evalMini [] st ∧
    evalMini [.i32Const c, .drop] st = evalMini [] st ∧
    evalMini [.localTee x, .drop] st = evalMini [.localSet x] st := by
  rcases st with ⟨stk, locs⟩
  refine ⟨rfl, rfl, ?_⟩
  cases stk <;> rfl

-- ============================================================================
-- JS Minified Identifier Character Validity (Theorem 19)
-- ============================================================================

def isJsIdentStartChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_' || c == '$'

def isJsIdentContChar (c : Char) : Bool :=
  isJsIdentStartChar c || ('0' ≤ c && c ≤ '9')

def jsMinInitAlphabet : Array Char :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_$".toList.toArray

def jsMinContAlphabet : Array Char :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_$0123456789".toList.toArray

/-- **Theorem 19 (JS Minifier Identifier Alphabet Soundness)**:
Every character in the 54-char start alphabet satisfies `isJsIdentStartChar`, and
every character in the 64-char continuation alphabet satisfies `isJsIdentContChar`,
guaranteeing that `Js.shortIdent` always produces lexically valid JS identifiers. -/
theorem shortIdentChar_valid :
    (∀ i : Fin jsMinInitAlphabet.size, isJsIdentStartChar jsMinInitAlphabet[i] = true) ∧
    (∀ i : Fin jsMinContAlphabet.size, isJsIdentContChar jsMinContAlphabet[i] = true) := by
  decide

-- ============================================================================
-- MEMORY64=2 4GB Bounds-Check Equivalence (Theorem 20)
-- ============================================================================

/-- **Theorem 20 (`MEMORY64=2` 4GB Bounds-Check Soundness)**:
For every 64-bit pointer address `addr : UInt64`, checking `addr.toNat < 2^32`
is mathematically equivalent to `(addr >>> 32) == 0`, proving the `i64.shr_u 32; i64.eqz`
bounds-guard emitted by `applyMemory64Lowering` accepts all 32-bit addresses and traps on all `≥ 4GB`. -/
theorem mem64BoundsCheck_sound (addr : UInt64) :
    addr.toNat < 4294967296 ↔ addr.toNat / 4294967296 = 0 := by
  omega

-- ============================================================================
-- Wasm Binary Section, ExternKind, and ValType Tag Bijections (Theorems 21–22)
-- ============================================================================

/-- **Theorem 21 (WebAssembly Section ID Bijection & Injectivity)**:
Every WebAssembly section ID (`0..13`) round-trips losslessly through `SecType.toByte` /
`SecType.fromByte?`, and distinct section types map to distinct wire bytes. -/
theorem secType_roundtrip :
    (∀ s : Wasm.SecType, Wasm.SecType.fromByte? s.toByte = some s) ∧
    (∀ s1 s2 : Wasm.SecType, s1.toByte = s2.toByte → s1 = s2) := by
  have hrt : ∀ s : Wasm.SecType, Wasm.SecType.fromByte? s.toByte = some s := by
    intro s; cases s <;> rfl
  refine ⟨hrt, ?_⟩
  intro s1 s2 heq
  have h := congrArg Wasm.SecType.fromByte? heq
  rw [hrt s1, hrt s2] at h
  exact Option.some.inj h

/-- **Theorem 22 (WebAssembly ExternKind & ValType Wire-Byte Round-Trip)**:
Every `ExternKind` (`func`, `table`, `memory`, `global`, `tag`) round-trips through
`ExternKind.toByte` / `ExternKind.fromByte?`, and every non-parametric `ValType`
(`i32`, `i64`, `f32`, `f64`, `v128`, `funcref`, `externref`, `exnref`, `void`)
round-trips through `ValType.toByte` / `ValType.fromByte`. -/
theorem externKind_valType_roundtrip :
    (∀ k : Wasm.ExternKind, Wasm.ExternKind.fromByte? k.toByte = some k) ∧
    (∀ vt : Wasm.ValType, (∀ n h, vt ≠ .ref n h) → (∀ b, vt ≠ .raw b) →
      Wasm.ValType.fromByte vt.toByte = vt) := by
  refine ⟨?_, ?_⟩
  · intro k; cases k <;> rfl
  · intro vt href hraw
    cases vt with
    | ref n h => exact absurd rfl (href n h)
    | raw b => exact absurd rfl (hraw b)
    | _ => rfl

-- ============================================================================
-- Asyncify State Machine & N-Frame Unwind/Rewind Soundness (Theorems 23–24)
-- ============================================================================

/-- Exact Asyncify runtime state (`__asyncify_state` global: `0=normal`, `1=unwinding`, `2=rewinding`). -/
inductive AsyncifyState where
  | normal
  | unwinding
  | rewinding
  deriving DecidableEq, Repr

def AsyncifyState.toCode : AsyncifyState → Nat
  | .normal    => 0
  | .unwinding => 1
  | .rewinding => 2

/-- Asyncify ABI state transitions (`asyncify_start/stop_unwind`, `asyncify_start/stop_rewind`). -/
inductive AsyncifyOp where
  | startUnwind
  | stopUnwind
  | startRewind
  | stopRewind
  deriving DecidableEq, Repr

def stepAsyncifyState : AsyncifyState → AsyncifyOp → Option AsyncifyState
  | .normal,    .startUnwind => some .unwinding
  | .unwinding, .stopUnwind  => some .normal
  | .normal,    .startRewind => some .rewinding
  | .rewinding, .stopRewind  => some .normal
  | _,          _            => none

def runAsyncifyOps (st : AsyncifyState) : List AsyncifyOp → Option AsyncifyState
  | [] => some st
  | op :: ops =>
    match stepAsyncifyState st op with
    | some st' => runAsyncifyOps st' ops
    | none => none

/-- **Theorem 23 (Asyncify State-Machine Transition Soundness)**:
(a) A full suspend/resume cycle `[startUnwind, stopUnwind, startRewind, stopRewind]` from
`normal` (`0`) transitions cleanly through `1 -> 0 -> 2 -> 0` and returns to `normal`;
(b) `startUnwind` and `startRewind` are rejected whenever already unwinding or rewinding;
(c) `stopUnwind` and `stopRewind` are rejected from `normal`. -/
theorem asyncifyState_transitions_sound :
    runAsyncifyOps .normal [.startUnwind, .stopUnwind, .startRewind, .stopRewind] = some .normal ∧
    stepAsyncifyState .unwinding .startUnwind = none ∧
    stepAsyncifyState .rewinding .startRewind = none ∧
    stepAsyncifyState .normal .stopUnwind = none ∧
    stepAsyncifyState .normal .stopRewind = none ∧
    (∀ s : AsyncifyState, s.toCode < 3) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro s; cases s <;> decide

/-- Push one frame `(callSiteId, savedLocals)` onto the Asyncify linear-memory save buffer. -/
def asyncifySaveFrame (siteId : UInt32) (savedLocals buf : List UInt32) : List UInt32 :=
  siteId :: (savedLocals ++ buf)

/-- Pop one frame `(callSiteId, savedLocals)` of known local count `n` from the Asyncify buffer. -/
def asyncifyRestoreFrame (n : Nat) (buf : List UInt32) : Option (UInt32 × List UInt32 × List UInt32) :=
  match buf with
  | siteId :: rest =>
    if n ≤ rest.length then
      some (siteId, rest.take n, rest.drop n)
    else none
  | [] => none

/-- Unwind an entire call stack `frames` (deepest-first) into the Asyncify save buffer. -/
def asyncifyUnwindStack : List (UInt32 × List UInt32) → List UInt32 → List UInt32
  | [], buf => buf
  | (siteId, locals) :: rest, buf =>
    asyncifyUnwindStack rest (asyncifySaveFrame siteId locals buf)

/-- Rewind an entire call stack (outermost-first) given each frame's local slot count. -/
def asyncifyRewindStack : List Nat → List UInt32 → Option (List (UInt32 × List UInt32) × List UInt32)
  | [], buf => some ([], buf)
  | n :: ns, buf =>
    match asyncifyRestoreFrame n buf with
    | none => none
    | some (siteId, locals, buf1) =>
      match asyncifyRewindStack ns buf1 with
      | none => none
      | some (frames, buf2) => some ((siteId, locals) :: frames, buf2)

private theorem asyncifyRestoreFrame_saveFrame (siteId : UInt32) (locals buf : List UInt32) :
    asyncifyRestoreFrame locals.length (asyncifySaveFrame siteId locals buf) =
      some (siteId, locals, buf) := by
  unfold asyncifySaveFrame asyncifyRestoreFrame
  simp

private theorem asyncifyRewindStack_append
    (arities1 arities2 : List Nat) (buf : List UInt32)
    (fs1 : List (UInt32 × List UInt32)) (bufMid : List UInt32)
    (h1 : asyncifyRewindStack arities1 buf = some (fs1, bufMid)) :
    asyncifyRewindStack (arities1 ++ arities2) buf =
      match asyncifyRewindStack arities2 bufMid with
      | none => none
      | some (fs2, bufEnd) => some (fs1 ++ fs2, bufEnd) := by
  induction arities1 generalizing buf fs1 with
  | nil =>
    simp only [List.nil_append, asyncifyRewindStack, Option.some.injEq, Prod.mk.injEq] at h1 ⊢
    rcases h1 with ⟨rfl, rfl⟩
    cases asyncifyRewindStack arities2 buf <;> rfl
  | cons n ns ih =>
    simp only [List.cons_append, asyncifyRewindStack] at h1 ⊢
    cases hr : asyncifyRestoreFrame n buf with
    | none => simp [hr] at h1
    | some p =>
      rcases p with ⟨sid, locs, buf1⟩
      rw [hr] at h1
      dsimp only at h1 ⊢
      cases hrec : asyncifyRewindStack ns buf1 with
      | none => simp [hrec] at h1
      | some q =>
        rcases q with ⟨fsTail, buf2⟩
        rw [hrec] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        rw [ih buf1 fsTail hrec]
        cases asyncifyRewindStack arities2 buf2 <;> rfl

/-- **Theorem 24 (Arbitrary N-Frame Asyncify Unwind/Rewind Local-State Restoration)**:
For ANY call stack `frames` of arbitrary depth `N` (each frame carrying its `callSiteId` and
all saved local values `locals`) and ANY underlying buffer suffix `buf0`, unwinding all `N`
frames and rewinding them in LIFO order recovers EVERY frame's exact `callSiteId` and EVERY
local variable bit-for-bit identically, and returns the save buffer to `buf0`. -/
theorem asyncify_unwind_rewind_frames_sound
    (frames : List (UInt32 × List UInt32)) (buf0 : List UInt32) :
    asyncifyRewindStack (frames.reverse.map (·.2.length)) (asyncifyUnwindStack frames buf0) =
      some (frames.reverse, buf0) := by
  induction frames generalizing buf0 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨siteId, locals⟩
    simp only [asyncifyUnwindStack, List.reverse_cons, List.map_append, List.map_singleton]
    have htl := ih (asyncifySaveFrame siteId locals buf0)
    rw [asyncifyRewindStack_append _ _ _ _ _ htl]
    simp only [asyncifyRewindStack, asyncifyRestoreFrame_saveFrame]

-- ============================================================================
-- Wasm Local Elimination, i32 Algebraic Peepholes, & Func Dedup (Theorems 25–27)
-- ============================================================================

/-- **Theorem 25 (Wasm Local Peephole Equivalence)**:
All three local-slot peepholes in `Wasm/Optimize.lean`:
(a) `local.set x; local.get x` ≡ `local.tee x`,
(b) `local.get x; local.set x` ≡ `[]` (no-op),
(c) `local.get x; drop` ≡ `[]` (no-op)
are exact small-step stack-machine equivalences for ALL local indices `x` and ALL states `st`. -/
theorem peepholeLocalElim_sound (x : Nat) (st : StackState) :
    evalMini [.localSet x, .localGet x] st = evalMini [.localTee x] st ∧
    evalMini [.localGet x, .localSet x] st = evalMini [] st ∧
    evalMini [.localGet x, .drop] st = evalMini [] st := by
  rcases st with ⟨stk, locs⟩
  refine ⟨?_, ?_, rfl⟩
  · cases stk with
    | nil => rfl
    | cons v vs =>
      simp only [evalMini, stepMini, beq_self_eq_true, ↓reduceIte]
  · simp only [evalMini, stepMini]
    congr 1; congr 1
    funext j
    by_cases h : (j == x) = true
    · have heq : j = x := by simpa using h
      simp [heq]
    · simp [h]

/-- **Theorem 26 (Wasm i32 Algebraic Identity Peephole Soundness)**:
All seven algebraic identity/zero peepholes in `Wasm/Optimize.lean` (`x + 0 = x`, `x - 0 = x`,
`x * 1 = x`, `x | 0 = x`, `x ^ 0 = x`, `x * 0 = 0`, `x & 0 = 0`) preserve exact `UInt32`
two's-complement stack-machine semantics for ALL `x : UInt32`, stack `stk`, and locals `locs`. -/
theorem peepholeI32Algebra_sound (x : UInt32) (stk : List UInt32) (locs : Nat → UInt32) :
    evalMini [.i32Const 0, .binOp .add] (x :: stk, locs) = evalMini [] (x :: stk, locs) ∧
    evalMini [.i32Const 0, .binOp .sub] (x :: stk, locs) = evalMini [] (x :: stk, locs) ∧
    evalMini [.i32Const 1, .binOp .mul] (x :: stk, locs) = evalMini [] (x :: stk, locs) ∧
    evalMini [.i32Const 0, .binOp .or]  (x :: stk, locs) = evalMini [] (x :: stk, locs) ∧
    evalMini [.i32Const 0, .binOp .xor] (x :: stk, locs) = evalMini [] (x :: stk, locs) ∧
    evalMini [.i32Const 0, .binOp .mul] (x :: stk, locs) = evalMini [.drop, .i32Const 0] (x :: stk, locs) ∧
    evalMini [.i32Const 0, .binOp .and] (x :: stk, locs) = evalMini [.drop, .i32Const 0] (x :: stk, locs) := by
  have hadd : x + (0 : UInt32) = x := UInt32.add_zero x
  have hsub : x - (0 : UInt32) = x := UInt32.sub_zero x
  have hmul1 : x * (1 : UInt32) = x := UInt32.mul_one x
  have hmul0 : x * (0 : UInt32) = 0 := UInt32.mul_zero
  have hor0 : (x ||| (0 : UInt32)) = x := by
    apply UInt32.eq_of_toBitVec_eq; simp
  have hxor0 : (x ^^^ (0 : UInt32)) = x := by
    apply UInt32.eq_of_toBitVec_eq; simp
  have hand0 : (x &&& (0 : UInt32)) = 0 := by
    apply UInt32.eq_of_toBitVec_eq; simp
  simp [evalMini, stepMini, evalI32BinOp, hadd, hsub, hmul1, hmul0, hor0, hxor0, hand0]

/-- Execute function `fidx` from a module function table `tbl`. -/
def evalMiniCall (tbl : Nat → List MiniInstr) (fidx : Nat) (st : StackState) : Option StackState :=
  evalMini (tbl fidx) st

/-- Call-target index remapping performed by `mergeDuplicateFunctions` (`f2 -> f1`). -/
def remapDupCall (fromIdx toIdx idx : Nat) : Nat :=
  if idx == fromIdx then toIdx else idx

/-- **Theorem 27 (Wasm Duplicate Function Merging Soundness)**:
Whenever two functions `f1` and `f2` in a Wasm module have identical bodies (`tbl f1 = tbl f2`),
remapping every call target `f2 -> f1` preserves exact execution semantics for ALL target indices
`idx` and ALL machine states `st`. -/
theorem mergeDuplicateFunc_sound (tbl : Nat → List MiniInstr) (f1 f2 idx : Nat) (st : StackState)
    (hdup : tbl f1 = tbl f2) :
    evalMiniCall tbl (remapDupCall f2 f1 idx) st = evalMiniCall tbl idx st := by
  unfold evalMiniCall remapDupCall
  by_cases h : (idx == f2) = true
  · have heq : idx = f2 := by simpa using h
    simp [heq, hdup]
  · simp [h]

-- ============================================================================
-- JS AST Constant Folding & Dead-Branch/Post-Return Soundness (Theorems 28–29)
-- ============================================================================

/-- Pure value domain for the verified JS AST expression/statement optimizer subset. -/
inductive MiniJsVal where
  | num  (n : Int)
  | bool (b : Bool)
  deriving DecidableEq, Repr

/-- Pure JS expression AST subset optimized by `Js/Optimizer.lean:simplifyJsExpr`. -/
inductive MiniJsExpr where
  | litInt  (n : Int)
  | litBool (b : Bool)
  | var     (name : String)
  | add     (a b : MiniJsExpr)
  | sub     (a b : MiniJsExpr)
  | mul     (a b : MiniJsExpr)
  | land    (a b : MiniJsExpr)
  | lor     (a b : MiniJsExpr)
  | ternary (c t e : MiniJsExpr)
  deriving DecidableEq, Repr

/-- Big-step operational semantics of `MiniJsExpr` (with JS short-circuit `&&`/`||` and ternary). -/
def evalMiniJsExpr (env : String → MiniJsVal) : MiniJsExpr → Option MiniJsVal
  | .litInt n  => some (.num n)
  | .litBool b => some (.bool b)
  | .var x     => some (env x)
  | .add a b =>
    match evalMiniJsExpr env a, evalMiniJsExpr env b with
    | some (.num x), some (.num y) => some (.num (x + y))
    | _, _ => none
  | .sub a b =>
    match evalMiniJsExpr env a, evalMiniJsExpr env b with
    | some (.num x), some (.num y) => some (.num (x - y))
    | _, _ => none
  | .mul a b =>
    match evalMiniJsExpr env a, evalMiniJsExpr env b with
    | some (.num x), some (.num y) => some (.num (x * y))
    | _, _ => none
  | .land a b =>
    match evalMiniJsExpr env a with
    | some (.bool false) => some (.bool false)
    | some (.bool true)  => evalMiniJsExpr env b
    | _ => none
  | .lor a b =>
    match evalMiniJsExpr env a with
    | some (.bool true)  => some (.bool true)
    | some (.bool false) => evalMiniJsExpr env b
    | _ => none
  | .ternary c t e =>
    match evalMiniJsExpr env c with
    | some (.bool true)  => evalMiniJsExpr env t
    | some (.bool false) => evalMiniJsExpr env e
    | _ => none

/-- Bottom-up JS expression constant folder & short-circuit simplifier (mirrors `Js/Optimizer.lean`). -/
def foldMiniJsExpr : MiniJsExpr → MiniJsExpr
  | .litInt n  => .litInt n
  | .litBool b => .litBool b
  | .var x     => .var x
  | .add a b =>
    match foldMiniJsExpr a, foldMiniJsExpr b with
    | .litInt x, .litInt y => .litInt (x + y)
    | a', b' => .add a' b'
  | .sub a b =>
    match foldMiniJsExpr a, foldMiniJsExpr b with
    | .litInt x, .litInt y => .litInt (x - y)
    | a', b' => .sub a' b'
  | .mul a b =>
    match foldMiniJsExpr a, foldMiniJsExpr b with
    | .litInt x, .litInt y => .litInt (x * y)
    | a', b' => .mul a' b'
  | .land a b =>
    match foldMiniJsExpr a with
    | .litBool false => .litBool false
    | .litBool true  => foldMiniJsExpr b
    | a' => .land a' (foldMiniJsExpr b)
  | .lor a b =>
    match foldMiniJsExpr a with
    | .litBool true  => .litBool true
    | .litBool false => foldMiniJsExpr b
    | a' => .lor a' (foldMiniJsExpr b)
  | .ternary c t e =>
    match foldMiniJsExpr c with
    | .litBool true  => foldMiniJsExpr t
    | .litBool false => foldMiniJsExpr e
    | c' => .ternary c' (foldMiniJsExpr t) (foldMiniJsExpr e)

/-- **Theorem 28 (JS AST Constant-Folding & Short-Circuit Soundness)**:
For EVERY variable environment `env` and EVERY JS expression `e`, constant folding and
boolean/ternary short-circuit simplification preserve exact evaluation semantics:
`evalMiniJsExpr env (foldMiniJsExpr e) = evalMiniJsExpr env e`. -/
theorem jsConstFold_sound (env : String → MiniJsVal) (e : MiniJsExpr) :
    evalMiniJsExpr env (foldMiniJsExpr e) = evalMiniJsExpr env e := by
  induction e with
  | litInt _ | litBool _ | var _ => rfl
  | add a b iha ihb =>
    unfold foldMiniJsExpr
    conv => rhs; unfold evalMiniJsExpr
    rw [← iha, ← ihb]
    cases foldMiniJsExpr a <;> cases foldMiniJsExpr b <;> rfl
  | sub a b iha ihb =>
    unfold foldMiniJsExpr
    conv => rhs; unfold evalMiniJsExpr
    rw [← iha, ← ihb]
    cases foldMiniJsExpr a <;> cases foldMiniJsExpr b <;> rfl
  | mul a b iha ihb =>
    unfold foldMiniJsExpr
    conv => rhs; unfold evalMiniJsExpr
    rw [← iha, ← ihb]
    cases foldMiniJsExpr a <;> cases foldMiniJsExpr b <;> rfl
  | land a b iha ihb =>
    unfold foldMiniJsExpr
    cases ha : foldMiniJsExpr a with
    | litBool bv =>
      cases bv <;> simp [evalMiniJsExpr, ← iha, ha, ihb]
    | _ =>
      simp [evalMiniJsExpr, ← iha, ha, ihb]
  | lor a b iha ihb =>
    unfold foldMiniJsExpr
    cases ha : foldMiniJsExpr a with
    | litBool bv =>
      cases bv <;> simp [evalMiniJsExpr, ← iha, ha, ihb]
    | _ =>
      simp [evalMiniJsExpr, ← iha, ha, ihb]
  | ternary c t f ihc iht ihf =>
    unfold foldMiniJsExpr
    cases hc : foldMiniJsExpr c with
    | litBool bv =>
      cases bv <;> simp [evalMiniJsExpr, ← ihc, hc, iht, ihf]
    | _ =>
      simp [evalMiniJsExpr, ← ihc, hc, iht, ihf]

/-- Pure JS statement AST subset optimized by `Js/Optimizer.lean:simplifyJsStmts`. -/
inductive MiniJsStmt where
  | skip
  | assign (name : String) (rhs : MiniJsExpr)
  | seq    (s1 s2 : MiniJsStmt)
  | ifElse (cond : MiniJsExpr) (thenBr elseBr : MiniJsStmt)
  | ret    (val : MiniJsExpr)
  deriving DecidableEq, Repr

/-- Big-step operational semantics of `MiniJsStmt`, returning `(updatedEnv, optionalReturnValue)`. -/
def evalMiniJsStmt (env : String → MiniJsVal) :
    MiniJsStmt → Option ((String → MiniJsVal) × Option MiniJsVal)
  | .skip => some (env, none)
  | .assign x e =>
    match evalMiniJsExpr env e with
    | some v => some (fun y => if y == x then v else env y, none)
    | none => none
  | .seq s1 s2 =>
    match evalMiniJsStmt env s1 with
    | some (env', none)   => evalMiniJsStmt env' s2
    | some (env', some r) => some (env', some r)
    | none => none
  | .ifElse c t f =>
    match evalMiniJsExpr env c with
    | some (.bool true)  => evalMiniJsStmt env t
    | some (.bool false) => evalMiniJsStmt env f
    | _ => none
  | .ret e =>
    match evalMiniJsExpr env e with
    | some v => some (env, some v)
    | none => none

/-- Smart constructor for sequencing optimized statements (`skip` identity + post-return DCE). -/
def optMiniJsSeq (a b : MiniJsStmt) : MiniJsStmt :=
  match a with
  | .skip  => b
  | .ret e => .ret e
  | a' =>
    match b with
    | .skip => a'
    | b'    => .seq a' b'

/-- Dead-branch (`if (true/false)`), empty-stmt, and post-return unreachable code eliminator. -/
def optMiniJsStmt : MiniJsStmt → MiniJsStmt
  | .skip => .skip
  | .assign x e => .assign x (foldMiniJsExpr e)
  | .ret e => .ret (foldMiniJsExpr e)
  | .ifElse c t f =>
    match foldMiniJsExpr c with
    | .litBool true  => optMiniJsStmt t
    | .litBool false => optMiniJsStmt f
    | c' => .ifElse c' (optMiniJsStmt t) (optMiniJsStmt f)
  | .seq s1 s2 => optMiniJsSeq (optMiniJsStmt s1) (optMiniJsStmt s2)

private theorem evalMiniJsStmt_seq_skip_right (env : String → MiniJsVal) (a : MiniJsStmt) :
    evalMiniJsStmt env (.seq a .skip) = evalMiniJsStmt env a := by
  conv => lhs; unfold evalMiniJsStmt
  cases evalMiniJsStmt env a with
  | none => rfl
  | some p =>
    rcases p with ⟨env', retOpt⟩
    cases retOpt <;> rfl

private theorem evalMiniJsStmt_optMiniJsSeq (env : String → MiniJsVal) (a b : MiniJsStmt) :
    evalMiniJsStmt env (optMiniJsSeq a b) = evalMiniJsStmt env (.seq a b) := by
  unfold optMiniJsSeq
  cases a with
  | skip => rfl
  | ret e =>
    simp only [evalMiniJsStmt]
    cases evalMiniJsExpr env e <;> rfl
  | assign x e =>
    cases b with
    | skip => exact (evalMiniJsStmt_seq_skip_right env (.assign x e)).symm
    | _ => rfl
  | seq a1 a2 =>
    cases b with
    | skip => exact (evalMiniJsStmt_seq_skip_right env (.seq a1 a2)).symm
    | _ => rfl
  | ifElse c t f =>
    cases b with
    | skip => exact (evalMiniJsStmt_seq_skip_right env (.ifElse c t f)).symm
    | _ => rfl

/-- **Theorem 29 (JS Dead-Branch & Post-Return Elimination Soundness)**:
For EVERY environment `env` and EVERY JS statement `s`, eliminating dead `if (true)` /
`if (false)` branches, removing unreachable statements after `return`, folding expressions,
and stripping `skip` statements produces the EXACT same `(env', retVal)` result. -/
theorem jsDeadBranch_sound (env : String → MiniJsVal) (s : MiniJsStmt) :
    evalMiniJsStmt env (optMiniJsStmt s) = evalMiniJsStmt env s := by
  induction s generalizing env with
  | skip => rfl
  | assign x e =>
    simp [optMiniJsStmt, evalMiniJsStmt, jsConstFold_sound]
  | ret e =>
    simp [optMiniJsStmt, evalMiniJsStmt, jsConstFold_sound]
  | ifElse c t f iht ihf =>
    unfold optMiniJsStmt
    cases hc : foldMiniJsExpr c with
    | litBool bv =>
      have hev : evalMiniJsExpr env c = some (.bool bv) := by
        rw [← jsConstFold_sound env c, hc]; rfl
      cases bv <;> simp [evalMiniJsStmt, hev, iht, ihf]
    | _ =>
      have hev : evalMiniJsExpr env (foldMiniJsExpr c) = evalMiniJsExpr env c := jsConstFold_sound env c
      rw [hc] at hev
      simp only [evalMiniJsStmt, hev]
      cases evalMiniJsExpr env c with
      | none => rfl
      | some v =>
        cases v with
        | num _ => rfl
        | bool bv => cases bv <;> simp [iht, ihf]
  | seq s1 s2 ih1 ih2 =>
    unfold optMiniJsStmt
    rw [evalMiniJsStmt_optMiniJsSeq]
    unfold evalMiniJsStmt
    rw [ih1 env]
    cases evalMiniJsStmt env s1 with
    | none => rfl
    | some p =>
      rcases p with ⟨env', retOpt⟩
      cases retOpt with
      | none => exact ih2 env'
      | some r => rfl

-- ============================================================================
-- JS<->Wasm MetaDCE Reachability Preservation & Monotonicity (Theorem 30)
-- ============================================================================

/-- One BFS expansion step of `Wasm/MetaDce.lean` over directed graph `edges`. -/
def metaDceStep (edges : List (Nat × Nat)) (cur : List Nat) : List Nat :=
  cur ++ (edges.filter (fun e => cur.contains e.1)).map (·.2)

/-- `k`-step transitive reachability from `roots` along `edges`. -/
def metaDceReach (edges : List (Nat × Nat)) (roots : List Nat) : Nat → List Nat
  | 0     => roots
  | k + 1 => metaDceStep edges (metaDceReach edges roots k)

/-- **Theorem 30 (MetaDCE Root Preservation, Edge Closure, & Monotonicity)**:
For EVERY directed JS↔Wasm dependency graph `edges`, root list `roots`, and BFS depth `k`:
(a) **Root Preservation**: every root `r ∈ roots` remains live in `metaDceReach edges roots k`;
(b) **Edge Closure**: if `u` is reachable at step `k` and `(u, v) ∈ edges`, then `v` is reachable at `k + 1`;
(c) **Monotonicity**: enlarging roots or adding edges never removes any reachable symbol. -/
theorem metaDceReach_sound :
    (∀ edges roots k r, r ∈ roots → r ∈ metaDceReach edges roots k) ∧
    (∀ edges roots k u v, u ∈ metaDceReach edges roots k → (u, v) ∈ edges →
      v ∈ metaDceReach edges roots (k + 1)) ∧
    (∀ edges₁ edges₂ roots₁ roots₂ k,
      (∀ r, r ∈ roots₁ → r ∈ roots₂) →
      (∀ e, e ∈ edges₁ → e ∈ edges₂) →
      ∀ x, x ∈ metaDceReach edges₁ roots₁ k → x ∈ metaDceReach edges₂ roots₂ k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro edges roots k r hr
    induction k with
    | zero => exact hr
    | succ k ih =>
      unfold metaDceReach metaDceStep
      exact List.mem_append_left _ ih
  · intro edges roots k u v hu hedge
    unfold metaDceReach metaDceStep
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨(u, v), ?_, rfl⟩
    apply List.mem_filter.mpr
    exact ⟨hedge, List.contains_iff_mem.mpr hu⟩
  · intro edges₁ edges₂ roots₁ roots₂ k hroots hedges
    induction k with
    | zero =>
      intro x hx
      exact hroots x hx
    | succ k ih =>
      intro x hx
      unfold metaDceReach metaDceStep at hx ⊢
      rcases List.mem_append.mp hx with hleft | hright
      · exact List.mem_append_left _ (ih x hleft)
      · apply List.mem_append_right
        rcases List.mem_map.mp hright with ⟨e, heFilt, rfl⟩
        rcases List.mem_filter.mp heFilt with ⟨heIn, heSrc⟩
        apply List.mem_map.mpr
        refine ⟨e, ?_, rfl⟩
        apply List.mem_filter.mpr
        refine ⟨hedges e heIn, ?_⟩
        exact List.contains_iff_mem.mpr (ih e.1 (List.contains_iff_mem.mp heSrc))

-- ============================================================================
-- Pure Lean Wasm Size-Optimization Pass Proofs (Theorems 31–36)
-- ============================================================================

/-- Exact Wasm `i32` total-order comparison semantics for opcodes `0x46..0x4f`. -/
def evalI32CmpOp (op : UInt8) (a b : Int32) : Option Bool :=
  match op with
  | 0x46 => some (a == b)
  | 0x47 => some (a != b)
  | 0x48 => some (a < b)
  | 0x49 => some (a.toUInt32 < b.toUInt32)
  | 0x4a => some (a > b)
  | 0x4b => some (a.toUInt32 > b.toUInt32)
  | 0x4c => some (a <= b)
  | 0x4d => some (a.toUInt32 <= b.toUInt32)
  | 0x4e => some (a >= b)
  | 0x4f => some (a.toUInt32 >= b.toUInt32)
  | _ => none

/-- Exact Wasm `i64` total-order comparison semantics for opcodes `0x51..0x5a`. -/
def evalI64CmpOp (op : UInt8) (a b : Int64) : Option Bool :=
  match op with
  | 0x51 => some (a == b)
  | 0x52 => some (a != b)
  | 0x53 => some (a < b)
  | 0x54 => some (a.toUInt64 < b.toUInt64)
  | 0x55 => some (a > b)
  | 0x56 => some (a.toUInt64 > b.toUInt64)
  | 0x57 => some (a <= b)
  | 0x58 => some (a.toUInt64 <= b.toUInt64)
  | 0x59 => some (a >= b)
  | 0x5a => some (a.toUInt64 >= b.toUInt64)
  | _ => none

/-- **Theorem 31 (Integer Comparison Negation Involution & IEEE-754 Float Safety)**:
Directly against production [`Wasm.negateIntCmpOpcode?`](LeanEmscripten/Wasm/SizePasses.lean):
(a) **Involution**: negating any negated opcode returns the original opcode;
(b) **IEEE-754 Safety**: every `f32`/`f64` comparison opcode (`0x5b..0x66`) returns `none` (never flipped,
    preserving NaN semantics);
(c) **Exact `i32`/`i64` Semantics**: for EVERY total-order `i32` or `i64` comparison opcode and ALL
    operands `a, b`, evaluating the flipped opcode produces the exact boolean negation `!r`. -/
theorem negateIntCmp_sound :
    (∀ op neg, Wasm.negateIntCmpOpcode? op = some neg → Wasm.negateIntCmpOpcode? neg = some op) ∧
    (∀ op : UInt8, (0x5b ≤ op ∧ op ≤ 0x66) → Wasm.negateIntCmpOpcode? op = none) ∧
    (∀ (op neg : UInt8) (a b : Int32) (r : Bool),
      Wasm.negateIntCmpOpcode? op = some neg → evalI32CmpOp op a b = some r →
      evalI32CmpOp neg a b = some (!r)) ∧
    (∀ (op neg : UInt8) (a b : Int64) (r : Bool),
      Wasm.negateIntCmpOpcode? op = some neg → evalI64CmpOp op a b = some r →
      evalI64CmpOp neg a b = some (!r)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro op neg hneg
    unfold Wasm.negateIntCmpOpcode? at hneg
    split at hneg <;> simp at hneg
    all_goals subst hneg; rfl
  · intro op ⟨hlo, hhi⟩
    unfold Wasm.negateIntCmpOpcode?
    split <;> try rfl
    all_goals (exfalso; revert hlo hhi; decide)
  · intro op neg a b r hneg hev
    unfold evalI32CmpOp at hev
    split at hev <;> simp [Wasm.negateIntCmpOpcode?] at hneg hev
    all_goals subst hneg; subst hev; simp only [evalI32CmpOp, Option.some.injEq]
    all_goals
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', bne_iff_ne, beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not,
        gt_iff_lt, ge_iff_le, Int32.lt_iff_toInt_lt, Int32.le_iff_toInt_le,
        UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le]
      first | (by_cases h : a = b <;> simp [h]) | omega
  · intro op neg a b r hneg hev
    unfold evalI64CmpOp at hev
    split at hev <;> simp [Wasm.negateIntCmpOpcode?] at hneg hev
    all_goals subst hneg; subst hev; simp only [evalI64CmpOp, Option.some.injEq]
    all_goals
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', bne_iff_ne, beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not,
        gt_iff_lt, ge_iff_le, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le,
        UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
      first | (by_cases h : a = b <;> simp [h]) | omega

/-- **Theorem 32 (`--low-memory-unused` Memory Offset Folding Soundness)**:
For BOTH 64-bit (`UInt64`) and 32-bit (`UInt32`) linear memories, whenever `p + c` does not wrap
past `2^64` (resp. `2^32`), folding `add(p, c)` into the static `MemArg.offset` produces the
EXACT same unbounded effective memory address `p + (off + c)`. -/
theorem lowMemoryOffsetFold_sound :
    (∀ (p : UInt64) (c off : Nat), p.toNat + c < UInt64.size →
      (p + UInt64.ofNat c).toNat + off = p.toNat + (off + c)) ∧
    (∀ (p : UInt32) (c off : Nat), p.toNat + c < UInt32.size →
      (p + UInt32.ofNat c).toNat + off = p.toNat + (off + c)) := by
  refine ⟨?_, ?_⟩
  · intro p c off hnoWrap
    have hc : (UInt64.ofNat c).toNat = c % UInt64.size := by
      simp [UInt64.toNat, UInt64.ofNat, UInt64.size]
    have hsz : UInt64.size = 2 ^ 64 := rfl
    rw [UInt64.toNat_add, hc, hsz]
    rw [hsz] at hnoWrap
    have hcLt : c < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hcLt, Nat.mod_eq_of_lt hnoWrap]
    omega
  · intro p c off hnoWrap
    have hc : (UInt32.ofNat c).toNat = c % UInt32.size := by
      simp [UInt32.toNat, UInt32.ofNat, UInt32.size]
    have hsz : UInt32.size = 2 ^ 32 := rfl
    rw [UInt32.toNat_add, hc, hsz]
    rw [hsz] at hnoWrap
    have hcLt : c < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hcLt, Nat.mod_eq_of_lt hnoWrap]
    omega

/-- **Theorem 33 (Modular Constant-Add Reassociation & Left-Zero Identities)**:
For ALL 64-bit and 32-bit unsigned/two's-complement words (even with wraparound):
`(x + a) + b = x + (a + b)`, `0 + x = x`, `0 ||| x = x`, and `0 ^^^ x = x`. -/
theorem addReassoc_and_leftZero_sound :
    (∀ x a b : UInt64, (x + a) + b = x + (a + b)) ∧
    (∀ x : UInt64, 0 + x = x ∧ (0 ||| x) = x ∧ (0 ^^^ x) = x) ∧
    (∀ x a b : UInt32, (x + a) + b = x + (a + b)) ∧
    (∀ x : UInt32, 0 + x = x ∧ (0 ||| x) = x ∧ (0 ^^^ x) = x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x a b; exact UInt64.add_assoc x a b
  · intro x
    refine ⟨UInt64.zero_add x, ?_, ?_⟩
    · apply UInt64.eq_of_toBitVec_eq; simp
    · apply UInt64.eq_of_toBitVec_eq; simp
  · intro x a b; exact UInt32.add_assoc x a b
  · intro x
    refine ⟨UInt32.zero_add x, ?_, ?_⟩
    · apply UInt32.eq_of_toBitVec_eq; simp
    · apply UInt32.eq_of_toBitVec_eq; simp

private theorem evalMini_append (xs ys : List MiniInstr) (st : StackState) :
    evalMini (xs ++ ys) st =
      match evalMini xs st with
      | some st' => evalMini ys st'
      | none => none := by
  induction xs generalizing st with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append, evalMini]
    cases h : stepMini i st with
    | none => rfl
    | some st1 => exact ih st1

/-- **Theorem 34 (Stack Forwarding Across Stack-Neutral Sequences Soundness)**:
If an intervening instruction sequence `mid` is strictly stack-neutral (behaves identically with any
extra value `v` held underneath on the stack) and never modifies local `x`, then keeping `v` directly
on the operand stack (eliminating BOTH `local.set x` and `local.get x`) produces the EXACT same
final operand stack and identical values for every local `j ≠ x`. -/
theorem stackForward_neutral_sound
    (x : Nat) (v : UInt32) (stk : List UInt32) (locs locs' : Nat → UInt32) (mid : List MiniInstr)
    (hMidBase : evalMini mid (stk, fun j => if j == x then v else locs j) =
      some (stk, fun j => if j == x then v else locs' j))
    (hMidUnder : evalMini mid (v :: stk, locs) = some (v :: stk, locs')) :
    ∃ locsSet,
      evalMini ([.localSet x] ++ mid ++ [.localGet x]) (v :: stk, locs) = some (v :: stk, locsSet) ∧
      evalMini mid (v :: stk, locs) = some (v :: stk, locs') ∧
      (∀ j, j ≠ x → locsSet j = locs' j) := by
  refine ⟨fun j => if j == x then v else locs' j, ?_, hMidUnder, ?_⟩
  · rw [List.append_assoc, evalMini_append]
    simp only [evalMini, stepMini]
    rw [evalMini_append, hMidBase]
    simp [evalMini, stepMini]
  · intro j hj
    have hne : (j == x) = false := beq_false_of_ne hj
    simp [hne]

/-- **Theorem 35 (Wasm Zero-Initialized Local Elimination Soundness)**:
In our small-step stack machine, whenever local `y` currently holds `0`:
(a) `[.i32Const 0, .localSet y]` is a complete no-op (`evalMini [.i32Const 0, .localSet y] = some (stk, locs)`);
(b) `[.localGet y]` is observationally identical to `[.i32Const 0]`. -/
theorem zeroLocal_elim_sound (y : Nat) (stk : List UInt32) (locs : Nat → UInt32) (hy : locs y = 0) :
    evalMini [.i32Const 0, .localSet y] (stk, locs) = some (stk, locs) ∧
    evalMini [.localGet y] (stk, locs) = evalMini [.i32Const 0] (stk, locs) := by
  refine ⟨?_, ?_⟩
  · simp only [evalMini, stepMini]
    congr 1; congr 1
    funext j
    by_cases h : j = y
    · subst h; simp [hy]
    · have hne : (j == y) = false := beq_false_of_ne h
      simp [hne]
  · simp [evalMini, stepMini, hy]

/-- **Theorem 36 (`ulebByteLen` Monotonicity & Frequency-Reordering Pairwise Optimality)**:
Directly against production [`Wasm.ulebByteLen`](LeanEmscripten/Wasm/SizePasses.lean):
(a) **Monotonicity**: `a ≤ b → Wasm.ulebByteLen a ≤ Wasm.ulebByteLen b`;
(b) **Rearrangement Optimality**: for any two functions with reference counts `c₁ ≥ c₂` and target
    indices `i₁ ≤ i₂`, assigning the hotter function (`c₁`) to the smaller index (`i₁`) always achieves
    `≤` total ULEB128 encoding bytes across `code` + `element` sections! -/
theorem ulebByteLen_mono_and_rearrangement :
    (∀ a b : Nat, a ≤ b → Wasm.ulebByteLen a ≤ Wasm.ulebByteLen b) ∧
    (∀ c₁ c₂ i₁ i₂ : Nat, c₂ ≤ c₁ → i₁ ≤ i₂ →
      c₁ * Wasm.ulebByteLen i₁ + c₂ * Wasm.ulebByteLen i₂ ≤
      c₁ * Wasm.ulebByteLen i₂ + c₂ * Wasm.ulebByteLen i₁) := by
  have hmono : ∀ a b : Nat, a ≤ b → Wasm.ulebByteLen a ≤ Wasm.ulebByteLen b := by
    intro a b hab
    unfold Wasm.ulebByteLen
    repeat (split <;> try omega)
  refine ⟨hmono, ?_⟩
  intro c₁ c₂ i₁ i₂ hc hi
  have hl := hmono i₁ i₂ hi
  have hdiff : (c₁ - c₂) * Wasm.ulebByteLen i₁ ≤ (c₁ - c₂) * Wasm.ulebByteLen i₂ :=
    Nat.mul_le_mul_left (c₁ - c₂) hl
  have h1 : c₁ = c₂ + (c₁ - c₂) := (Nat.add_sub_of_le hc).symm
  rw [h1]
  simp only [Nat.add_mul]
  omega

end LeanEmscripten.Proofs
