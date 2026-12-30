import LeanEmscripten.Encoding.Leb128
import LeanEmscripten.Encoding.Base64
import LeanEmscripten.Encoding.Vlq
import LeanEmscripten.Wasm.SizePasses
import LeanEmscripten.Utils
import LeanEmscripten.ResponseFile
import LeanEmscripten.Proofs

namespace LeanEmscripten.Proofs

open LeanEmscripten.Encoding

/-!
# Direct Production Proofs for Encodings, LEB128 (`ByteArray`), VLQ Segments, Base64 & Utils

Every theorem in this module proves properties **directly over the production functions**
executed by `lean-emscripten` (not shadow models), with zero `sorry` and standard axioms only.
-/

-- ============================================================================
-- ByteArray / Bitwise Bridge Helpers
-- ============================================================================

theorem byteArray_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  simp [ByteArray.size_append]

theorem byteArray_getElem_append_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    (a ++ b)[i]'(by rw [ByteArray.size_append]; omega) = a[i] := by
  simp [ByteArray.getElem_append_left hi]

theorem byteArray_getElem_append_right (a b : ByteArray) (i : Nat) (hi : i < b.size) :
    (a ++ b)[a.size + i]'(by rw [ByteArray.size_append]; omega) = b[i] := by
  have h1 : a.size ≤ a.size + i := Nat.le_add_right _ _
  rw [ByteArray.getElem_append_right h1]
  congr 1; omega

theorem byteArray_getElem_push_lt (a : ByteArray) (x : UInt8) (i : Nat) (hi : i < a.size) :
    (a.push x)[i]'(by rw [ByteArray.size_push]; omega) = a[i] := by
  change (a.data.push x)[i]'(by rw [Array.size_push]; exact Nat.lt_succ_of_lt hi) = a.data[i]
  rw [Array.getElem_push_lt hi]

theorem byteArray_getElem_push_eq (a : ByteArray) (x : UInt8) :
    (a.push x)[a.size]'(by rw [ByteArray.size_push]; omega) = x := by
  change (a.data.push x)[a.data.size]'(by rw [Array.size_push]; omega) = x
  rw [Array.getElem_push_eq]

private theorem byteArray_mk_list_getElem (xs : List UInt8) (k : Nat) (hk : k < xs.length) :
    (ByteArray.mk xs.toArray)[k]'(by simpa [ByteArray.size] using hk) = xs[k] := by
  rfl

private theorem nat_and_0x7f_of_lt128 (b : Nat) (hb : b < 128) : (b &&& 0x7f) = b := by
  have : 0x7f = 2 ^ 7 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]

private theorem nat_and_0x7f_of_ge128 (r : Nat) (hr : r < 128) : ((r + 128) &&& 0x7f) = r := by
  have : 0x7f = 2 ^ 7 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  have hmod : (r + 128) % 2 ^ 7 = r := by omega
  exact hmod

private theorem nat_one_shiftLeft (k : Nat) : (1 <<< k) = 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem nat_and_0x40_eq_zero (r : Nat) (hr : r < 64) : (r &&& 0x40) = 0 := by
  have h1 : 0x40 = 2 ^ 6 := rfl
  rw [h1]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hi : 6 = i
  · subst hi
    have hlt : r < 2 ^ 6 := hr
    rw [Nat.testBit_lt_two_pow hlt]; simp
  · simp [hi]

private theorem nat_and_0x40_ne_zero (r : Nat) (hlo : 64 ≤ r) (hhi : r < 128) : (r &&& 0x40) ≠ 0 := by
  intro hzero
  have hbit := congrArg (fun x => Nat.testBit x 6) hzero
  simp only [Nat.testBit_and, Nat.zero_testBit] at hbit
  have h64 : Nat.testBit 0x40 6 = true := by decide
  have hr6 : Nat.testBit r 6 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have : r / 2 ^ 6 = 1 := by omega
    rw [this]; decide
  rw [h64, hr6] at hbit
  contradiction

-- ============================================================================
-- Theorem 37: Direct Production `ByteArray` `decodeUleb` / `encodeUleb` Round-Trip
-- ============================================================================

private theorem encodeUlebList_length_pos (n : Nat) : 0 < (encodeUlebList n).length := by
  unfold encodeUlebList
  split <;> simp

private theorem decodeUleb_go_spec (n : Nat) :
    ∀ (ba : ByteArray) (pos shift acc fuel : Nat)
      (hsz : pos + (encodeUlebList n).length ≤ ba.size),
      (encodeUlebList n).length ≤ fuel →
      (∀ (k : Nat) (hk : k < (encodeUlebList n).length),
        ba[pos + k]'(by omega) = (encodeUlebList n)[k]) →
      decodeUleb.go ba pos shift acc fuel =
        some (acc + n * 2 ^ shift, pos + (encodeUlebList n).length) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ba pos shift acc fuel hsz hfuel hbytes
    cases fuel with
    | zero =>
      have := encodeUlebList_length_pos n; omega
    | succ fuel' =>
      have hpos : pos < ba.size := by
        have := encodeUlebList_length_pos n; omega
      unfold decodeUleb.go
      simp only [hpos, ↓reduceDIte]
      have hb0 : ba[pos]'hpos = (encodeUlebList n)[0]'(encodeUlebList_length_pos n) := by
        simpa using hbytes 0 (encodeUlebList_length_pos n)
      by_cases hlt : n < 128
      · have henc : encodeUlebList n = [UInt8.ofNat n] := by
          conv => lhs; unfold encodeUlebList
          simp [hlt]
        have hb0' : ba[pos]'hpos = UInt8.ofNat n := by
          rw [hb0]; simp [henc]
        have hnat : (ba[pos]'hpos).toNat = n := by
          rw [hb0']; simp [Nat.mod_eq_of_lt (by omega : n < 256)]
        simp only [hnat, hlt, ↓reduceIte, henc, List.length_singleton,
          nat_and_0x7f_of_lt128 n hlt, nat_one_shiftLeft]
      · have henc : encodeUlebList n = UInt8.ofNat (n % 128 + 128) :: encodeUlebList (n / 128) := by
          conv => lhs; unfold encodeUlebList
          simp [hlt]
        have hb0' : ba[pos]'hpos = UInt8.ofNat (n % 128 + 128) := by
          rw [hb0]; simp [henc]
        have hnat : (ba[pos]'hpos).toNat = n % 128 + 128 := by
          rw [hb0']; simp [Nat.mod_eq_of_lt (by omega : n % 128 + 128 < 256)]
        have hnotlt : ¬ (n % 128 + 128 < 128) := by omega
        simp only [hnat, hnotlt, ↓reduceIte, nat_and_0x7f_of_ge128 (n % 128) (by omega), nat_one_shiftLeft]
        have hlen : (encodeUlebList n).length = 1 + (encodeUlebList (n / 128)).length := by
          rw [henc]; simp; omega
        have hrec := ih (n / 128) (by omega) ba (pos + 1) (shift + 7)
          (acc + n % 128 * 2 ^ shift) fuel' (by omega) (by omega) (by
            intro k hk
            have hk' : k + 1 < (encodeUlebList n).length := by omega
            have h1 := hbytes (k + 1) hk'
            have heqPos : pos + (k + 1) = pos + 1 + k := by omega
            simp only [heqPos] at h1
            rw [h1]
            simp [henc])
        rw [hrec]
        congr 1; congr 1
        · have hpow : 2 ^ (shift + 7) = 128 * 2 ^ shift := by
            rw [Nat.pow_add]; have : 2 ^ 7 = 128 := rfl; rw [this, Nat.mul_comm]
          rw [hpow, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul]
          have hdivmod : n % 128 + n / 128 * 128 = n := by omega
          rw [hdivmod]
        · omega

/-- **Theorem 37 (Production `ByteArray` ULEB128 Round-Trip with Arbitrary Prefix & Suffix)**:
Directly on production `Encoding.decodeUleb` and `Encoding.encodeUleb`: for EVERY natural number `n`
and arbitrary surrounding byte arrays `pre` and `suf`, decoding at `pre.size` recovers `n` exactly
and advances the cursor to `pre.size + (encodeUleb n).size`. -/
theorem decodeUleb_encodeUleb_byteArray (pre suf : ByteArray) (n : Nat) :
    decodeUleb (pre ++ encodeUleb n ++ suf) pre.size =
      some (n, pre.size + (encodeUleb n).size) := by
  unfold decodeUleb
  have hszEnc : (encodeUleb n).size = (encodeUlebList n).length := by
    simp [encodeUleb, ByteArray.size]
  have htot : (pre ++ encodeUleb n ++ suf).size = pre.size + (encodeUlebList n).length + suf.size := by
    rw [ByteArray.size_append, ByteArray.size_append, hszEnc]
  have hspec := decodeUleb_go_spec n (pre ++ encodeUleb n ++ suf) pre.size 0 0
    ((pre ++ encodeUleb n ++ suf).size - pre.size) (by omega) (by omega) (by
      intro k hk
      have hlt1 : pre.size + k < (pre ++ encodeUleb n).size := by
        rw [ByteArray.size_append, hszEnc]; omega
      rw [byteArray_getElem_append_left (pre ++ encodeUleb n) suf (pre.size + k) hlt1]
      rw [byteArray_getElem_append_right pre (encodeUleb n) k (by rw [hszEnc]; exact hk)]
      exact byteArray_mk_list_getElem (encodeUlebList n) k hk)
  rw [hspec, hszEnc]
  simp

-- ============================================================================
-- Theorem 38: Direct Production `ByteArray` `decodeSleb` / `encodeSleb` Round-Trip
-- ============================================================================

private theorem encodeSlebList_length_pos (z : Int) : 0 < (encodeSlebList z).length := by
  unfold encodeSlebList
  dsimp only
  split <;> simp

private theorem decodeSleb_go_spec (z : Int) :
    ∀ (ba : ByteArray) (pos shift : Nat) (acc : Int) (fuel : Nat)
      (hsz : pos + (encodeSlebList z).length ≤ ba.size),
      (encodeSlebList z).length ≤ fuel →
      (∀ (k : Nat) (hk : k < (encodeSlebList z).length),
        ba[pos + k]'(by omega) = (encodeSlebList z)[k]) →
      decodeSleb.go ba pos shift acc fuel =
        some (acc + z * ((2 ^ shift : Nat) : Int), pos + (encodeSlebList z).length) := by
  have hmain : ∀ (m : Nat) (z : Int), z.natAbs = m →
      ∀ (ba : ByteArray) (pos shift : Nat) (acc : Int) (fuel : Nat)
        (hsz : pos + (encodeSlebList z).length ≤ ba.size),
        (encodeSlebList z).length ≤ fuel →
        (∀ (k : Nat) (hk : k < (encodeSlebList z).length),
          ba[pos + k]'(by omega) = (encodeSlebList z)[k]) →
        decodeSleb.go ba pos shift acc fuel =
          some (acc + z * ((2 ^ shift : Nat) : Int), pos + (encodeSlebList z).length) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro z hzm ba pos shift acc fuel hsz hfuel hbytes
      cases fuel with
      | zero =>
        have := encodeSlebList_length_pos z; omega
      | succ fuel' =>
        have hpos : pos < ba.size := by
          have := encodeSlebList_length_pos z; omega
        unfold decodeSleb.go
        simp only [hpos, ↓reduceDIte]
        have hb0 : ba[pos]'hpos = (encodeSlebList z)[0]'(encodeSlebList_length_pos z) := by
          simpa using hbytes 0 (encodeSlebList_length_pos z)
        let q := z / 128
        let r := (z % 128).toNat
        have hr_lt : r < 128 := by omega
        have hdivmod : z = 128 * q + (r : Int) := by omega
        by_cases hbase : (q = 0 ∧ r < 64) ∨ (q = -1 ∧ r ≥ 64)
        · have henc : encodeSlebList z = [UInt8.ofNat r] := by
            conv => lhs; unfold encodeSlebList
            dsimp only
            simp [q, r] at hbase ⊢
            omega
          have hb0' : ba[pos]'hpos = UInt8.ofNat r := by
            rw [hb0]; simp [henc]
          have hnat : (ba[pos]'hpos).toNat = r := by
            rw [hb0']; simp [Nat.mod_eq_of_lt (by omega : r < 256)]
          simp only [hnat, hr_lt, ↓reduceIte, henc, List.length_singleton,
            nat_and_0x7f_of_lt128 r hr_lt, nat_one_shiftLeft]
          rcases hbase with ⟨hq0, hr64⟩ | ⟨hqm1, hr64⟩
          · have hbit0 : (r &&& 0x40) = 0 := nat_and_0x40_eq_zero r hr64
            simp only [hbit0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            congr 1; congr 1
            have hz : z = (r : Int) := by omega
            rw [hz]
          · have hbit1 : ((r &&& 0x40) != 0) = true := bne_iff_ne.mpr (nat_and_0x40_ne_zero r hr64 hr_lt)
            simp only [hbit1, ↓reduceIte]
            congr 1; congr 1
            have hz : z = (r : Int) - 128 := by omega
            have hpow : ((2 ^ (shift + 7) : Nat) : Int) = 128 * ((2 ^ shift : Nat) : Int) := by
              rw [Nat.pow_add]; have : 2 ^ 7 = 128 := rfl; rw [this, Nat.mul_comm]; push_cast; rfl
            rw [hz, hpow, Int.sub_mul, Int.add_sub_assoc]
        · have henc : encodeSlebList z = UInt8.ofNat (r + 128) :: encodeSlebList q := by
            conv => lhs; unfold encodeSlebList
            dsimp only
            split
            · rename_i hpos2; exact absurd hpos2 hbase
            · rfl
          have hb0' : ba[pos]'hpos = UInt8.ofNat (r + 128) := by
            rw [hb0]; simp [henc]
          have hnat : (ba[pos]'hpos).toNat = r + 128 := by
            rw [hb0']; simp [Nat.mod_eq_of_lt (by omega : r + 128 < 256)]
          have hnotlt : ¬ (r + 128 < 128) := by omega
          simp only [hnat, hnotlt, ↓reduceIte, nat_and_0x7f_of_ge128 r hr_lt, nat_one_shiftLeft]
          have hlen : (encodeSlebList z).length = 1 + (encodeSlebList q).length := by
            rw [henc]; simp; omega
          have hqLt : q.natAbs < m := by omega
          have hrec := ih q.natAbs hqLt q rfl ba (pos + 1) (shift + 7)
            (acc + (r : Int) * ((2 ^ shift : Nat) : Int)) fuel' (by omega) (by omega) (by
              intro k hk
              have hk' : k + 1 < (encodeSlebList z).length := by omega
              have h1 := hbytes (k + 1) hk'
              have heqPos : pos + (k + 1) = pos + 1 + k := by omega
              simp only [heqPos] at h1
              rw [h1]
              simp [henc])
          rw [hrec]
          congr 1; congr 1
          · have hpow : ((2 ^ (shift + 7) : Nat) : Int) = 128 * ((2 ^ shift : Nat) : Int) := by
              rw [Nat.pow_add]; have : 2 ^ 7 = 128 := rfl; rw [this, Nat.mul_comm]; push_cast; rfl
            rw [hpow, hdivmod, Int.add_mul, Int.mul_assoc, Int.add_assoc]
            have hcomm : q * (128 * ((2 ^ shift : Nat) : Int)) = 128 * (q * ((2 ^ shift : Nat) : Int)) := by
              rw [← Int.mul_assoc, Int.mul_comm q 128, Int.mul_assoc]
            rw [hcomm, Int.add_comm ((r : Int) * _)]
          · omega
  exact hmain z.natAbs z rfl

/-- **Theorem 38 (Production `ByteArray` SLEB128 Round-Trip with Arbitrary Prefix & Suffix)**:
Directly on production `Encoding.decodeSleb` and `Encoding.encodeSleb`: for EVERY signed integer `z`
and arbitrary surrounding byte arrays `pre` and `suf`, decoding at `pre.size` recovers `z` exactly
and advances the cursor to `pre.size + (encodeSleb z).size`. -/
theorem decodeSleb_encodeSleb_byteArray (pre suf : ByteArray) (z : Int) :
    decodeSleb (pre ++ encodeSleb z ++ suf) pre.size =
      some (z, pre.size + (encodeSleb z).size) := by
  unfold decodeSleb
  have hszEnc : (encodeSleb z).size = (encodeSlebList z).length := by
    simp [encodeSleb, ByteArray.size]
  have htot : (pre ++ encodeSleb z ++ suf).size = pre.size + (encodeSlebList z).length + suf.size := by
    rw [ByteArray.size_append, ByteArray.size_append, hszEnc]
  have hspec := decodeSleb_go_spec z (pre ++ encodeSleb z ++ suf) pre.size 0 0
    ((pre ++ encodeSleb z ++ suf).size - pre.size) (by omega) (by omega) (by
      intro k hk
      have hlt1 : pre.size + k < (pre ++ encodeSleb z).size := by
        rw [ByteArray.size_append, hszEnc]; omega
      rw [byteArray_getElem_append_left (pre ++ encodeSleb z) suf (pre.size + k) hlt1]
      rw [byteArray_getElem_append_right pre (encodeSleb z) k (by rw [hszEnc]; exact hk)]
      exact byteArray_mk_list_getElem (encodeSlebList z) k hk)
  rw [hspec, hszEnc]
  simp

-- ============================================================================
-- Theorem 39: Exact Byte-Length Agreement for `ulebByteLen` & `slebByteLen`
-- ============================================================================

private theorem encodeUlebList_len_eq_1 (n : Nat) (h : n < 128) : (encodeUlebList n).length = 1 := by
  conv => lhs; unfold encodeUlebList
  simp [h]

private theorem encodeUlebList_len_step (n : Nat) (h : 128 ≤ n) :
    (encodeUlebList n).length = 1 + (encodeUlebList (n / 128)).length := by
  conv => lhs; unfold encodeUlebList
  have hnot : ¬ (n < 128) := by omega
  simp [hnot]; omega

/-- **Theorem 39a (Production `Wasm.ulebByteLen` Exact Byte-Length Equivalence)**:
For EVERY 32-bit unsigned integer `n < 2^32`, `Wasm.ulebByteLen n` equals the EXACT byte length
`(Encoding.encodeUleb n).size` emitted on the wire! -/
theorem ulebByteLen_eq_encodeUleb_size (n : Nat) (hn : n < 4294967296) :
    Wasm.ulebByteLen n = (encodeUleb n).size := by
  have hsz : (encodeUleb n).size = (encodeUlebList n).length := by simp [encodeUleb, ByteArray.size]
  rw [hsz]; unfold Wasm.ulebByteLen
  by_cases h1 : n < 128
  · simp [h1, encodeUlebList_len_eq_1 n h1]
  · simp only [h1, ↓reduceIte]
    rw [encodeUlebList_len_step n (by omega)]
    by_cases h2 : n < 16384
    · simp only [h2, ↓reduceIte, encodeUlebList_len_eq_1 (n / 128) (by omega)]
    · simp only [h2, ↓reduceIte]
      rw [encodeUlebList_len_step (n / 128) (by omega)]
      by_cases h3 : n < 2097152
      · simp only [h3, ↓reduceIte, encodeUlebList_len_eq_1 (n / 128 / 128) (by omega)]
      · simp only [h3, ↓reduceIte]
        rw [encodeUlebList_len_step (n / 128 / 128) (by omega)]
        by_cases h4 : n < 268435456
        · simp only [h4, ↓reduceIte, encodeUlebList_len_eq_1 (n / 128 / 128 / 128) (by omega)]
        · simp only [h4, ↓reduceIte]
          rw [encodeUlebList_len_step (n / 128 / 128 / 128) (by omega)]
          rw [encodeUlebList_len_eq_1 (n / 128 / 128 / 128 / 128) (by omega)]

private theorem encodeSlebList_len_eq_1 (z : Int) (hlo : -64 ≤ z) (hhi : z ≤ 63) :
    (encodeSlebList z).length = 1 := by
  conv => lhs; unfold encodeSlebList
  dsimp only
  have hcond : (z / 128 = 0 ∧ (z % 128).toNat < 64) ∨ (z / 128 = -1 ∧ (z % 128).toNat ≥ 64) := by omega
  split
  · rfl
  · rename_i hneg; exact absurd hcond hneg

private theorem encodeSlebList_len_step (z : Int) (h : z < -64 ∨ 63 < z) :
    (encodeSlebList z).length = 1 + (encodeSlebList (z / 128)).length := by
  conv => lhs; unfold encodeSlebList
  dsimp only
  have hcond : ¬ ((z / 128 = 0 ∧ (z % 128).toNat < 64) ∨ (z / 128 = -1 ∧ (z % 128).toNat ≥ 64)) := by omega
  split
  · rename_i hpos; exact absurd hpos hcond
  · simp; omega

private theorem bool_and_false_of_not (p q : Prop) [Decidable p] [Decidable q] (h : ¬(p ∧ q)) :
    (decide p && decide q) = false := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  exact h ⟨hp, hq⟩

/-- **Theorem 39b (Production `Wasm.slebByteLen` Exact Byte-Length Equivalence)**:
For EVERY 64-bit signed integer `-2^63 ≤ z < 2^63`, `Wasm.slebByteLen z` equals the EXACT byte length
`(Encoding.encodeSleb z).size` emitted on the wire! -/
theorem slebByteLen_eq_encodeSleb_size (z : Int)
    (hlo : -9223372036854775808 ≤ z) (hhi : z ≤ 9223372036854775807) :
    Wasm.slebByteLen z = (encodeSleb z).size := by
  have hsz : (encodeSleb z).size = (encodeSlebList z).length := by simp [encodeSleb, ByteArray.size]
  rw [hsz]; unfold Wasm.slebByteLen
  by_cases h1 : -64 ≤ z ∧ z ≤ 63
  · simp [h1.1, h1.2, encodeSlebList_len_eq_1 z h1.1 h1.2]
  · rw [bool_and_false_of_not _ _ h1]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [encodeSlebList_len_step z (by omega)]
    by_cases h2 : -8192 ≤ z ∧ z ≤ 8191
    · simp [h2.1, h2.2, encodeSlebList_len_eq_1 (z / 128) (by omega) (by omega)]
    · rw [bool_and_false_of_not _ _ h2]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [encodeSlebList_len_step (z / 128) (by omega)]
      by_cases h3 : -1048576 ≤ z ∧ z ≤ 1048575
      · simp [h3.1, h3.2, encodeSlebList_len_eq_1 (z / 128 / 128) (by omega) (by omega)]
      · rw [bool_and_false_of_not _ _ h3]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [encodeSlebList_len_step (z / 128 / 128) (by omega)]
        by_cases h4 : -134217728 ≤ z ∧ z ≤ 134217727
        · simp [h4.1, h4.2, encodeSlebList_len_eq_1 (z / 128 / 128 / 128) (by omega) (by omega)]
        · rw [bool_and_false_of_not _ _ h4]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [encodeSlebList_len_step (z / 128 / 128 / 128) (by omega)]
          by_cases h5 : -17179869184 ≤ z ∧ z ≤ 17179869183
          · simp [h5.1, h5.2, encodeSlebList_len_eq_1 (z / 128 / 128 / 128 / 128) (by omega) (by omega)]
          · rw [bool_and_false_of_not _ _ h5]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [encodeSlebList_len_step (z / 128 / 128 / 128 / 128) (by omega)]
            by_cases h6 : -2199023255552 ≤ z ∧ z ≤ 2199023255551
            · simp [h6.1, h6.2, encodeSlebList_len_eq_1 (z / 128 / 128 / 128 / 128 / 128) (by omega) (by omega)]
            · rw [bool_and_false_of_not _ _ h6]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [encodeSlebList_len_step (z / 128 / 128 / 128 / 128 / 128) (by omega)]
              by_cases h7 : -281474976710656 ≤ z ∧ z ≤ 281474976710655
              · simp [h7.1, h7.2, encodeSlebList_len_eq_1 (z / 128 / 128 / 128 / 128 / 128 / 128) (by omega) (by omega)]
              · rw [bool_and_false_of_not _ _ h7]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [encodeSlebList_len_step (z / 128 / 128 / 128 / 128 / 128 / 128) (by omega)]
                by_cases h8 : -36028797018963968 ≤ z ∧ z ≤ 36028797018963967
                · simp [h8.1, h8.2, encodeSlebList_len_eq_1 (z / 128 / 128 / 128 / 128 / 128 / 128 / 128) (by omega) (by omega)]
                · rw [bool_and_false_of_not _ _ h8]; simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [encodeSlebList_len_step (z / 128 / 128 / 128 / 128 / 128 / 128 / 128) (by omega)]
                  by_cases h9 : -4611686018427387904 ≤ z ∧ z ≤ 4611686018427387903
                  · simp [h9.1, h9.2, encodeSlebList_len_eq_1 (z / 128 / 128 / 128 / 128 / 128 / 128 / 128 / 128) (by omega) (by omega)]
                  · rw [bool_and_false_of_not _ _ h9]; simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [encodeSlebList_len_step (z / 128 / 128 / 128 / 128 / 128 / 128 / 128 / 128) (by omega)]
                    rw [encodeSlebList_len_eq_1 (z / 128 / 128 / 128 / 128 / 128 / 128 / 128 / 128 / 128) (by omega) (by omega)]

/-- **Theorem 40 (Wasm `BlockType` SLEB128 First-Byte Disjointness)**:
For EVERY non-negative type index `idx : Nat`, the first byte of `encodeSleb (idx : Int)` is
strictly outside `[0x40, 0x7f]` (`< 0x40` for `idx < 64`, `≥ 0x80` for `idx ≥ 64`), formally
proving that Wasm `BlockType.typeIdx` wire encodings can NEVER collide with `0x40` (`.empty`)
or any `ValType` tag (`0x63..0x7f`)! -/
theorem encodeSleb_nonneg_firstByte_disjoint (idx : Nat) :
    let b := (encodeSleb (idx : Int))[0]'(by simp [encodeSleb, ByteArray.size]; exact encodeSlebList_length_pos _)
    b.toNat < 0x40 ∨ 0x80 ≤ b.toNat := by
  dsimp only
  simp only [encodeSleb]
  change ((encodeSlebList (idx : Int))[0]'(encodeSlebList_length_pos _)).toNat < 0x40 ∨
         0x80 ≤ ((encodeSlebList (idx : Int))[0]'(encodeSlebList_length_pos _)).toNat
  by_cases h : idx < 64
  · left
    have hcond : ((idx : Int) / 128 = 0 ∧ ((idx : Int) % 128).toNat < 64) ∨
                 ((idx : Int) / 128 = -1 ∧ ((idx : Int) % 128).toNat ≥ 64) := by omega
    have henc : encodeSlebList (idx : Int) = [UInt8.ofNat idx] := by
      conv => lhs; unfold encodeSlebList
      dsimp only
      split
      · have hmod : ((idx : Int) % 128).toNat = idx := by omega
        rw [hmod]
      · rename_i hneg; exact absurd hcond hneg
    simp [henc, Nat.mod_eq_of_lt (by omega : idx < 256)]
    omega
  · right
    have hcond : ¬ (((idx : Int) / 128 = 0 ∧ ((idx : Int) % 128).toNat < 64) ∨
                    ((idx : Int) / 128 = -1 ∧ ((idx : Int) % 128).toNat ≥ 64)) := by omega
    have henc : encodeSlebList (idx : Int) =
        UInt8.ofNat (((idx : Int) % 128).toNat + 128) :: encodeSlebList ((idx : Int) / 128) := by
      conv => lhs; unfold encodeSlebList
      dsimp only
      split
      · rename_i hpos; exact absurd hpos hcond
      · rfl
    simp [henc, Nat.mod_eq_of_lt (by omega : ((idx : Int) % 128).toNat + 128 < 256)]

-- ============================================================================
-- Theorem 41: Production Source Map v3 VLQ Multi-Integer Segment Round-Trip
-- ============================================================================

private theorem encodeVlqNatList_length_pos (n : Nat) : 0 < (encodeVlqNatList n).length := by
  unfold encodeVlqNatList
  split <;> simp

private theorem encodeVlqIntList_length_pos (z : Int) : 0 < (encodeVlqIntList z).length :=
  encodeVlqNatList_length_pos (toVlqSign z)

private theorem decodeVlqSegment_go_spec (vals : List Int) :
    ∀ (acc : List Int) (fuel : Nat),
      vals.length < fuel →
      decodeVlqSegment.go (vals.flatMap encodeVlqIntList) acc fuel =
        some (acc.reverse ++ vals) := by
  induction vals with
  | nil =>
    intro acc fuel _
    unfold decodeVlqSegment.go
    simp
  | cons z zs ih =>
    intro acc fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hne : encodeVlqIntList z ++ zs.flatMap encodeVlqIntList ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        have hpos := encodeVlqIntList_length_pos z
        simp only [List.length_append, List.length_nil] at hlen
        omega
      cases hcs : encodeVlqIntList z ++ zs.flatMap encodeVlqIntList with
      | nil => exact absurd hcs hne
      | cons c cs' =>
        simp only [List.flatMap_cons]
        rw [hcs]
        unfold decodeVlqSegment.go
        rw [← hcs, decodeVlqIntList_encodeVlqIntList z (zs.flatMap encodeVlqIntList)]
        dsimp only
        rw [ih (z :: acc) fuel' (by simp at hfuel; omega)]
        simp

/-- **Theorem 41 (Production Source Map v3 Multi-Value VLQ Segment & Single-Value Round-Trip)**:
Directly on production `Encoding.encodeVlqInt`/`decodeVlqInt` and `Encoding.encodeVlqSegment`/`decodeVlqSegment`:
for EVERY signed integer `z` and EVERY arbitrary-length Source Map segment `vals : List Int`,
decoding after encoding recovers the exact list verbatim! -/
theorem decodeVlq_prod_roundtrip :
    (∀ z : Int, decodeVlqInt (encodeVlqInt z) = some z) ∧
    (∀ vals : List Int, decodeVlqSegment (encodeVlqSegment vals) = some vals) := by
  refine ⟨?_, ?_⟩
  · intro z
    unfold decodeVlqInt encodeVlqInt
    have h := decodeVlqIntList_encodeVlqIntList z []
    simp at h
    simp [h]
  · intro vals
    unfold decodeVlqSegment encodeVlqSegment
    have hlen : vals.length ≤ (vals.flatMap encodeVlqIntList).length := by
      induction vals with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := encodeVlqIntList_length_pos x
        omega
    have hstrLen : (String.ofList (vals.flatMap encodeVlqIntList)).length =
        (vals.flatMap encodeVlqIntList).length := by simp
    have hstrToList : (String.ofList (vals.flatMap encodeVlqIntList)).toList =
        vals.flatMap encodeVlqIntList := by simp
    rw [hstrToList, hstrLen]
    simpa using decodeVlqSegment_go_spec vals [] ((vals.flatMap encodeVlqIntList).length + 1) (by omega)

-- ============================================================================
-- Theorem 42: Production Base64 Lookup Table & Alphabet Agreement
-- ============================================================================

/-- **Theorem 42 (Production Base64 Lookup Table Agreement & Invertibility)**:
Every entry `0..63` of production `Encoding.base64Chars` agrees verbatim with `Encoding.base64CharOfVal`,
and round-trips through production `Encoding.base64Val`. -/
theorem base64_prod_alphabet_sound :
    (∀ i : Fin base64Chars.size, base64Chars[i] = base64CharOfVal i.val) ∧
    (∀ i : Fin base64Chars.size, base64Val base64Chars[i] = some i.val) := by
  decide

-- ============================================================================
-- Theorem 43: Production `Utils.alignMemory` & `asmjsMangle`
-- ============================================================================

/-- **Theorem 43 (Production `Utils.alignMemory` & C Symbol Mangling Soundness)**:
Directly on production `LeanEmscripten.alignMemory` and `asmjsMangle`:
(a) `alignMemory n 0 = n`;
(b) For `a > 0`: `n ≤ alignMemory n a`, `a ∣ alignMemory n a`, `alignMemory n a < n + a`,
    and idempotence `alignMemory (alignMemory n a) a = alignMemory n a`;
(c) `asmjsMangle "__main_argc_argv" = "_main"`. -/
theorem utils_prod_sound :
    (∀ n : Nat, alignMemory n 0 = n) ∧
    (∀ n a : Nat, a > 0 →
      n ≤ alignMemory n a ∧ a ∣ alignMemory n a ∧ alignMemory n a < n + a ∧
      alignMemory (alignMemory n a) a = alignMemory n a) ∧
    (asmjsMangle "__main_argc_argv" = "_main") := by
  refine ⟨?_, ?_, rfl⟩
  · intro n; simp [alignMemory]
  · intro n a ha
    have hne : (a == 0) = false := beq_false_of_ne (Nat.ne_of_gt ha)
    have h1 := alignMemory_sound n a ha
    refine ⟨h1.1, h1.2.1, h1.2.2, ?_⟩
    rcases h1.2.1 with ⟨k, hk⟩
    rw [hk]
    unfold alignMemory
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hdiv : (a * k + a - 1) / a = k := by
      have : a * k + a - 1 = (a - 1) + k * a := by
        rw [Nat.mul_comm a k]; omega
      rw [this, Nat.add_mul_div_right _ _ ha, Nat.div_eq_of_lt (by omega : a - 1 < a), Nat.zero_add]
    rw [hdiv, Nat.mul_comm]

-- ============================================================================
-- Theorem 44 & 45: Production `parseRadixDigit?`, `parseRadixNat?`, `parseIntAuto`
-- ============================================================================

/-- **Theorem 44 (Production `parseRadixDigit?` Strict Radix Bound)**:
Every digit decoded by production `LeanEmscripten.parseRadixDigit? radix c` is strictly less
than `radix`. -/
theorem parseRadixDigit_lt (radix : Nat) (c : Char) (d : Nat)
    (h : parseRadixDigit? radix c = some d) : d < radix := by
  unfold parseRadixDigit? at h
  dsimp only at h
  cases hd :
    (if '0'.toNat <= c.toNat && c.toNat <= '9'.toNat then some (c.toNat - '0'.toNat)
     else if 'a'.toNat <= c.toNat && c.toNat <= 'f'.toNat then some (c.toNat - 'a'.toNat + 10)
     else if 'A'.toNat <= c.toNat && c.toNat <= 'F'.toNat then some (c.toNat - 'A'.toNat + 10)
     else none) with
  | none => rw [hd] at h; cases h
  | some d' =>
    rw [hd] at h
    dsimp only at h
    split at h
    · cases h; assumption
    · cases h

private theorem parseRadixFold_none (radix : Nat) (cs : List Char) :
    cs.foldl (init := (none : Option Nat)) (fun acc c =>
      acc.bind fun v => (parseRadixDigit? radix c).map fun d => v * radix + d) = none := by
  induction cs with
  | nil => rfl
  | cons _ rest ih => exact ih

/-- **Theorem 45 (Production `parseRadixNat?` Positional-Value & Fail-Closed Soundness)**:
Directly on production `LeanEmscripten.parseRadixNat?`:
(a) Empty digit lists fail closed (`none`);
(b) Single digits decode via `parseRadixDigit?`;
(c) Positional step law: appending a digit `c` to any non-empty digit list `cs` shifts the
    decoded value by `* radix + d` (or propagates `none` if either `cs` or `c` is invalid);
(d) Exact kernel evaluation of ES6 octal (`022` base 8 = `18`, `755` base 8 = `493`),
    binary (`101010` base 2 = `42`), hex (`ff` base 16 = `255`), and rejection of out-of-radix
    digits (`89` base 8 = `none`, `12` base 2 = `none`). -/
theorem parseRadixNat_prod_sound :
    (∀ radix : Nat, parseRadixNat? radix [] = none) ∧
    (∀ (radix : Nat) (c : Char), parseRadixNat? radix [c] = parseRadixDigit? radix c) ∧
    (∀ (radix : Nat) (cs : List Char) (c : Char), cs ≠ [] →
      parseRadixNat? radix (cs ++ [c]) =
        (parseRadixNat? radix cs).bind fun v =>
          (parseRadixDigit? radix c).map fun d => v * radix + d) ∧
    (parseRadixNat? 8 ['0', '2', '2'] = some 18) ∧
    (parseRadixNat? 8 ['7', '5', '5'] = some 493) ∧
    (parseRadixNat? 2 ['1', '0', '1', '0', '1', '0'] = some 42) ∧
    (parseRadixNat? 16 ['f', 'f'] = some 255) ∧
    (parseRadixNat? 8 ['8', '9'] = none) ∧
    (parseRadixNat? 2 ['1', '2'] = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro radix; rfl
  · intro radix c
    simp only [parseRadixNat?, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.foldl_cons, List.foldl_nil, Option.bind_some]
    cases h : parseRadixDigit? radix c with
    | none => rfl
    | some d => simp
  · intro radix cs c hne
    have hcsEmpty : cs.isEmpty = false := by
      cases cs with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    have happEmpty : (cs ++ [c]).isEmpty = false := by
      cases cs with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    simp only [parseRadixNat?, hcsEmpty, happEmpty, Bool.false_eq_true, ↓reduceIte,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
  all_goals decide

-- ============================================================================
-- Theorem 46: VLQ Malformed Padding & Truncated Continuation Rejection (#28656)
-- ============================================================================

/-- **Theorem 46 (`decodeVlqNatList` & `decodeVlqSegment` Fail-Closed on Invalid/Truncated VLQ, upstream `#28656`, `#28643`)**:
Directly over production `Encoding.decodeVlqNatList` and `Encoding.decodeVlqSegment`:
1. Any non-Base64 leading character `c` (`charToVlqDigit c = none`, e.g. `'='` padding) makes
   `decodeVlqNatList (c :: rest) = none` and `decodeVlqSegment (String.ofList (c :: rest)) = none`
   for EVERY tail `rest : List Char`.
2. Any lone continuation character `c` (`charToVlqDigit c = some d` with `d ≥ 32`, e.g. `'g'` = 32)
   with no trailing digit makes `decodeVlqNatList [c] = none` and `decodeVlqSegment (String.singleton c) = none`! -/
theorem decodeVlq_rejects_invalid_and_truncated :
    (∀ (c : Char) (rest : List Char), charToVlqDigit c = none →
      decodeVlqNatList (c :: rest) = none ∧
      decodeVlqSegment (String.ofList (c :: rest)) = none) ∧
    (∀ (c : Char) (d : Nat), charToVlqDigit c = some d → d ≥ 32 →
      decodeVlqNatList [c] = none ∧
      decodeVlqSegment (String.singleton c) = none) ∧
    (charToVlqDigit '=' = none ∧ decodeVlqSegment "====" = none ∧ decodeVlqSegment "g" = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c rest hNone
    have hNat : decodeVlqNatList (c :: rest) = none := by
      simp [decodeVlqNatList, hNone]
    refine ⟨hNat, ?_⟩
    unfold decodeVlqSegment
    rw [String.toList_ofList]
    simp [decodeVlqSegment.go, decodeVlqIntList, hNat]
  · intro c d hSome hGe
    have hNotLt : ¬ (d < 32) := by omega
    have hNat : decodeVlqNatList [c] = none := by
      simp [decodeVlqNatList, hSome, hNotLt]
    refine ⟨hNat, ?_⟩
    unfold decodeVlqSegment
    rw [String.toList_singleton]
    simp [decodeVlqSegment.go, decodeVlqIntList, hNat]
  · refine ⟨by decide, by decide, by decide⟩

end LeanEmscripten.Proofs
