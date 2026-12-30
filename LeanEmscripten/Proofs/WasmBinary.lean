import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Encoder
import LeanEmscripten.Wasm.Parser
import LeanEmscripten.Wasm.Metadata
import LeanEmscripten.Proofs.Encodings

namespace LeanEmscripten.Proofs

open LeanEmscripten.Encoding
open LeanEmscripten.Wasm

/-!
# Direct Production Wasm Binary Encoder ↔ Parser Round-Trip Proofs

Every theorem in this module operates **directly on production `Wasm/Encoder.lean` and
`Wasm/Parser.lean`**, proving that `read*` recovers the exact value emitted by `push*` /
`encodeInstr` regardless of arbitrary prefix and suffix bytes in the binary stream.
Zero `sorry`, zero `Lean.ofReduceBool`, standard axioms only.
-/

/-- Helper reader positioned at `pos` over `ba` with full `ba.size` limit. -/
private abbrev mkReader (ba : ByteArray) (pos : Nat) : BinReader :=
  { bytes := ba, pos := pos, limit := ba.size }

private theorem byteArray_push_eq_append (a : ByteArray) (b : UInt8) :
    a.push b = a ++ ByteArray.mk #[b] := by
  apply ByteArray.ext
  simp [ByteArray.push]

private theorem byteArray_extract_append_mid (pre mid suf : ByteArray) :
    (pre ++ mid ++ suf).extract pre.size (pre.size + mid.size) = mid := by
  apply ByteArray.ext
  apply Array.ext
  · change ((pre ++ mid ++ suf).extract pre.size (pre.size + mid.size)).size = mid.size
    rw [ByteArray.size_extract, ByteArray.size_append, ByteArray.size_append]; omega
  · intro i hi1 hi2
    have him : i < mid.size := hi2
    have hi1' : i < ((pre ++ mid ++ suf).extract pre.size (pre.size + mid.size)).size := hi1
    change ((pre ++ mid ++ suf).extract pre.size (pre.size + mid.size))[i]'hi1' = mid[i]'him
    rw [ByteArray.getElem_extract]
    have hlt1 : pre.size + i < (pre ++ mid).size := by rw [ByteArray.size_append]; omega
    rw [byteArray_getElem_append_left (pre ++ mid) suf (pre.size + i) hlt1]
    rw [byteArray_getElem_append_right pre mid i him]

/-- Monadic helpers for chaining `DecodeM` round-trip theorems cleanly. -/
private theorem bind_ok {α β : Type} {ma : DecodeM α} {f : α → DecodeM β}
    {r r1 : BinReader} {a : α}
    (h1 : ma.run r = .ok (a, r1)) :
    (ma >>= f).run r = (f a).run r1 := by
  unfold StateT.run at h1 ⊢
  simp only [bind, Bind.bind, StateT.bind, h1, Except.bind]

private theorem get_ok (r : BinReader) :
    (get : DecodeM BinReader).run r = .ok (r, r) := rfl

private theorem set_ok (r r' : BinReader) :
    (set r' : DecodeM Unit).run r = .ok ((), r') := rfl

private theorem pure_ok {α : Type} (a : α) (r : BinReader) :
    (pure a : DecodeM α).run r = .ok (a, r) := rfl

private theorem map_ok {α β : Type} {f : α → β} {ma : DecodeM α} {r r1 : BinReader} {a : α}
    (h : ma.run r = .ok (a, r1)) :
    (f <$> ma).run r = .ok (f a, r1) := by
  change (Functor.map f ma).run r = _
  unfold StateT.run at h ⊢
  simp [Functor.map, StateT.map, h]
  rfl

-- ============================================================================
-- Theorem 44: Production `readByte`, `readBytes`, `readUleb`, `readSleb`
-- ============================================================================

theorem readByte_push (pre suf : ByteArray) (b : UInt8) :
    readByte.run (mkReader (pre.push b ++ suf) pre.size) =
      .ok (b, mkReader (pre.push b ++ suf) (pre.size + 1)) := by
  unfold readByte
  rw [bind_ok (get_ok _)]
  have hlt : pre.size < (pre.push b ++ suf).size := by
    rw [ByteArray.size_append, ByteArray.size_push]; omega
  simp only [mkReader, hlt, and_self, ↓reduceDIte]
  rw [bind_ok (set_ok _ _), pure_ok]
  have hlt1 : pre.size < (pre.push b).size := by rw [ByteArray.size_push]; omega
  rw [byteArray_getElem_append_left (pre.push b) suf pre.size hlt1, byteArray_getElem_push_eq]

theorem readBytes_append (pre mid suf : ByteArray) :
    (readBytes mid.size).run (mkReader (pre ++ mid ++ suf) pre.size) =
      .ok (mid, mkReader (pre ++ mid ++ suf) (pre.size + mid.size)) := by
  unfold readBytes
  rw [bind_ok (get_ok _)]
  have hle : pre.size + mid.size ≤ (pre ++ mid ++ suf).size := by
    rw [ByteArray.size_append, ByteArray.size_append]; omega
  simp only [mkReader, hle, decide_true, Bool.and_self, ↓reduceIte, byteArray_extract_append_mid]
  rw [bind_ok (set_ok _ _), pure_ok]

theorem readUleb_pushUleb (pre suf : ByteArray) (n : Nat) :
    readUleb.run (mkReader (pushUleb pre n ++ suf) pre.size) =
      .ok (n, mkReader (pushUleb pre n ++ suf) (pushUleb pre n).size) := by
  unfold readUleb
  rw [bind_ok (get_ok _)]
  simp only [mkReader, pushUleb, decodeUleb_encodeUleb_byteArray pre suf n]
  have hle : pre.size + (encodeUleb n).size ≤ (pre ++ encodeUleb n ++ suf).size := by
    rw [ByteArray.size_append, ByteArray.size_append]; omega
  simp only [hle, ↓reduceIte]
  rw [bind_ok (set_ok _ _), pure_ok]
  simp [ByteArray.size_append]

theorem readSleb_pushSleb (pre suf : ByteArray) (z : Int) :
    readSleb.run (mkReader (pushSleb pre z ++ suf) pre.size) =
      .ok (z, mkReader (pushSleb pre z ++ suf) (pushSleb pre z).size) := by
  unfold readSleb
  rw [bind_ok (get_ok _)]
  simp only [mkReader, pushSleb, decodeSleb_encodeSleb_byteArray pre suf z]
  have hle : pre.size + (encodeSleb z).size ≤ (pre ++ encodeSleb z ++ suf).size := by
    rw [ByteArray.size_append, ByteArray.size_append]; omega
  simp only [hle, ↓reduceIte]
  rw [bind_ok (set_ok _ _), pure_ok]
  simp [ByteArray.size_append]


-- ============================================================================
-- Theorem 45: Production `readLE32`/`pushLE32` & `readLE64`/`pushLE64`
-- ============================================================================

private theorem pushLE32_eq_append (ba : ByteArray) (v : UInt32) :
    pushLE32 ba v = ba ++ ByteArray.mk #[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8] := by
  unfold pushLE32
  rw [byteArray_push_eq_append, byteArray_push_eq_append, byteArray_push_eq_append, byteArray_push_eq_append,
      ByteArray.append_assoc, ByteArray.append_assoc, ByteArray.append_assoc]
  rfl

private theorem u32_reconstruct_le (v : UInt32) :
    v.toUInt8.toUInt32 ||| ((v >>> 8).toUInt8.toUInt32 <<< 8) |||
    ((v >>> 16).toUInt8.toUInt32 <<< 16) ||| ((v >>> 24).toUInt8.toUInt32 <<< 24) = v := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · have hlt : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight,
      UInt32.toNat_toUInt8, UInt8.toNat_toUInt32,
      Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    rcases hlt with h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
    · have ha : ¬ (8 ≤ i) := by omega
      have hb : ¬ (16 ≤ i) := by omega
      have hc : ¬ (24 ≤ i) := by omega
      simp [hi, h0, ha, hb, hc]
    · have ha : ¬ (i < 8) := by omega
      have hb : i - 8 < 8 := by omega
      have hc : ¬ (16 ≤ i) := by omega
      have hd : ¬ (24 ≤ i) := by omega
      have he : 8 + (i - 8) = i := by omega
      simp [hi, ha, h1a, hb, hc, hd, he]
    · have ha : ¬ (i < 8) := by omega
      have hb : ¬ (i - 8 < 8) := by omega
      have hc : i - 16 < 8 := by omega
      have hd : ¬ (24 ≤ i) := by omega
      have he : 16 + (i - 16) = i := by omega
      simp [hi, ha, h2a, hb, hc, hd, he]
    · have ha : ¬ (i < 8) := by omega
      have hb : ¬ (i - 8 < 8) := by omega
      have hc : ¬ (i - 16 < 8) := by omega
      have hd : i - 24 < 8 := by omega
      have he : 24 + (i - 24) = i := by omega
      simp [hi, ha, h3a, hb, hc, hd, he]
  · have h1 : v.toNat < 2 ^ i := Nat.lt_of_lt_of_le v.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : (v.toUInt8.toUInt32 ||| ((v >>> 8).toUInt8.toUInt32 <<< 8) |||
        ((v >>> 16).toUInt8.toUInt32 <<< 16) ||| ((v >>> 24).toUInt8.toUInt32 <<< 24)).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (UInt32.toBitVec _).isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private theorem u64_reconstruct_le (v : UInt64) :
    v.toUInt32.toUInt64 ||| ((v >>> 32).toUInt32.toUInt64 <<< 32) = v := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
      UInt64.toNat_toUInt32, UInt32.toNat_toUInt64,
      Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases h32 : i < 32
    · have ha : ¬ (32 ≤ i) := by omega
      simp [hi, h32, ha]
    · have hb : 32 ≤ i := by omega
      have hc : i - 32 < 32 := by omega
      have hd : 32 + (i - 32) = i := by omega
      simp [hi, h32, hb, hc, hd]
  · have h1 : v.toNat < 2 ^ i := Nat.lt_of_lt_of_le v.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : (v.toUInt32.toUInt64 ||| ((v >>> 32).toUInt32.toUInt64 <<< 32)).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (UInt64.toBitVec _).isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- **Theorem 45a (Production 32-bit Little-Endian Wire Round-Trip)**:
For EVERY `v : UInt32` (`f32.const` IEEE-754 bit pattern), `readLE32` after `pushLE32`
recovers `v` identically regardless of surrounding bytes! -/
theorem readLE32_pushLE32 (pre suf : ByteArray) (v : UInt32) :
    readLE32.run (mkReader (pushLE32 pre v ++ suf) pre.size) =
      .ok (v, mkReader (pushLE32 pre v ++ suf) (pushLE32 pre v).size) := by
  let bs4 : ByteArray := ByteArray.mk #[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]
  have hpeq : pushLE32 pre v = pre ++ bs4 := pushLE32_eq_append pre v
  have hsz4 : bs4.size = 4 := rfl
  rw [hpeq]
  unfold readLE32
  have hrb : (readBytes 4).run (mkReader (pre ++ bs4 ++ suf) pre.size) =
      .ok (bs4, mkReader (pre ++ bs4 ++ suf) (pre.size + 4)) := by
    simpa [hsz4] using readBytes_append pre bs4 suf
  rw [bind_ok hrb]
  simp only [StateT.run, pure, Pure.pure, StateT.pure, Except.pure, ByteArray.size_append, hsz4]
  congr 1; congr 1
  exact u32_reconstruct_le v

/-- **Theorem 45b (Production 64-bit Little-Endian Wire Round-Trip)**:
For EVERY `v : UInt64` (`f64.const` IEEE-754 bit pattern), `readLE64` after `pushLE64`
recovers `v` identically regardless of surrounding bytes! -/
theorem readLE64_pushLE64 (pre suf : ByteArray) (v : UInt64) :
    readLE64.run (mkReader (pushLE64 pre v ++ suf) pre.size) =
      .ok (v, mkReader (pushLE64 pre v ++ suf) (pushLE64 pre v).size) := by
  unfold pushLE64 readLE64
  have h1 : pushLE32 (pushLE32 pre v.toUInt32) (v >>> 32).toUInt32 ++ suf =
      pushLE32 pre v.toUInt32 ++
        (ByteArray.mk #[(v >>> 32).toUInt32.toUInt8, ((v >>> 32).toUInt32 >>> 8).toUInt8,
                        ((v >>> 32).toUInt32 >>> 16).toUInt8, ((v >>> 32).toUInt32 >>> 24).toUInt8] ++ suf) := by
    rw [pushLE32_eq_append (pushLE32 pre v.toUInt32), ByteArray.append_assoc]
  have hr1 : readLE32.run (mkReader (pushLE32 (pushLE32 pre v.toUInt32) (v >>> 32).toUInt32 ++ suf) pre.size) =
      .ok (v.toUInt32, mkReader (pushLE32 (pushLE32 pre v.toUInt32) (v >>> 32).toUInt32 ++ suf)
        (pushLE32 pre v.toUInt32).size) := by
    rw [h1]; exact readLE32_pushLE32 pre _ v.toUInt32
  rw [bind_ok hr1]
  rw [bind_ok (readLE32_pushLE32 (pushLE32 pre v.toUInt32) suf (v >>> 32).toUInt32)]
  simp only [StateT.run, pure, Pure.pure, StateT.pure, Except.pure]
  congr 1; congr 1
  exact u64_reconstruct_le v

-- ============================================================================
-- Theorem 46: Production `readValType` / `pushValType` Wire Round-Trip
-- ============================================================================

/-- Valid concrete WebAssembly value types (MVP, SIMD, reference, EH, and WasmGC typed refs). -/
def isValidValType : ValType → Bool
  | .i32 | .i64 | .f32 | .f64 | .v128
  | .funcref | .externref | .exnref
  | .ref _ _ => true
  | _ => false

/-- **Theorem 46 (Production `readValType` / `pushValType` Wire Round-Trip)**:
For EVERY valid WebAssembly `ValType` (including MVP numeric types, SIMD `v128`, `funcref`,
`externref`, `exnref`, and WasmGC concrete typed refs `.ref nullable heapType` for ANY signed
`heapType : Int`), `readValType` recovers `vt` identically! -/
theorem readValType_pushValType (pre suf : ByteArray) (vt : ValType) (hv : isValidValType vt = true) :
    readValType.run (mkReader (pushValType pre vt ++ suf) pre.size) =
      .ok (vt, mkReader (pushValType pre vt ++ suf) (pushValType pre vt).size) := by
  cases vt with
  | ref nullable ht =>
    cases nullable with
    | true =>
      simp only [pushValType]; unfold readValType
      have heq : pushSleb (pre.push 0x63) ht ++ suf = pre.push 0x63 ++ (encodeSleb ht ++ suf) := by
        unfold pushSleb; rw [ByteArray.append_assoc]
      have hb : readByte.run (mkReader (pushSleb (pre.push 0x63) ht ++ suf) pre.size) =
          .ok (0x63, mkReader (pushSleb (pre.push 0x63) ht ++ suf) (pre.size + 1)) := by
        rw [heq]; exact readByte_push pre (encodeSleb ht ++ suf) 0x63
      rw [bind_ok hb]
      simp only [beq_self_eq_true, ↓reduceIte]
      have hpos : pre.size + 1 = (pre.push 0x63).size := by rw [ByteArray.size_push]
      rw [hpos, bind_ok (readSleb_pushSleb (pre.push 0x63) suf ht)]
      rfl
    | false =>
      simp only [pushValType]; unfold readValType
      have heq : pushSleb (pre.push 0x64) ht ++ suf = pre.push 0x64 ++ (encodeSleb ht ++ suf) := by
        unfold pushSleb; rw [ByteArray.append_assoc]
      have hb : readByte.run (mkReader (pushSleb (pre.push 0x64) ht ++ suf) pre.size) =
          .ok (0x64, mkReader (pushSleb (pre.push 0x64) ht ++ suf) (pre.size + 1)) := by
        rw [heq]; exact readByte_push pre (encodeSleb ht ++ suf) 0x64
      rw [bind_ok hb]
      simp only [show ((0x64 : UInt8) == 0x63) = false by decide, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true]
      have hpos : pre.size + 1 = (pre.push 0x64).size := by rw [ByteArray.size_push]
      rw [hpos, bind_ok (readSleb_pushSleb (pre.push 0x64) suf ht)]
      rfl
  | i32 | i64 | f32 | f64 | v128 | funcref | externref | exnref =>
    simp only [pushValType]; unfold readValType
    rw [bind_ok (readByte_push pre suf _)]
    simp [ValType.toByte, ValType.fromByte, ByteArray.size_push, StateT.run, pure, Pure.pure, StateT.pure, Except.pure]
  | void | raw _ =>
    simp [isValidValType] at hv

-- ============================================================================
-- Theorem 47: Production `readLimits` / `pushLimits` Wire Round-Trip
-- ============================================================================

/-- **Theorem 47 (Production `readLimits` / `pushLimits` Wire Round-Trip)**:
For EVERY well-formed `Limits` (32-bit, 64-bit `memory64`, shared threads, with/without maximum:
`lim.hasMax = lim.maximum.isSome`), `readLimits` recovers `lim` identically! -/
theorem readLimits_pushLimits (pre suf : ByteArray) (lim : Limits)
    (hwf : lim.hasMax = lim.maximum.isSome) :
    readLimits.run (mkReader (pushLimits pre lim ++ suf) pre.size) =
      .ok (lim, mkReader (pushLimits pre lim ++ suf) (pushLimits pre lim).size) := by
  rcases lim with ⟨flags, initial, maximum⟩
  cases maximum with
  | none =>
    have hnoMax : ((flags &&& limitsHasMax) != 0) = false := by
      simpa [Limits.hasMax] using hwf
    simp only [pushLimits]; unfold readLimits
    have heq : pushUleb (pre.push flags) initial ++ suf = pre.push flags ++ (encodeUleb initial ++ suf) := by
      unfold pushUleb; rw [ByteArray.append_assoc]
    have hb : readByte.run (mkReader (pushUleb (pre.push flags) initial ++ suf) pre.size) =
        .ok (flags, mkReader (pushUleb (pre.push flags) initial ++ suf) (pre.size + 1)) := by
      rw [heq]; exact readByte_push pre (encodeUleb initial ++ suf) flags
    rw [bind_ok hb]
    have hpos : pre.size + 1 = (pre.push flags).size := by rw [ByteArray.size_push]
    rw [hpos, bind_ok (readUleb_pushUleb (pre.push flags) suf initial)]
    simp only [hnoMax, Bool.false_eq_true, ↓reduceIte]
    rfl
  | some mx =>
    have hMax : ((flags &&& limitsHasMax) != 0) = true := by
      simpa [Limits.hasMax] using hwf
    have hLimMax : (Limits.mk flags initial (some mx)).hasMax = true := hMax
    simp only [pushLimits, hLimMax, ↓reduceIte]; unfold readLimits
    have heq1 : pushUleb (pushUleb (pre.push flags) initial) mx ++ suf =
        pre.push flags ++ (encodeUleb initial ++ encodeUleb mx ++ suf) := by
      unfold pushUleb; rw [ByteArray.append_assoc, ByteArray.append_assoc, ByteArray.append_assoc]
    have hb : readByte.run (mkReader (pushUleb (pushUleb (pre.push flags) initial) mx ++ suf) pre.size) =
        .ok (flags, mkReader (pushUleb (pushUleb (pre.push flags) initial) mx ++ suf) (pre.size + 1)) := by
      rw [heq1]; exact readByte_push pre _ flags
    rw [bind_ok hb]
    have heq2 : pushUleb (pushUleb (pre.push flags) initial) mx ++ suf =
        pushUleb (pre.push flags) initial ++ (encodeUleb mx ++ suf) := by
      unfold pushUleb; rw [ByteArray.append_assoc]
    have hpos1 : pre.size + 1 = (pre.push flags).size := by rw [ByteArray.size_push]
    have hi : readUleb.run (mkReader (pushUleb (pushUleb (pre.push flags) initial) mx ++ suf) (pre.push flags).size) =
        .ok (initial, mkReader (pushUleb (pushUleb (pre.push flags) initial) mx ++ suf)
          (pushUleb (pre.push flags) initial).size) := by
      rw [heq2]; exact readUleb_pushUleb (pre.push flags) (encodeUleb mx ++ suf) initial
    rw [hpos1, bind_ok hi]
    simp only [hMax, ↓reduceIte]
    rw [bind_ok (map_ok (readUleb_pushUleb (pushUleb (pre.push flags) initial) suf mx)), pure_ok]

-- ============================================================================
-- Theorem 48: Production `readBlockType` / `pushBlockType` Wire Round-Trip
-- ============================================================================

def isValidBlockType : BlockType → Bool
  | .empty => true
  | .valType vt => isValidValType vt
  | .typeIdx _ => true

private theorem byteArray_getBang_pos (ba : ByteArray) (i : Nat) (h : i < ba.size) :
    ba[i]! = ba[i]'h := by
  simp [getElem!, decidableGetElem?, h]

private theorem readBlockType_singleByte (pre suf : ByteArray) (b : UInt8) (vt : ValType)
    (h40 : (b == 0x40) = false) (h63 : (b == 0x63) = false) (h64 : (b == 0x64) = false)
    (hval : ((b == 0x7f) || (b == 0x7e) || (b == 0x7d) || (b == 0x7c) || (b == 0x7b) ||
      (decide (b ≥ 0x69) && decide (b ≤ 0x74))) = true)
    (hfrom : ValType.fromByte b = vt) :
    readBlockType.run (mkReader (pre.push b ++ suf) pre.size) =
      .ok (.valType vt, mkReader (pre.push b ++ suf) (pre.push b).size) := by
  unfold readBlockType
  rw [bind_ok (get_ok _)]
  have hlt : pre.size < (pre.push b ++ suf).size := by
    rw [ByteArray.size_append, ByteArray.size_push]; omega
  have hnotge : ¬ (pre.size ≥ (pre.push b ++ suf).size) := by omega
  have hget : (pre.push b ++ suf)[pre.size]! = b := by
    rw [byteArray_getBang_pos _ _ hlt]
    have hlt1 : pre.size < (pre.push b).size := by rw [ByteArray.size_push]; omega
    rw [byteArray_getElem_append_left (pre.push b) suf pre.size hlt1, byteArray_getElem_push_eq]
  simp only [hnotge, ↓reduceIte, hget, h40, h63, h64, hval, Bool.or_self, Bool.false_eq_true]
  rw [bind_ok (readByte_push pre suf b), pure_ok, hfrom, ByteArray.size_push]

/-- **Theorem 48 (Production `readBlockType` / `pushBlockType` Wire Round-Trip)**:
For EVERY valid `BlockType` (`.empty`, `.valType vt` for any valid `ValType`, or `.typeIdx idx`
for ANY `idx : Nat`), `readBlockType` after `pushBlockType` recovers `bt` identically!
Powered by Theorem 40 (`encodeSleb_nonneg_firstByte_disjoint`). -/
theorem readBlockType_pushBlockType (pre suf : ByteArray) (bt : BlockType) (hv : isValidBlockType bt = true) :
    readBlockType.run (mkReader (pushBlockType pre bt ++ suf) pre.size) =
      .ok (bt, mkReader (pushBlockType pre bt ++ suf) (pushBlockType pre bt).size) := by
  cases bt with
  | empty =>
    simp only [pushBlockType]; unfold readBlockType
    rw [bind_ok (get_ok _)]
    have hlt : pre.size < (pre.push 0x40 ++ suf).size := by
      rw [ByteArray.size_append, ByteArray.size_push]; omega
    have hnotge : ¬ (pre.size ≥ (pre.push 0x40 ++ suf).size) := by omega
    have hget : (pre.push 0x40 ++ suf)[pre.size]! = 0x40 := by
      rw [byteArray_getBang_pos _ _ hlt]
      have hlt1 : pre.size < (pre.push 0x40).size := by rw [ByteArray.size_push]; omega
      rw [byteArray_getElem_append_left (pre.push 0x40) suf pre.size hlt1, byteArray_getElem_push_eq]
    simp only [hnotge, ↓reduceIte, hget, beq_self_eq_true]
    rw [bind_ok (readByte_push pre suf 0x40), pure_ok, ByteArray.size_push]
  | valType vt =>
    simp only [isValidBlockType] at hv
    simp only [pushBlockType]
    cases vt with
    | ref nullable ht =>
      unfold readBlockType
      rw [bind_ok (get_ok _)]
      cases nullable with
      | true =>
        have heq : pushValType pre (.ref true ht) ++ suf = pre.push 0x63 ++ (encodeSleb ht ++ suf) := by
          unfold pushValType pushSleb; rw [ByteArray.append_assoc]
        have hlt : pre.size < (pushValType pre (.ref true ht) ++ suf).size := by
          rw [heq, ByteArray.size_append, ByteArray.size_push]; omega
        have hnotge : ¬ (pre.size ≥ (pushValType pre (.ref true ht) ++ suf).size) := by omega
        have hget : (pushValType pre (.ref true ht) ++ suf)[pre.size]! = 0x63 := by
          rw [byteArray_getBang_pos _ _ hlt]
          simp only [heq]
          have hlt1 : pre.size < (pre.push 0x63).size := by rw [ByteArray.size_push]; omega
          rw [byteArray_getElem_append_left (pre.push 0x63) _ pre.size hlt1, byteArray_getElem_push_eq]
        simp only [hnotge, ↓reduceIte, hget,
          show ((0x63 : UInt8) == 0x40) = false by decide, Bool.false_eq_true, beq_self_eq_true, Bool.true_or]
        rw [bind_ok (readValType_pushValType pre suf (.ref true ht) rfl), pure_ok]
      | false =>
        have heq : pushValType pre (.ref false ht) ++ suf = pre.push 0x64 ++ (encodeSleb ht ++ suf) := by
          unfold pushValType pushSleb; rw [ByteArray.append_assoc]
        have hlt : pre.size < (pushValType pre (.ref false ht) ++ suf).size := by
          rw [heq, ByteArray.size_append, ByteArray.size_push]; omega
        have hnotge : ¬ (pre.size ≥ (pushValType pre (.ref false ht) ++ suf).size) := by omega
        have hget : (pushValType pre (.ref false ht) ++ suf)[pre.size]! = 0x64 := by
          rw [byteArray_getBang_pos _ _ hlt]
          simp only [heq]
          have hlt1 : pre.size < (pre.push 0x64).size := by rw [ByteArray.size_push]; omega
          rw [byteArray_getElem_append_left (pre.push 0x64) _ pre.size hlt1, byteArray_getElem_push_eq]
        simp only [hnotge, ↓reduceIte, hget,
          show ((0x64 : UInt8) == 0x40) = false by decide, Bool.false_eq_true,
          show ((0x64 : UInt8) == 0x63) = false by decide, beq_self_eq_true, Bool.or_true]
        rw [bind_ok (readValType_pushValType pre suf (.ref false ht) rfl), pure_ok]
    | i32 | i64 | f32 | f64 | v128 | funcref | externref | exnref =>
      simp only [pushValType, ValType.toByte]
      exact readBlockType_singleByte pre suf _ _ (by decide) (by decide) (by decide) (by decide) rfl
    | void | raw _ =>
      simp [isValidValType] at hv
  | typeIdx idx =>
    simp only [pushBlockType]; unfold readBlockType
    rw [bind_ok (get_ok _)]
    have hposEnc : 0 < (encodeSleb (idx : Int)).size := by
      simp [encodeSleb, ByteArray.size]
      unfold encodeSlebList; dsimp only; split <;> simp
    have hlt : pre.size < (pushSleb pre (idx : Int) ++ suf).size := by
      unfold pushSleb; rw [ByteArray.size_append, ByteArray.size_append]; omega
    have hnotge : ¬ (pre.size ≥ (pushSleb pre (idx : Int) ++ suf).size) := by omega
    have hget : (pushSleb pre (idx : Int) ++ suf)[pre.size]! = (encodeSleb (idx : Int))[0]'hposEnc := by
      have hlt' : pre.size < (pre ++ encodeSleb (idx : Int) ++ suf).size := by
        simpa [pushSleb] using hlt
      unfold pushSleb
      rw [byteArray_getBang_pos _ _ hlt']
      have hlt1 : pre.size < (pre ++ encodeSleb (idx : Int)).size := by rw [ByteArray.size_append]; omega
      rw [ByteArray.getElem_append_left hlt1]
      simpa using byteArray_getElem_append_right pre (encodeSleb (idx : Int)) 0 hposEnc
    let b0 := (encodeSleb (idx : Int))[0]'hposEnc
    have hb0 : b0.toNat < 64 ∨ 128 ≤ b0.toNat := encodeSleb_nonneg_firstByte_disjoint idx
    have hnot40 : (b0 == 0x40) = false := by
      apply beq_false_of_ne; intro h; have := congrArg UInt8.toNat h; simp at this; omega
    have hnot63 : (b0 == 0x63) = false := by
      apply beq_false_of_ne; intro h; have := congrArg UInt8.toNat h; simp at this; omega
    have hnot64 : (b0 == 0x64) = false := by
      apply beq_false_of_ne; intro h; have := congrArg UInt8.toNat h; simp at this; omega
    have hnotVal : (
      (b0 == 0x7f) || (b0 == 0x7e) || (b0 == 0x7d) || (b0 == 0x7c) || (b0 == 0x7b) ||
      (decide (b0 ≥ 0x69) && decide (b0 ≤ 0x74))) = false := by
      have hne : ∀ (x : UInt8), x.toNat ∈ [0x7f, 0x7e, 0x7d, 0x7c, 0x7b] → (b0 == x) = false := by
        intro x hx; apply beq_false_of_ne; intro h
        have := congrArg UInt8.toNat h; simp at hx; omega
      have hnotRange : ¬ (b0 ≥ 0x69 ∧ b0 ≤ 0x74) := by
        intro ⟨ha, hb⟩
        have h1 : (0x69 : UInt8).toNat ≤ b0.toNat := ha
        have h2 : b0.toNat ≤ (0x74 : UInt8).toNat := hb
        simp at h1 h2; omega
      have hnr : (decide (b0 ≥ 0x69) && decide (b0 ≤ 0x74)) = false := by
        by_cases h1 : b0 ≥ 0x69 <;> by_cases h2 : b0 ≤ 0x74 <;> simp [h1, h2]
        exact hnotRange ⟨h1, h2⟩
      simp [hne 0x7f (by simp), hne 0x7e (by simp), hne 0x7d (by simp), hne 0x7c (by simp), hne 0x7b (by simp), hnr]
    simp only [hnotge, ↓reduceIte, hget]
    simp only [show (encodeSleb (idx : Int))[0]'hposEnc = b0 from rfl,
      hnot40, hnot63, hnot64, hnotVal, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok (readSleb_pushSleb pre suf (idx : Int)), pure_ok]
    rfl


-- ============================================================================
-- Theorem 49: Production `readMemArg` / `pushMemArg` (Single & Multi-Memory!)
-- ============================================================================

private theorem nat_and_0x40_or_0x40 (a : Nat) : ((a ||| 0x40) &&& 0x40) ≠ 0 := by
  intro hzero
  have hbit := congrArg (fun x => Nat.testBit x 6) hzero
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hbit
  have h64 : Nat.testBit 0x40 6 = true := by decide
  rw [h64, Bool.or_true, Bool.and_true] at hbit
  contradiction

private theorem nat_and_0x3f_of_or_0x40 (a : Nat) (ha : a < 64) : ((a ||| 0x40) &&& 0x3f) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  have h3f : 0x3f = 2 ^ 6 - 1 := rfl
  have h40 : 0x40 = 2 ^ 6 := rfl
  by_cases hi : i < 6
  · have hb3f : Nat.testBit 0x3f i = true := by
      rw [h3f, Nat.testBit_two_pow_sub_one]; simp [hi]
    have hb40 : Nat.testBit 0x40 i = false := by
      rw [h40, Nat.testBit_two_pow]; simp [Nat.ne_of_gt hi]
    simp [hb3f, hb40]
  · have hb3f : Nat.testBit 0x3f i = false := by
      rw [h3f, Nat.testBit_two_pow_sub_one]; simp [hi]
    have hba : Nat.testBit a i = false := by
      apply Nat.testBit_lt_two_pow
      have : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simp [hb3f, hba]

/-- **Theorem 49 (Production `readMemArg` / `pushMemArg` Single- & Multi-Memory Wire Round-Trip)**:
For EVERY `MemArg` with `ma.align < 64` (covering BOTH standard single-memory `memIdx = none` AND
multi-memory `memIdx = some midx` with bit-6 `0x40` encoding), `readMemArg` recovers `ma` identically! -/
theorem readMemArg_pushMemArg (pre suf : ByteArray) (ma : MemArg) (ha : ma.align < 64) :
    readMemArg.run (mkReader (pushMemArg pre ma ++ suf) pre.size) =
      .ok (ma, mkReader (pushMemArg pre ma ++ suf) (pushMemArg pre ma).size) := by
  rcases ma with ⟨align, offset, memIdx⟩
  dsimp only at ha
  cases memIdx with
  | none =>
    simp only [pushMemArg]; unfold readMemArg
    have heq : pushUleb (pushUleb pre align) offset ++ suf =
        pushUleb pre align ++ (encodeUleb offset ++ suf) := by
      unfold pushUleb; rw [ByteArray.append_assoc]
    have h1 : readUleb.run (mkReader (pushUleb (pushUleb pre align) offset ++ suf) pre.size) =
        .ok (align, mkReader (pushUleb (pushUleb pre align) offset ++ suf) (pushUleb pre align).size) := by
      rw [heq]; exact readUleb_pushUleb pre (encodeUleb offset ++ suf) align
    rw [bind_ok h1]
    have hbit0 : (align &&& 0x40) = 0 := by
      have h1 : 0x40 = 2 ^ 6 := rfl
      rw [h1]; apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : 6 = i
      · subst hi; rw [Nat.testBit_lt_two_pow ha]; simp
      · simp [hi]
    simp only [hbit0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok (readUleb_pushUleb (pushUleb pre align) suf offset)]
    rfl
  | some midx =>
    simp only [pushMemArg]; unfold readMemArg
    have heq1 : pushUleb (pushUleb (pushUleb pre (align ||| 0x40)) midx) offset ++ suf =
        pushUleb pre (align ||| 0x40) ++ (encodeUleb midx ++ encodeUleb offset ++ suf) := by
      simp only [pushUleb, ByteArray.append_assoc]
    have h1 : readUleb.run (mkReader (pushUleb (pushUleb (pushUleb pre (align ||| 0x40)) midx) offset ++ suf) pre.size) =
        .ok (align ||| 0x40, mkReader (pushUleb (pushUleb (pushUleb pre (align ||| 0x40)) midx) offset ++ suf)
          (pushUleb pre (align ||| 0x40)).size) := by
      rw [heq1]; exact readUleb_pushUleb pre _ (align ||| 0x40)
    rw [bind_ok h1]
    have hbit1 : (((align ||| 0x40) &&& 0x40) != 0) = true := bne_iff_ne.mpr (nat_and_0x40_or_0x40 align)
    simp only [hbit1, ↓reduceIte]
    have heq2 : pushUleb (pushUleb (pushUleb pre (align ||| 0x40)) midx) offset ++ suf =
        pushUleb (pushUleb pre (align ||| 0x40)) midx ++ (encodeUleb offset ++ suf) := by
      simp only [pushUleb, ByteArray.append_assoc]
    have h2 : readUleb.run (mkReader (pushUleb (pushUleb (pushUleb pre (align ||| 0x40)) midx) offset ++ suf)
          (pushUleb pre (align ||| 0x40)).size) =
        .ok (midx, mkReader (pushUleb (pushUleb (pushUleb pre (align ||| 0x40)) midx) offset ++ suf)
          (pushUleb (pushUleb pre (align ||| 0x40)) midx).size) := by
      rw [heq2]; exact readUleb_pushUleb (pushUleb pre (align ||| 0x40)) (encodeUleb offset ++ suf) midx
    rw [bind_ok h2]
    rw [bind_ok (readUleb_pushUleb (pushUleb (pushUleb pre (align ||| 0x40)) midx) suf offset)]
    simp only [nat_and_0x3f_of_or_0x40 align ha]
    rfl

-- ============================================================================
-- Theorem 50: Production `readInstr` / `encodeInstr` Wire Round-Trip!
-- ============================================================================

/-- Well-formedness predicate matching WebAssembly 2.0/GC/SIMD/Threads binary spec opcodes. -/
def isWellFormedInstr : Instr → Bool
  | .block bt | .loop bt | .«if» bt | .tryLegacy bt => isValidBlockType bt
  | .catchLegacy _ | .throw _ | .rethrow _ | .br _ | .brIf _
  | .call _ | .callIndirect _ _ | .returnCall _ | .returnCallIndirect _ _
  | .callRef _ | .returnCallRef _ | .delegate _
  | .localGet _ | .localSet _ | .localTee _
  | .globalGet _ | .globalSet _ | .tableGet _ | .tableSet _
  | .memorySize _ | .memoryGrow _
  | .i32Const _ | .i64Const _ | .f32Const _ | .f64Const _
  | .refNull _ | .refFunc _ | .brOnNull _ | .brOnNonNull _
  | .memoryInit _ _ | .dataDrop _ | .memoryCopy _ _ | .memoryFill _
  | .tableInit _ _ | .elemDrop _ | .tableCopy _ _ | .tableGrow _ | .tableSize _ | .tableFill _
  | .atomicFence => true
  | .memOp op ma => (0x28 <= op && op <= 0x3e) && ma.align < 64
  | .fcNoImm sub => sub <= 7
  | .gcNoImm sub => sub == 15 || (26 <= sub && sub <= 30)
  | .gcTypeImm sub _ =>
      sub == 0 || sub == 1 || sub == 6 || sub == 7 || sub == 11 ||
      sub == 12 || sub == 13 || sub == 14 || sub == 16
  | .gcTypeFieldImm sub _ _ =>
      sub == 2 || sub == 3 || sub == 4 || sub == 5 || sub == 8 || sub == 17
  | .gcTypeSegImm sub _ _ => sub == 9 || sub == 10 || sub == 18 || sub == 19
  | .gcHeapTypeImm sub _ => 20 <= sub && sub <= 23
  | .gcBrOnCast sub _ _ _ _ => sub == 24 || sub == 25
  | .simdMem sub ma => (sub <= 11 || sub == 92 || sub == 93) && ma.align < 64
  | .simdBytes16 sub bs => (sub == 12 || sub == 13) && bs.size == 16
  | .simdLane sub _ => 21 <= sub && sub <= 34
  | .simdMemLane sub ma _ => (84 <= sub && sub <= 91) && ma.align < 64
  | .simdNoImm sub =>
      !(sub <= 11 || sub == 92 || sub == 93 || sub == 12 || sub == 13 ||
        (21 <= sub && sub <= 34) || (84 <= sub && sub <= 91))
  | .atomicMem sub ma => sub != 0x03 && ma.align < 64
  | _ => false

private theorem pushBlockType_ext (bt : BlockType) : ∀ ba, ∃ ext, pushBlockType ba bt = ba ++ ext := by
  intro ba
  cases bt with
  | empty => exact ⟨ByteArray.mk #[0x40], byteArray_push_eq_append ba 0x40⟩
  | typeIdx idx => exact ⟨encodeSleb (idx : Int), rfl⟩
  | valType vt =>
    cases vt with
    | ref nullable ht =>
      cases nullable with
      | true =>
        refine ⟨ByteArray.mk #[0x63] ++ encodeSleb ht, ?_⟩
        simp only [pushBlockType, pushValType, pushSleb]
        rw [byteArray_push_eq_append, ByteArray.append_assoc]
      | false =>
        refine ⟨ByteArray.mk #[0x64] ++ encodeSleb ht, ?_⟩
        simp only [pushBlockType, pushValType, pushSleb]
        rw [byteArray_push_eq_append, ByteArray.append_assoc]
    | i32 | i64 | f32 | f64 | v128 | funcref | externref | exnref | void | raw _ =>
      exact ⟨ByteArray.mk #[ValType.toByte _], byteArray_push_eq_append ba _⟩

private theorem pushMemArg_ext (ma : MemArg) : ∀ ba, ∃ ext, pushMemArg ba ma = ba ++ ext := by
  intro ba
  rcases ma with ⟨align, offset, memIdx⟩
  cases memIdx with
  | none =>
    refine ⟨encodeUleb align ++ encodeUleb offset, ?_⟩
    simp only [pushMemArg, pushUleb]; rw [ByteArray.append_assoc]
  | some midx =>
    refine ⟨encodeUleb (align ||| 0x40) ++ encodeUleb midx ++ encodeUleb offset, ?_⟩
    simp only [pushMemArg, pushUleb, ByteArray.append_assoc]

private theorem runOpBlockType (pre suf : ByteArray) (op : UInt8) (bt : BlockType) :
    readByte.run (mkReader (pushBlockType (pre.push op) bt ++ suf) pre.size) =
      .ok (op, mkReader (pushBlockType (pre.push op) bt ++ suf) (pre.push op).size) := by
  rcases pushBlockType_ext bt (pre.push op) with ⟨ext, hext⟩
  rw [hext, ByteArray.append_assoc, ByteArray.size_push]
  exact readByte_push pre (ext ++ suf) op

private theorem runOpMemArg (pre suf : ByteArray) (op : UInt8) (ma : MemArg) :
    readByte.run (mkReader (pushMemArg (pre.push op) ma ++ suf) pre.size) =
      .ok (op, mkReader (pushMemArg (pre.push op) ma ++ suf) (pre.push op).size) := by
  rcases pushMemArg_ext ma (pre.push op) with ⟨ext, hext⟩
  rw [hext, ByteArray.append_assoc, ByteArray.size_push]
  exact readByte_push pre (ext ++ suf) op

private theorem runOpUleb (pre suf : ByteArray) (op : UInt8) (x : Nat) :
    readByte.run (mkReader (pushUleb (pre.push op) x ++ suf) pre.size) =
      .ok (op, mkReader (pushUleb (pre.push op) x ++ suf) (pre.push op).size) := by
  simp only [pushUleb, ByteArray.append_assoc, ByteArray.size_push]
  exact readByte_push pre (encodeUleb x ++ suf) op

private theorem runOpUleb2 (pre suf : ByteArray) (op : UInt8) (a b : Nat) :
    readByte.run (mkReader (pushUleb (pushUleb (pre.push op) a) b ++ suf) pre.size) =
      .ok (op, mkReader (pushUleb (pushUleb (pre.push op) a) b ++ suf) (pre.push op).size) := by
  simp only [pushUleb, ByteArray.append_assoc, ByteArray.size_push]
  exact readByte_push pre (encodeUleb a ++ (encodeUleb b ++ suf)) op

private theorem runOpUleb3 (pre suf : ByteArray) (op : UInt8) (a b c : Nat) :
    readByte.run (mkReader (pushUleb (pushUleb (pushUleb (pre.push op) a) b) c ++ suf) pre.size) =
      .ok (op, mkReader (pushUleb (pushUleb (pushUleb (pre.push op) a) b) c ++ suf) (pre.push op).size) := by
  simp only [pushUleb, ByteArray.append_assoc, ByteArray.size_push]
  exact readByte_push pre (encodeUleb a ++ (encodeUleb b ++ (encodeUleb c ++ suf))) op

private theorem runOpSleb (pre suf : ByteArray) (op : UInt8) (z : Int) :
    readByte.run (mkReader (pushSleb (pre.push op) z ++ suf) pre.size) =
      .ok (op, mkReader (pushSleb (pre.push op) z ++ suf) (pre.push op).size) := by
  simp only [pushSleb, ByteArray.append_assoc, ByteArray.size_push]
  exact readByte_push pre (encodeSleb z ++ suf) op

private theorem runUleb2 (ba suf : ByteArray) (a b : Nat) :
    readUleb.run (mkReader (pushUleb (pushUleb ba a) b ++ suf) ba.size) =
      .ok (a, mkReader (pushUleb (pushUleb ba a) b ++ suf) (pushUleb ba a).size) := by
  have h : pushUleb (pushUleb ba a) b ++ suf = pushUleb ba a ++ (encodeUleb b ++ suf) := by
    simp only [pushUleb, ByteArray.append_assoc]
  rw [h]; exact readUleb_pushUleb ba (encodeUleb b ++ suf) a

private theorem runUleb3 (ba suf : ByteArray) (a b c : Nat) :
    readUleb.run (mkReader (pushUleb (pushUleb (pushUleb ba a) b) c ++ suf) ba.size) =
      .ok (a, mkReader (pushUleb (pushUleb (pushUleb ba a) b) c ++ suf) (pushUleb ba a).size) := by
  have h : pushUleb (pushUleb (pushUleb ba a) b) c ++ suf =
      pushUleb ba a ++ (encodeUleb b ++ encodeUleb c ++ suf) := by
    simp only [pushUleb, ByteArray.append_assoc]
  rw [h]; exact readUleb_pushUleb ba (encodeUleb b ++ encodeUleb c ++ suf) a

private theorem readInstr_step_0xfb {r r1 : BinReader}
    (h1 : readByte.run r = .ok (0xfb, r1)) :
    readInstr.run r = (do
      let sub ← readUleb
      match sub with
      | 0 | 1 | 6 | 7 | 11 | 12 | 13 | 14 | 16 => return Instr.gcTypeImm sub (← readUleb)
      | 2 | 3 | 4 | 5 | 8 | 17 => let t ← readUleb; let f ← readUleb; return Instr.gcTypeFieldImm sub t f
      | 9 | 10 | 18 | 19 => let t ← readUleb; let s ← readUleb; return Instr.gcTypeSegImm sub t s
      | 15 | 26 | 27 | 28 | 29 | 30 => return Instr.gcNoImm sub
      | 20 | 21 | 22 | 23 => return Instr.gcHeapTypeImm sub (← readSleb)
      | 24 | 25 =>
        let flags ← readByte; let lbl ← readUleb; let ht1 ← readSleb; let ht2 ← readSleb
        return Instr.gcBrOnCast sub flags lbl ht1 ht2
      | _ => throw s!"unknown 0xfb WasmGC subopcode {sub}").run r1 := by
  unfold readInstr
  rw [bind_ok h1]
  rfl

private theorem readInstr_step_0xfb_cast {r r1 r2 : BinReader} {sub : Nat}
    (h1 : readByte.run r = .ok (0xfb, r1))
    (h2 : readUleb.run r1 = .ok (sub, r2))
    (hsub : sub = 24 ∨ sub = 25) :
    readInstr.run r = (do
      let flags ← readByte
      let lbl ← readUleb
      let ht1 ← readSleb
      let ht2 ← readSleb
      return Instr.gcBrOnCast sub flags lbl ht1 ht2).run r2 := by
  rw [readInstr_step_0xfb h1, bind_ok h2]
  rcases hsub with rfl | rfl <;> rfl

private theorem readInstr_step_0xfc {r r1 : BinReader}
    (h1 : readByte.run r = .ok (0xfc, r1)) :
    readInstr.run r = (do
      let sub ← readUleb
      match sub with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => return Instr.fcNoImm sub
      | 8  => return Instr.memoryInit (← readUleb) (← readUleb)
      | 9  => return Instr.dataDrop (← readUleb)
      | 10 => return Instr.memoryCopy (← readUleb) (← readUleb)
      | 11 => return Instr.memoryFill (← readUleb)
      | 12 => return Instr.tableInit (← readUleb) (← readUleb)
      | 13 => return Instr.elemDrop (← readUleb)
      | 14 => return Instr.tableCopy (← readUleb) (← readUleb)
      | 15 => return Instr.tableGrow (← readUleb)
      | 16 => return Instr.tableSize (← readUleb)
      | 17 => return Instr.tableFill (← readUleb)
      | _  => throw s!"unknown 0xfc subopcode {sub}").run r1 := by
  unfold readInstr
  rw [bind_ok h1]
  rfl

private theorem readInstr_step_0xfd {r r1 : BinReader}
    (h1 : readByte.run r = .ok (0xfd, r1)) :
    readInstr.run r = (do
      let sub ← readUleb
      if sub ≤ 11 || sub == 92 || sub == 93 then return Instr.simdMem sub (← readMemArg)
      else if sub == 12 || sub == 13 then return Instr.simdBytes16 sub (← readBytes 16)
      else if sub ≥ 21 && sub ≤ 34 then return Instr.simdLane sub (← readByte)
      else if sub ≥ 84 && sub ≤ 91 then
        let ma ← readMemArg
        let lane ← readByte
        return Instr.simdMemLane sub ma lane
      else return Instr.simdNoImm sub).run r1 := by
  unfold readInstr
  rw [bind_ok h1]
  rfl

private theorem readInstr_step_0xfe {r r1 : BinReader}
    (h1 : readByte.run r = .ok (0xfe, r1)) :
    readInstr.run r = (do
      let sub ← readUleb
      if sub == 0x03 then
        let _ ← readByte
        return Instr.atomicFence
      else
        return Instr.atomicMem sub (← readMemArg)).run r1 := by
  unfold readInstr
  rw [bind_ok h1]
  rfl

/-- **Theorem 50 (Production `Wasm.readInstr` / `Wasm.encodeInstr` Full Instruction Round-Trip)**:
Directly on production `Wasm.encodeInstr` and `Wasm.readInstr`: for EVERY well-formed WebAssembly
instruction across MVP control/vars/memory/constants, legacy EH, tail calls, references, ALL 6 WasmGC
`0xfb` families, ALL 11 bulk-memory/table `0xfc` ops, ALL 5 SIMD128 `0xfd` families, and ALL `0xfe`
atomic ops (44 instruction constructors!), decoding immediately after encoding recovers `ins` verbatim! -/
theorem readInstr_encodeInstr (pre suf : ByteArray) (ins : Instr) (hwf : isWellFormedInstr ins = true) :
    readInstr.run (mkReader (encodeInstr pre ins ++ suf) pre.size) =
      .ok (ins, mkReader (encodeInstr pre ins ++ suf) (encodeInstr pre ins).size) := by
  have runOp : ∀ (op : UInt8) (ext : ByteArray),
      readByte.run (mkReader ((pre.push op ++ ext) ++ suf) pre.size) =
        .ok (op, mkReader ((pre.push op ++ ext) ++ suf) (pre.push op).size) := by
    intro op ext
    rw [ByteArray.append_assoc, ByteArray.size_push]
    exact readByte_push pre (ext ++ suf) op
  have runUleb1 : ∀ (ba : ByteArray) (n : Nat) (ext : ByteArray),
      readUleb.run (mkReader ((pushUleb ba n ++ ext) ++ suf) ba.size) =
        .ok (n, mkReader ((pushUleb ba n ++ ext) ++ suf) (pushUleb ba n).size) := by
    intro ba n ext
    rw [ByteArray.append_assoc]
    exact readUleb_pushUleb ba (ext ++ suf) n
  have runSleb1 : ∀ (ba : ByteArray) (z : Int) (ext : ByteArray),
      readSleb.run (mkReader ((pushSleb ba z ++ ext) ++ suf) ba.size) =
        .ok (z, mkReader ((pushSleb ba z ++ ext) ++ suf) (pushSleb ba z).size) := by
    intro ba z ext
    rw [ByteArray.append_assoc]
    exact readSleb_pushSleb ba (ext ++ suf) z
  cases ins with
  | block bt =>
    simp only [isWellFormedInstr] at hwf
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpBlockType pre suf 0x02 bt)]
    change (do let y ← readBlockType; return Instr.block y).run _ = _
    rw [bind_ok (readBlockType_pushBlockType (pre.push 0x02) suf bt hwf), pure_ok]
  | loop bt =>
    simp only [isWellFormedInstr] at hwf
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpBlockType pre suf 0x03 bt)]
    change (do let y ← readBlockType; return Instr.loop y).run _ = _
    rw [bind_ok (readBlockType_pushBlockType (pre.push 0x03) suf bt hwf), pure_ok]
  | «if» bt =>
    simp only [isWellFormedInstr] at hwf
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpBlockType pre suf 0x04 bt)]
    change (do let y ← readBlockType; return Instr.«if» y).run _ = _
    rw [bind_ok (readBlockType_pushBlockType (pre.push 0x04) suf bt hwf), pure_ok]
  | tryLegacy bt =>
    simp only [isWellFormedInstr] at hwf
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpBlockType pre suf 0x06 bt)]
    change (do let y ← readBlockType; return Instr.tryLegacy y).run _ = _
    rw [bind_ok (readBlockType_pushBlockType (pre.push 0x06) suf bt hwf), pure_ok]
  | catchLegacy x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x07 x)]
    change (do let y ← readUleb; return Instr.catchLegacy y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x07) suf x), pure_ok]
  | throw x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x08 x)]
    change (do let y ← readUleb; return Instr.throw y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x08) suf x), pure_ok]
  | rethrow x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x09 x)]
    change (do let y ← readUleb; return Instr.rethrow y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x09) suf x), pure_ok]
  | br x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x0c x)]
    change (do let y ← readUleb; return Instr.br y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x0c) suf x), pure_ok]
  | brIf x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x0d x)]
    change (do let y ← readUleb; return Instr.brIf y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x0d) suf x), pure_ok]
  | call x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x10 x)]
    change (do let y ← readUleb; return Instr.call y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x10) suf x), pure_ok]
  | returnCall x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x12 x)]
    change (do let y ← readUleb; return Instr.returnCall y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x12) suf x), pure_ok]
  | callRef x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x14 x)]
    change (do let y ← readUleb; return Instr.callRef y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x14) suf x), pure_ok]
  | returnCallRef x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x15 x)]
    change (do let y ← readUleb; return Instr.returnCallRef y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x15) suf x), pure_ok]
  | delegate x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x18 x)]
    change (do let y ← readUleb; return Instr.delegate y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x18) suf x), pure_ok]
  | localGet x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x20 x)]
    change (do let y ← readUleb; return Instr.localGet y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x20) suf x), pure_ok]
  | localSet x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x21 x)]
    change (do let y ← readUleb; return Instr.localSet y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x21) suf x), pure_ok]
  | localTee x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x22 x)]
    change (do let y ← readUleb; return Instr.localTee y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x22) suf x), pure_ok]
  | globalGet x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x23 x)]
    change (do let y ← readUleb; return Instr.globalGet y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x23) suf x), pure_ok]
  | globalSet x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x24 x)]
    change (do let y ← readUleb; return Instr.globalSet y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x24) suf x), pure_ok]
  | tableGet x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x25 x)]
    change (do let y ← readUleb; return Instr.tableGet y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x25) suf x), pure_ok]
  | tableSet x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x26 x)]
    change (do let y ← readUleb; return Instr.tableSet y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x26) suf x), pure_ok]
  | memorySize x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x3f x)]
    change (do let y ← readUleb; return Instr.memorySize y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x3f) suf x), pure_ok]
  | memoryGrow x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0x40 x)]
    change (do let y ← readUleb; return Instr.memoryGrow y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0x40) suf x), pure_ok]
  | refFunc x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0xd2 x)]
    change (do let y ← readUleb; return Instr.refFunc y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0xd2) suf x), pure_ok]
  | brOnNull x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0xd5 x)]
    change (do let y ← readUleb; return Instr.brOnNull y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0xd5) suf x), pure_ok]
  | brOnNonNull x =>
    simp only [encodeInstr]; unfold readInstr; rw [bind_ok (runOpUleb pre suf 0xd6 x)]
    change (do let y ← readUleb; return Instr.brOnNonNull y).run _ = _
    rw [bind_ok (readUleb_pushUleb (pre.push 0xd6) suf x), pure_ok]
  | callIndirect a b =>
    simp only [encodeInstr]; unfold readInstr
    rw [bind_ok (runOpUleb2 pre suf 0x11 a b)]
    change (do let x ← readUleb; let y ← readUleb; return Instr.callIndirect x y).run _ = _
    rw [bind_ok (runUleb2 (pre.push 0x11) suf a b),
        bind_ok (readUleb_pushUleb (pushUleb (pre.push 0x11) a) suf b), pure_ok]
  | returnCallIndirect a b =>
    simp only [encodeInstr]; unfold readInstr
    rw [bind_ok (runOpUleb2 pre suf 0x13 a b)]
    change (do let x ← readUleb; let y ← readUleb; return Instr.returnCallIndirect x y).run _ = _
    rw [bind_ok (runUleb2 (pre.push 0x13) suf a b),
        bind_ok (readUleb_pushUleb (pushUleb (pre.push 0x13) a) suf b), pure_ok]
  | memOp op ma =>
    simp only [isWellFormedInstr, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨hlo, hhi⟩, ha⟩
    have hop : op = 0x28 ∨ op = 0x29 ∨ op = 0x2a ∨ op = 0x2b ∨ op = 0x2c ∨ op = 0x2d ∨ op = 0x2e ∨
               op = 0x2f ∨ op = 0x30 ∨ op = 0x31 ∨ op = 0x32 ∨ op = 0x33 ∨ op = 0x34 ∨ op = 0x35 ∨
               op = 0x36 ∨ op = 0x37 ∨ op = 0x38 ∨ op = 0x39 ∨ op = 0x3a ∨ op = 0x3b ∨ op = 0x3c ∨
               op = 0x3d ∨ op = 0x3e := by
      have h1 : 40 ≤ op.toNat := hlo
      have h2 : op.toNat ≤ 62 := hhi
      have hof : op = UInt8.ofNat op.toNat := (UInt8.ofNat_toNat).symm
      rw [hof]; generalize op.toNat = k at h1 h2 ⊢
      have : k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43 ∨ k = 44 ∨ k = 45 ∨ k = 46 ∨ k = 47 ∨
             k = 48 ∨ k = 49 ∨ k = 50 ∨ k = 51 ∨ k = 52 ∨ k = 53 ∨ k = 54 ∨ k = 55 ∨
             k = 56 ∨ k = 57 ∨ k = 58 ∨ k = 59 ∨ k = 60 ∨ k = 61 ∨ k = 62 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (
      simp only [encodeInstr]; unfold readInstr
      rw [bind_ok (runOpMemArg pre suf _ ma)]
      change (do let x ← readMemArg; return Instr.memOp _ x).run _ = _
      rw [bind_ok (readMemArg_pushMemArg (pre.push _) suf ma ha), pure_ok])
  | i32Const v =>
    simp only [encodeInstr]; unfold readInstr
    rw [bind_ok (runOpSleb pre suf 0x41 v)]
    change (do let x ← readSleb; return Instr.i32Const x).run _ = _
    rw [bind_ok (readSleb_pushSleb (pre.push 0x41) suf v), pure_ok]
  | i64Const v =>
    simp only [encodeInstr]; unfold readInstr
    rw [bind_ok (runOpSleb pre suf 0x42 v)]
    change (do let x ← readSleb; return Instr.i64Const x).run _ = _
    rw [bind_ok (readSleb_pushSleb (pre.push 0x42) suf v), pure_ok]
  | refNull v =>
    simp only [encodeInstr]; unfold readInstr
    rw [bind_ok (runOpSleb pre suf 0xd0 v)]
    change (do let x ← readSleb; return Instr.refNull x).run _ = _
    rw [bind_ok (readSleb_pushSleb (pre.push 0xd0) suf v), pure_ok]
  | f32Const bits =>
    simp only [encodeInstr]; unfold readInstr
    have heq := pushLE32_eq_append (pre.push 0x43) bits
    have hop : readByte.run (mkReader (pushLE32 (pre.push 0x43) bits ++ suf) pre.size) =
        .ok (0x43, mkReader (pushLE32 (pre.push 0x43) bits ++ suf) (pre.push 0x43).size) := by
      rw [heq]; exact runOp 0x43 _
    rw [bind_ok hop]
    change (do let x ← readLE32; return Instr.f32Const x).run _ = _
    rw [bind_ok (readLE32_pushLE32 (pre.push 0x43) suf bits), pure_ok]
  | f64Const bits =>
    simp only [encodeInstr]; unfold readInstr
    have heq : pushLE64 (pre.push 0x44) bits = pre.push 0x44 ++
        (ByteArray.mk #[bits.toUInt32.toUInt8, (bits.toUInt32 >>> 8).toUInt8,
                        (bits.toUInt32 >>> 16).toUInt8, (bits.toUInt32 >>> 24).toUInt8] ++
         ByteArray.mk #[(bits >>> 32).toUInt32.toUInt8, ((bits >>> 32).toUInt32 >>> 8).toUInt8,
                        ((bits >>> 32).toUInt32 >>> 16).toUInt8, ((bits >>> 32).toUInt32 >>> 24).toUInt8]) := by
      unfold pushLE64; rw [pushLE32_eq_append, pushLE32_eq_append, ByteArray.append_assoc]
    have hop : readByte.run (mkReader (pushLE64 (pre.push 0x44) bits ++ suf) pre.size) =
        .ok (0x44, mkReader (pushLE64 (pre.push 0x44) bits ++ suf) (pre.push 0x44).size) := by
      rw [heq]; exact runOp 0x44 _
    rw [bind_ok hop]
    change (do let x ← readLE64; return Instr.f64Const x).run _ = _
    rw [bind_ok (readLE64_pushLE64 (pre.push 0x44) suf bits), pure_ok]
  | fcNoImm sub =>
    simp only [isWellFormedInstr, decide_eq_true_eq] at hwf
    simp only [encodeInstr]
    rw [readInstr_step_0xfc (runOpUleb pre suf 0xfc sub), bind_ok (readUleb_pushUleb (pre.push 0xfc) suf sub)]
    have hsub : sub = 0 ∨ sub = 1 ∨ sub = 2 ∨ sub = 3 ∨ sub = 4 ∨ sub = 5 ∨ sub = 6 ∨ sub = 7 := by omega
    rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | memoryInit a b =>
    simp only [encodeInstr]
    rw [readInstr_step_0xfc (runOpUleb3 pre suf 0xfc 8 a b), bind_ok (runUleb3 (pre.push 0xfc) suf 8 a b)]
    change (do let x ← readUleb; let y ← readUleb; return Instr.memoryInit x y).run _ = _
    rw [bind_ok (runUleb2 (pushUleb (pre.push 0xfc) 8) suf a b),
        bind_ok (readUleb_pushUleb (pushUleb (pushUleb (pre.push 0xfc) 8) a) suf b), pure_ok]
  | memoryCopy a b =>
    simp only [encodeInstr]
    rw [readInstr_step_0xfc (runOpUleb3 pre suf 0xfc 10 a b), bind_ok (runUleb3 (pre.push 0xfc) suf 10 a b)]
    change (do let x ← readUleb; let y ← readUleb; return Instr.memoryCopy x y).run _ = _
    rw [bind_ok (runUleb2 (pushUleb (pre.push 0xfc) 10) suf a b),
        bind_ok (readUleb_pushUleb (pushUleb (pushUleb (pre.push 0xfc) 10) a) suf b), pure_ok]
  | tableInit a b =>
    simp only [encodeInstr]
    rw [readInstr_step_0xfc (runOpUleb3 pre suf 0xfc 12 a b), bind_ok (runUleb3 (pre.push 0xfc) suf 12 a b)]
    change (do let x ← readUleb; let y ← readUleb; return Instr.tableInit x y).run _ = _
    rw [bind_ok (runUleb2 (pushUleb (pre.push 0xfc) 12) suf a b),
        bind_ok (readUleb_pushUleb (pushUleb (pushUleb (pre.push 0xfc) 12) a) suf b), pure_ok]
  | tableCopy a b =>
    simp only [encodeInstr]
    rw [readInstr_step_0xfc (runOpUleb3 pre suf 0xfc 14 a b), bind_ok (runUleb3 (pre.push 0xfc) suf 14 a b)]
    change (do let x ← readUleb; let y ← readUleb; return Instr.tableCopy x y).run _ = _
    rw [bind_ok (runUleb2 (pushUleb (pre.push 0xfc) 14) suf a b),
        bind_ok (readUleb_pushUleb (pushUleb (pushUleb (pre.push 0xfc) 14) a) suf b), pure_ok]
  | dataDrop a =>
    simp only [encodeInstr]
    rw [readInstr_step_0xfc (runOpUleb2 pre suf 0xfc 9 a), bind_ok (runUleb2 (pre.push 0xfc) suf 9 a)]
    change (do let x ← readUleb; return Instr.dataDrop x).run _ = _
    rw [bind_ok (readUleb_pushUleb (pushUleb (pre.push 0xfc) 9) suf a), pure_ok]
  | memoryFill a =>
    simp only [encodeInstr]
    rw [readInstr_step_0xfc (runOpUleb2 pre suf 0xfc 11 a), bind_ok (runUleb2 (pre.push 0xfc) suf 11 a)]
    change (do let x ← readUleb; return Instr.memoryFill x).run _ = _
    rw [bind_ok (readUleb_pushUleb (pushUleb (pre.push 0xfc) 11) suf a), pure_ok]
  | elemDrop a =>
    simp only [encodeInstr]
    rw [readInstr_step_0xfc (runOpUleb2 pre suf 0xfc 13 a), bind_ok (runUleb2 (pre.push 0xfc) suf 13 a)]
    change (do let x ← readUleb; return Instr.elemDrop x).run _ = _
    rw [bind_ok (readUleb_pushUleb (pushUleb (pre.push 0xfc) 13) suf a), pure_ok]
  | tableGrow a =>
    simp only [encodeInstr]
    rw [readInstr_step_0xfc (runOpUleb2 pre suf 0xfc 15 a), bind_ok (runUleb2 (pre.push 0xfc) suf 15 a)]
    change (do let x ← readUleb; return Instr.tableGrow x).run _ = _
    rw [bind_ok (readUleb_pushUleb (pushUleb (pre.push 0xfc) 15) suf a), pure_ok]
  | tableSize a =>
    simp only [encodeInstr]
    rw [readInstr_step_0xfc (runOpUleb2 pre suf 0xfc 16 a), bind_ok (runUleb2 (pre.push 0xfc) suf 16 a)]
    change (do let x ← readUleb; return Instr.tableSize x).run _ = _
    rw [bind_ok (readUleb_pushUleb (pushUleb (pre.push 0xfc) 16) suf a), pure_ok]
  | tableFill a =>
    simp only [encodeInstr]
    rw [readInstr_step_0xfc (runOpUleb2 pre suf 0xfc 17 a), bind_ok (runUleb2 (pre.push 0xfc) suf 17 a)]
    change (do let x ← readUleb; return Instr.tableFill x).run _ = _
    rw [bind_ok (readUleb_pushUleb (pushUleb (pre.push 0xfc) 17) suf a), pure_ok]
  | gcNoImm sub =>
    simp only [isWellFormedInstr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwf
    simp only [encodeInstr]
    rw [readInstr_step_0xfb (runOpUleb pre suf 0xfb sub), bind_ok (readUleb_pushUleb (pre.push 0xfb) suf sub)]
    have hsub : sub = 15 ∨ sub = 26 ∨ sub = 27 ∨ sub = 28 ∨ sub = 29 ∨ sub = 30 := by omega
    rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | gcTypeImm sub t =>
    simp only [isWellFormedInstr, Bool.or_eq_true, beq_iff_eq] at hwf
    simp only [encodeInstr]
    rw [readInstr_step_0xfb (runOpUleb2 pre suf 0xfb sub t), bind_ok (runUleb2 (pre.push 0xfb) suf sub t)]
    have hsub : sub = 0 ∨ sub = 1 ∨ sub = 6 ∨ sub = 7 ∨ sub = 11 ∨
                sub = 12 ∨ sub = 13 ∨ sub = 14 ∨ sub = 16 := by omega
    rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (
      change (do let x ← readUleb; return Instr.gcTypeImm _ x).run _ = _
      rw [bind_ok (readUleb_pushUleb (pushUleb (pre.push 0xfb) _) suf t), pure_ok])
  | gcTypeFieldImm sub t f =>
    simp only [isWellFormedInstr, Bool.or_eq_true, beq_iff_eq] at hwf
    simp only [encodeInstr]
    rw [readInstr_step_0xfb (runOpUleb3 pre suf 0xfb sub t f), bind_ok (runUleb3 (pre.push 0xfb) suf sub t f)]
    have hsub : sub = 2 ∨ sub = 3 ∨ sub = 4 ∨ sub = 5 ∨ sub = 8 ∨ sub = 17 := by omega
    rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (
      change (do let x ← readUleb; let y ← readUleb; return Instr.gcTypeFieldImm _ x y).run _ = _
      rw [bind_ok (runUleb2 (pushUleb (pre.push 0xfb) _) suf t f),
          bind_ok (readUleb_pushUleb (pushUleb (pushUleb (pre.push 0xfb) _) t) suf f), pure_ok])
  | gcTypeSegImm sub t s =>
    simp only [isWellFormedInstr, Bool.or_eq_true, beq_iff_eq] at hwf
    simp only [encodeInstr]
    rw [readInstr_step_0xfb (runOpUleb3 pre suf 0xfb sub t s), bind_ok (runUleb3 (pre.push 0xfb) suf sub t s)]
    have hsub : sub = 9 ∨ sub = 10 ∨ sub = 18 ∨ sub = 19 := by omega
    rcases hsub with rfl | rfl | rfl | rfl
    all_goals (
      change (do let x ← readUleb; let y ← readUleb; return Instr.gcTypeSegImm _ x y).run _ = _
      rw [bind_ok (runUleb2 (pushUleb (pre.push 0xfb) _) suf t s),
          bind_ok (readUleb_pushUleb (pushUleb (pushUleb (pre.push 0xfb) _) t) suf s), pure_ok])
  | gcHeapTypeImm sub ht =>
    simp only [isWellFormedInstr, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [encodeInstr]
    have heq : pushSleb (pushUleb (pre.push 0xfb) sub) ht = pre.push 0xfb ++ (encodeUleb sub ++ encodeSleb ht) := by
      simp only [pushUleb, pushSleb, ByteArray.append_assoc]
    have hop : readByte.run (mkReader (pushSleb (pushUleb (pre.push 0xfb) sub) ht ++ suf) pre.size) =
        .ok (0xfb, mkReader (pushSleb (pushUleb (pre.push 0xfb) sub) ht ++ suf) (pre.push 0xfb).size) := by
      rw [heq]; exact runOp 0xfb _
    have hu : readUleb.run (mkReader (pushSleb (pushUleb (pre.push 0xfb) sub) ht ++ suf) (pre.push 0xfb).size) =
        .ok (sub, mkReader (pushSleb (pushUleb (pre.push 0xfb) sub) ht ++ suf) (pushUleb (pre.push 0xfb) sub).size) :=
      runUleb1 (pre.push 0xfb) sub (encodeSleb ht)
    rw [readInstr_step_0xfb hop, bind_ok hu]
    have hsub : sub = 20 ∨ sub = 21 ∨ sub = 22 ∨ sub = 23 := by omega
    rcases hsub with rfl | rfl | rfl | rfl
    all_goals (
      change (do let x ← readSleb; return Instr.gcHeapTypeImm _ x).run _ = _
      rw [bind_ok (readSleb_pushSleb (pushUleb (pre.push 0xfb) _) suf ht), pure_ok])
  | gcBrOnCast sub flags lbl ht1 ht2 =>
    simp only [isWellFormedInstr, Bool.or_eq_true, beq_iff_eq] at hwf
    simp only [encodeInstr]
    let b0 := pushUleb (pre.push 0xfb) sub
    let b1 := b0.push flags
    let b2 := pushUleb b1 lbl
    let b3 := pushSleb b2 ht1
    let b4 := pushSleb b3 ht2
    have hfull : b4 = pre.push 0xfb ++ (encodeUleb sub ++ ByteArray.mk #[flags] ++ encodeUleb lbl ++ encodeSleb ht1 ++ encodeSleb ht2) := by
      simp only [b4, b3, b2, b1, b0, pushUleb, pushSleb, byteArray_push_eq_append, ByteArray.append_assoc]
    have hs1 : b4 = b0 ++ (ByteArray.mk #[flags] ++ encodeUleb lbl ++ encodeSleb ht1 ++ encodeSleb ht2) := by
      simp only [b4, b3, b2, b1, b0, pushUleb, pushSleb, byteArray_push_eq_append, ByteArray.append_assoc]
    have hs2 : b4 = b1 ++ (encodeUleb lbl ++ encodeSleb ht1 ++ encodeSleb ht2) := by
      simp only [b4, b3, b2, b1, pushUleb, pushSleb, ByteArray.append_assoc]
    have hs3 : b4 = b2 ++ (encodeSleb ht1 ++ encodeSleb ht2) := by
      simp only [b4, b3, pushSleb, ByteArray.append_assoc]
    have hop : readByte.run (mkReader (b4 ++ suf) pre.size) = .ok (0xfb, mkReader (b4 ++ suf) (pre.push 0xfb).size) := by
      rw [hfull]; exact runOp 0xfb _
    have hsub : readUleb.run (mkReader (b4 ++ suf) (pre.push 0xfb).size) = .ok (sub, mkReader (b4 ++ suf) b0.size) := by
      rw [hs1]; exact runUleb1 (pre.push 0xfb) sub _
    have hfl : readByte.run (mkReader (b4 ++ suf) b0.size) = .ok (flags, mkReader (b4 ++ suf) b1.size) := by
      rw [hs2, ByteArray.size_push, ByteArray.append_assoc]; exact readByte_push b0 _ flags
    have hlbl : readUleb.run (mkReader (b4 ++ suf) b1.size) = .ok (lbl, mkReader (b4 ++ suf) b2.size) := by
      rw [hs3]; exact runUleb1 b1 lbl (encodeSleb ht1 ++ encodeSleb ht2)
    have hht1 : readSleb.run (mkReader (b4 ++ suf) b2.size) = .ok (ht1, mkReader (b4 ++ suf) b3.size) := by
      exact runSleb1 b2 ht1 (encodeSleb ht2)
    change readInstr.run (mkReader (b4 ++ suf) pre.size) = .ok (_, mkReader (b4 ++ suf) b4.size)
    rw [readInstr_step_0xfb_cast hop hsub hwf, bind_ok hfl, bind_ok hlbl, bind_ok hht1,
        bind_ok (readSleb_pushSleb b3 suf ht2), pure_ok]
  | simdNoImm sub =>
    simp only [isWellFormedInstr, Bool.not_eq_true'] at hwf
    simp only [encodeInstr]
    rw [readInstr_step_0xfd (runOpUleb pre suf 0xfd sub)]
    rw [bind_ok (readUleb_pushUleb (pre.push 0xfd) suf sub)]
    have h1 : (decide (sub ≤ 11) || (sub == 92) || (sub == 93)) = false := by
      cases h : (decide (sub ≤ 11) || (sub == 92) || (sub == 93)) <;> simp_all
    have h2 : ((sub == 12) || (sub == 13)) = false := by
      cases h : ((sub == 12) || (sub == 13)) <;> simp_all
    have h3 : (decide (sub ≥ 21) && decide (sub ≤ 34)) = false := by
      cases h : (decide (sub ≥ 21) && decide (sub ≤ 34)) <;> simp_all
    have h4 : (decide (sub ≥ 84) && decide (sub ≤ 91)) = false := by
      cases h : (decide (sub ≥ 84) && decide (sub ≤ 91)) <;> simp_all
    simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
    rfl
  | simdMem sub ma =>
    simp only [isWellFormedInstr, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨hsub, ha⟩
    simp only [encodeInstr]
    rcases pushMemArg_ext ma (pushUleb (pre.push 0xfd) sub) with ⟨ext, hext⟩
    have heq : pushMemArg (pushUleb (pre.push 0xfd) sub) ma = pre.push 0xfd ++ (encodeUleb sub ++ ext) := by
      rw [hext]; simp only [pushUleb, ByteArray.append_assoc]
    have hop : readByte.run (mkReader (pushMemArg (pushUleb (pre.push 0xfd) sub) ma ++ suf) pre.size) =
        .ok (0xfd, mkReader (pushMemArg (pushUleb (pre.push 0xfd) sub) ma ++ suf) (pre.push 0xfd).size) := by
      rw [heq]; exact runOp 0xfd _
    have hu : readUleb.run (mkReader (pushMemArg (pushUleb (pre.push 0xfd) sub) ma ++ suf) (pre.push 0xfd).size) =
        .ok (sub, mkReader (pushMemArg (pushUleb (pre.push 0xfd) sub) ma ++ suf) (pushUleb (pre.push 0xfd) sub).size) := by
      rw [hext]; exact runUleb1 (pre.push 0xfd) sub ext
    rw [readInstr_step_0xfd hop, bind_ok hu]
    simp only [hsub, ↓reduceIte]
    rw [bind_ok (readMemArg_pushMemArg (pushUleb (pre.push 0xfd) sub) suf ma ha)]
    rfl
  | simdBytes16 sub bs =>
    simp only [isWellFormedInstr, Bool.and_eq_true, beq_iff_eq] at hwf
    rcases hwf with ⟨hsub, hsz16⟩
    simp only [encodeInstr]
    have heq : pushUleb (pre.push 0xfd) sub ++ bs = pre.push 0xfd ++ (encodeUleb sub ++ bs) := by
      simp only [pushUleb, ByteArray.append_assoc]
    have hop : readByte.run (mkReader ((pushUleb (pre.push 0xfd) sub ++ bs) ++ suf) pre.size) =
        .ok (0xfd, mkReader ((pushUleb (pre.push 0xfd) sub ++ bs) ++ suf) (pre.push 0xfd).size) := by
      rw [heq]; exact runOp 0xfd _
    rw [readInstr_step_0xfd hop, bind_ok (runUleb1 (pre.push 0xfd) sub bs)]
    have hnot1 : (decide (sub ≤ 11) || (sub == 92) || (sub == 93)) = false := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hsub; rcases hsub with rfl | rfl <;> decide
    simp only [hnot1, Bool.false_eq_true, ↓reduceIte, hsub]
    have hrb : (readBytes 16).run (mkReader ((pushUleb (pre.push 0xfd) sub ++ bs) ++ suf) (pushUleb (pre.push 0xfd) sub).size) =
        .ok (bs, mkReader ((pushUleb (pre.push 0xfd) sub ++ bs) ++ suf) ((pushUleb (pre.push 0xfd) sub).size + 16)) := by
      rw [← hsz16]; exact readBytes_append (pushUleb (pre.push 0xfd) sub) bs suf
    rw [bind_ok hrb, pure_ok]
    simp [ByteArray.size_append, hsz16]
  | simdLane sub lane =>
    simp only [isWellFormedInstr, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨hlo, hhi⟩
    simp only [encodeInstr]
    let b0 := pushUleb (pre.push 0xfd) sub
    have heq : b0.push lane = pre.push 0xfd ++ (encodeUleb sub ++ ByteArray.mk #[lane]) := by
      simp only [b0, pushUleb, byteArray_push_eq_append, ByteArray.append_assoc]
    have hop : readByte.run (mkReader (b0.push lane ++ suf) pre.size) =
        .ok (0xfd, mkReader (b0.push lane ++ suf) (pre.push 0xfd).size) := by
      rw [heq]; exact runOp 0xfd _
    have hu : readUleb.run (mkReader (b0.push lane ++ suf) (pre.push 0xfd).size) =
        .ok (sub, mkReader (b0.push lane ++ suf) b0.size) := by
      rw [byteArray_push_eq_append]; exact runUleb1 (pre.push 0xfd) sub (ByteArray.mk #[lane])
    rw [readInstr_step_0xfd hop, bind_ok hu]
    have hnot1 : (decide (sub ≤ 11) || (sub == 92) || (sub == 93)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
    have hnot2 : ((sub == 12) || (sub == 13)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
    have hyes3 : (decide (sub ≥ 21) && decide (sub ≤ 34)) = true := by
      simp [hlo, hhi]
    simp only [hnot1, hnot2, hyes3, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok (readByte_push b0 suf lane), pure_ok, ByteArray.size_push]
  | simdMemLane sub ma lane =>
    simp only [isWellFormedInstr, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨hlo, hhi⟩, ha⟩
    simp only [encodeInstr]
    let b0 := pushUleb (pre.push 0xfd) sub
    let b1 := pushMemArg b0 ma
    rcases pushMemArg_ext ma b0 with ⟨ext, hext⟩
    have heq : b1.push lane = pre.push 0xfd ++ (encodeUleb sub ++ ext ++ ByteArray.mk #[lane]) := by
      simp only [b1, hext, b0, pushUleb, byteArray_push_eq_append, ByteArray.append_assoc]
    have hs1 : b1.push lane = b0 ++ (ext ++ ByteArray.mk #[lane]) := by
      simp only [b1, hext, byteArray_push_eq_append, ByteArray.append_assoc]
    have hop : readByte.run (mkReader (b1.push lane ++ suf) pre.size) =
        .ok (0xfd, mkReader (b1.push lane ++ suf) (pre.push 0xfd).size) := by
      rw [heq]; exact runOp 0xfd _
    have hu : readUleb.run (mkReader (b1.push lane ++ suf) (pre.push 0xfd).size) =
        .ok (sub, mkReader (b1.push lane ++ suf) b0.size) := by
      rw [hs1]; exact runUleb1 (pre.push 0xfd) sub (ext ++ ByteArray.mk #[lane])
    rw [readInstr_step_0xfd hop, bind_ok hu]
    have hnot1 : (decide (sub ≤ 11) || (sub == 92) || (sub == 93)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
    have hnot2 : ((sub == 12) || (sub == 13)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
    have hnot3 : (decide (sub ≥ 21) && decide (sub ≤ 34)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hyes4 : (decide (sub ≥ 84) && decide (sub ≤ 91)) = true := by
      simp [hlo, hhi]
    simp only [hnot1, hnot2, hnot3, hyes4, Bool.false_eq_true, ↓reduceIte]
    have hma : readMemArg.run (mkReader (b1.push lane ++ suf) b0.size) =
        .ok (ma, mkReader (b1.push lane ++ suf) b1.size) := by
      rw [byteArray_push_eq_append, ByteArray.append_assoc]
      exact readMemArg_pushMemArg b0 (ByteArray.mk #[lane] ++ suf) ma ha
    rw [bind_ok hma, bind_ok (readByte_push b1 suf lane), pure_ok, ByteArray.size_push]
  | atomicFence =>
    simp only [encodeInstr]
    have henc3 : encodeUleb 3 = ByteArray.mk #[0x03] := by
      unfold encodeUleb encodeUlebList; rfl
    have heq : (((pre.push 0xfe).push 0x03).push 0x00) = pre.push 0xfe ++ (ByteArray.mk #[0x03] ++ ByteArray.mk #[0x00]) := by
      simp only [byteArray_push_eq_append, ByteArray.append_assoc]
    have hs1 : (((pre.push 0xfe).push 0x03).push 0x00) = pushUleb (pre.push 0xfe) 3 ++ ByteArray.mk #[0x00] := by
      simp only [pushUleb, henc3, byteArray_push_eq_append, ByteArray.append_assoc]
    have hop : readByte.run (mkReader ((((pre.push 0xfe).push 0x03).push 0x00) ++ suf) pre.size) =
        .ok (0xfe, mkReader ((((pre.push 0xfe).push 0x03).push 0x00) ++ suf) (pre.push 0xfe).size) := by
      rw [heq]; exact runOp 0xfe _
    have hu : readUleb.run (mkReader ((((pre.push 0xfe).push 0x03).push 0x00) ++ suf) (pre.push 0xfe).size) =
        .ok (3, mkReader ((((pre.push 0xfe).push 0x03).push 0x00) ++ suf) ((pre.push 0xfe).push 0x03).size) := by
      have hsz : (pushUleb (pre.push 0xfe) 3).size = ((pre.push 0xfe).push 0x03).size := by
        simp [pushUleb, henc3, ByteArray.size_append, ByteArray.size_push]; rfl
      rw [← hsz, hs1]; exact runUleb1 (pre.push 0xfe) 3 (ByteArray.mk #[0x00])
    rw [readInstr_step_0xfe hop, bind_ok hu]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [bind_ok (readByte_push ((pre.push 0xfe).push 0x03) suf 0x00), pure_ok]
    simp [ByteArray.size_push]
  | atomicMem sub ma =>
    simp only [isWellFormedInstr, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hwf
    rcases hwf with ⟨hsubNe, ha⟩
    simp only [encodeInstr]
    rcases pushMemArg_ext ma (pushUleb (pre.push 0xfe) sub) with ⟨ext, hext⟩
    have heq : pushMemArg (pushUleb (pre.push 0xfe) sub) ma = pre.push 0xfe ++ (encodeUleb sub ++ ext) := by
      rw [hext]; simp only [pushUleb, ByteArray.append_assoc]
    have hop : readByte.run (mkReader (pushMemArg (pushUleb (pre.push 0xfe) sub) ma ++ suf) pre.size) =
        .ok (0xfe, mkReader (pushMemArg (pushUleb (pre.push 0xfe) sub) ma ++ suf) (pre.push 0xfe).size) := by
      rw [heq]; exact runOp 0xfe _
    have hu : readUleb.run (mkReader (pushMemArg (pushUleb (pre.push 0xfe) sub) ma ++ suf) (pre.push 0xfe).size) =
        .ok (sub, mkReader (pushMemArg (pushUleb (pre.push 0xfe) sub) ma ++ suf) (pushUleb (pre.push 0xfe) sub).size) := by
      rw [hext]; exact runUleb1 (pre.push 0xfe) sub ext
    rw [readInstr_step_0xfe hop, bind_ok hu]
    have hne : (sub == 0x03) = false := beq_false_of_ne hsubNe
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok (readMemArg_pushMemArg (pushUleb (pre.push 0xfe) sub) suf ma ha)]
    rfl
  | simple _ | brTable _ _ | tryTable _ _ | selectT _ =>
    simp [isWellFormedInstr] at hwf

-- ============================================================================
-- Theorem 50b: Production `readString` / `pushString` Exact UTF-8 Byte Framing
-- ============================================================================

/-- **Theorem 50b (Production Wasm UTF-8 String Framing Soundness)**:
Directly proves that `pushString` frames every `s : String` using its exact UTF-8 byte count
`s.toUTF8.size` (never character count `s.length`, directly eliminating the upstream Emscripten
`tools/wasm-sourcemap.py:163` non-ASCII URL length bug!), and `readString` reads the exact UTF-8
byte slice `s.toUTF8` and advances the cursor to `(pushString pre s).size`. -/
theorem readString_pushString (pre suf : ByteArray) (s : String) :
    readString.run (mkReader (pushString pre s ++ suf) pre.size) =
      .ok (String.fromUTF8Lossy s.toUTF8, mkReader (pushString pre s ++ suf) (pushString pre s).size) := by
  unfold pushString readString
  have hlen : readUleb.run (mkReader (pushUleb pre s.toUTF8.size ++ s.toUTF8 ++ suf) pre.size) =
      .ok (s.toUTF8.size, mkReader (pushUleb pre s.toUTF8.size ++ s.toUTF8 ++ suf)
        (pushUleb pre s.toUTF8.size).size) := by
    rw [ByteArray.append_assoc]
    exact readUleb_pushUleb pre (s.toUTF8 ++ suf) s.toUTF8.size
  rw [bind_ok hlen]
  rw [bind_ok (readBytes_append (pushUleb pre s.toUTF8.size) s.toUTF8 suf), pure_ok]
  rw [ByteArray.size_append]

-- ============================================================================
-- Theorem 50c / 50d: Production `Wasm.evalConstExpr` Extended-Const Soundness
-- ============================================================================

/-- **Theorem 50c (`Wasm.evalConstExpr` Exact MVP + Extended-Const Semantics, upstream `#28658` / `#28644`)**:
Directly proves over production `Wasm.evalConstExpr` that for ALL `a b : Int` and ALL global indices `g : Nat`:
1. Single `i32.const`, `i64.const`, and `global.get g` evaluate to exact unsigned 32-bit, 64-bit, and `0`.
2. Extended-const `i32.add` (`0x6a`), `i32.sub` (`0x6b`), `i32.mul` (`0x6c`) compute exact 32-bit
   two's-complement wrapping arithmetic (`UInt32`).
3. Extended-const `i64.add` (`0x7c`), `i64.sub` (`0x7d`), `i64.mul` (`0x7e`) compute exact 64-bit
   two's-complement wrapping arithmetic (`UInt64`).
4. Nested PIC relocation expressions `(global.get g + a) + b` evaluate identically to `a + b`
   for BOTH Wasm32 (`i32.add`) and Wasm64 (`i64.add`)! -/
theorem evalConstExpr_extended_const_sound (a b : Int) (g : Nat) :
    evalConstExpr #[.i32Const a, .simple 0x0b] = some (Int.ofNat (UInt32.ofInt a).toNat) ∧
    evalConstExpr #[.i64Const a, .simple 0x0b] = some (Int.ofNat (UInt64.ofInt a).toNat) ∧
    evalConstExpr #[.globalGet g, .simple 0x0b] = some 0 ∧
    evalConstExpr #[.i32Const a, .i32Const b, .simple 0x6a, .simple 0x0b] =
      some (Int.ofNat (UInt32.ofInt a + UInt32.ofInt b).toNat) ∧
    evalConstExpr #[.i32Const a, .i32Const b, .simple 0x6b, .simple 0x0b] =
      some (Int.ofNat (UInt32.ofInt a - UInt32.ofInt b).toNat) ∧
    evalConstExpr #[.i32Const a, .i32Const b, .simple 0x6c, .simple 0x0b] =
      some (Int.ofNat (UInt32.ofInt a * UInt32.ofInt b).toNat) ∧
    evalConstExpr #[.i64Const a, .i64Const b, .simple 0x7c, .simple 0x0b] =
      some (Int.ofNat (UInt64.ofInt a + UInt64.ofInt b).toNat) ∧
    evalConstExpr #[.i64Const a, .i64Const b, .simple 0x7d, .simple 0x0b] =
      some (Int.ofNat (UInt64.ofInt a - UInt64.ofInt b).toNat) ∧
    evalConstExpr #[.i64Const a, .i64Const b, .simple 0x7e, .simple 0x0b] =
      some (Int.ofNat (UInt64.ofInt a * UInt64.ofInt b).toNat) ∧
    evalConstExpr #[.globalGet g, .i32Const a, .simple 0x6a, .i32Const b, .simple 0x6a, .simple 0x0b] =
      some (Int.ofNat ((0 + UInt32.ofInt a) + UInt32.ofInt b).toNat) ∧
    evalConstExpr #[.globalGet g, .i64Const a, .simple 0x7c, .i64Const b, .simple 0x7c, .simple 0x0b] =
      some (Int.ofNat ((0 + UInt64.ofInt a) + UInt64.ofInt b).toNat) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem 50d (`Wasm.evalConstExpr` Fail-Closed on Type Mismatch, Underflow, or Residual Stack)**:
For ALL `a b : Int`, `evalConstExpr` fails closed (`none`) on cross-width `i32`/`i64` arithmetic,
stack underflow, extra unconsumed operands at `end`, or missing `end` terminator! -/
theorem evalConstExpr_fail_closed (a b : Int) :
    evalConstExpr #[.i32Const a, .i64Const b, .simple 0x6a, .simple 0x0b] = none ∧
    evalConstExpr #[.i64Const a, .i32Const b, .simple 0x7c, .simple 0x0b] = none ∧
    evalConstExpr #[.simple 0x6a, .simple 0x0b] = none ∧
    evalConstExpr #[.i32Const a, .i32Const b, .simple 0x0b] = none ∧
    evalConstExpr #[.i32Const a] = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

end LeanEmscripten.Proofs

