import LeanEmscripten.AbiFingerprint
import LeanEmscripten.Cmdline
import LeanEmscripten.Driver.Emcc
import LeanEmscripten.SystemLibs
import LeanEmscripten.Tools.Binutils

namespace LeanEmscripten.Proofs

/-!
# Phase 2 Machine-Checked Proofs: Driver Typestates, Universal ABI Injectivity & CLI (`DA-1`..`DA-8`)

Every theorem is proved directly over total production Lean functions (`0 sorry`, `0 admit`,
`0 native_decide`, standard Lean kernel axioms `{propext, Classical.choice, Quot.sound}` only):

- **DA-1 (`abiFingerprint_cacheKey_injective`)**: `a.toCacheKey = b.toCacheKey → a = b`
- **DA-2 (`abiFlags_ne_implies_cacheKey_ne`)**: differing `AbiFingerprint.toClangFlags` ⇒ distinct `toCacheKey`
- **DA-3 (`portAbiKey_cachePath_injective`)**: `(toLibDirRelative, toArchiveSuffix)` is injective over all 7 `PortAbiKey` ABI fields (`#50`, `#51`)
- **DA-4 (`classifyClangOrLinkerFlag_twoArg_atomic`)**: every 2-arg flag in `clangTwoArgFlags` atomically consumes 2 tokens (`#52`, `#54`)
- **DA-5 (`wlLibraryPathEq_no_pending`)**: `-Wl,--library-path=<dir>` leaves `pending = .none` and `hasRealInput = false` (`#10`)
- **DA-6 (`targetAlias_wasm64_sets_memory64`, `sharedFlag_defaults_sideModule`)**: `--target=wasm64*` → `MEMORY64=1` and `-shared` → `SIDE_MODULE=1` (`#52`, `#54`)
- **DA-7 (`libembind_no_rtti_contains_flags`)**: `USE_RTTI = false` guarantees `-fno-rtti` and `-DEMSCRIPTEN_HAS_UNBOUND_TYPE_NAMES=0` (`#50`)
- **DA-8 (`libstandalonewasm_defines_complete`)**: `libstandalonewasmExtraCflags` always carries `-DEMSCRIPTEN_STANDALONE_WASM` and exact conditional defines (`#50`)
-/

/-! ### Helper lemmas for delimited string list injectivity -/

private theorem boolTag_inj {a b : Bool} (h : boolTag a = boolTag b) : a = b := by
  cases a <;> cases b <;> simp [boolTag] at h ⊢

private theorem threadMode_tag_inj {a b : ThreadMode} (h : a.tag = b.tag) : a = b := by
  cases a <;> cases b <;> simp [ThreadMode.tag] at h ⊢

private theorem ehMode_tag_inj {a b : EhMode} (h : a.tag = b.tag) : a = b := by
  cases a <;> cases b <;> simp [EhMode.tag] at h ⊢

private theorem longjmpMode_tag_inj {a b : LongjmpMode} (h : a.tag = b.tag) : a = b := by
  cases a <;> cases b <;> simp [LongjmpMode.tag] at h ⊢

private theorem ltoMode_tag_inj {a b : LtoMode} (h : a.tag = b.tag) : a = b := by
  cases a <;> cases b <;> simp [LtoMode.tag] at h ⊢

private theorem mallocVariant_tag_inj {a b : MallocVariant} (h : a.tag = b.tag) : a = b := by
  cases a <;> cases b <;> simp [MallocVariant.tag] at h ⊢

private theorem append_delim_prefix_inj {d : Char} {a1 a2 b1 b2 : List Char}
    (ha1 : d ∉ a1) (ha2 : d ∉ a2)
    (heq : a1 ++ d :: b1 = a2 ++ d :: b2) : a1 = a2 ∧ b1 = b2 := by
  induction a1 generalizing a2 with
  | nil =>
    cases a2 with
    | nil =>
      simp at heq
      exact ⟨rfl, heq⟩
    | cons c cs =>
      simp at heq
      rcases heq with ⟨rfl, _⟩
      exact absurd (List.mem_cons_self ..) ha2
  | cons c1 cs1 ih =>
    cases a2 with
    | nil =>
      simp at heq
      rcases heq with ⟨rfl, _⟩
      exact absurd (List.mem_cons_self ..) ha1
    | cons c2 cs2 =>
      simp at heq
      rcases heq with ⟨rfl, hrest⟩
      have hcs1 : d ∉ cs1 := fun hm => ha1 (List.mem_cons_of_mem _ hm)
      have hcs2 : d ∉ cs2 := fun hm => ha2 (List.mem_cons_of_mem _ hm)
      have ⟨h1, h2⟩ := ih hcs1 hcs2 hrest
      exact ⟨by rw [h1], h2⟩

private theorem string_append_delim_inj {d : Char} {s1 s2 r1 r2 : String}
    (hs1 : d ∉ s1.toList) (hs2 : d ∉ s2.toList)
    (heq : s1 ++ String.singleton d ++ r1 = s2 ++ String.singleton d ++ r2) : s1 = s2 ∧ r1 = r2 := by
  have hl : (s1 ++ String.singleton d ++ r1).toList = (s2 ++ String.singleton d ++ r2).toList :=
    congrArg String.toList heq
  simp only [String.toList_append, List.append_assoc, String.toList_singleton, List.singleton_append] at hl
  have ⟨h1, h2⟩ := append_delim_prefix_inj hs1 hs2 hl
  exact ⟨String.toList_inj.mp h1, String.toList_inj.mp h2⟩

private theorem intercalate_char_inj (d : Char) : ∀ {xs ys : List String},
    (∀ s ∈ xs, d ∉ s.toList) →
    (∀ s ∈ ys, d ∉ s.toList) →
    (∀ s ∈ xs, s ≠ "") →
    (∀ s ∈ ys, s ≠ "") →
    (String.singleton d).intercalate xs = (String.singleton d).intercalate ys →
    xs = ys
  | [], [], _, _, _, _, _ => rfl
  | [], [y], _, _, _, hny, h => by
    rw [String.intercalate_nil, String.intercalate_singleton] at h
    exact absurd h.symm (hny y (List.mem_cons_self ..))
  | [], y :: y' :: ys, _, _, _, _, h => by
    rw [String.intercalate_nil, String.intercalate_cons_cons] at h
    have hl := congrArg String.toList h
    simp [String.toList_append, String.toList_singleton] at hl
  | [x], [], _, _, hnx, _, h => by
    rw [String.intercalate_singleton, String.intercalate_nil] at h
    exact absurd h (hnx x (List.mem_cons_self ..))
  | x :: x' :: xs, [], _, _, _, _, h => by
    rw [String.intercalate_cons_cons, String.intercalate_nil] at h
    have hl := congrArg String.toList h
    simp [String.toList_append, String.toList_singleton] at hl
  | [x], [y], _, _, _, _, h => by
    rw [String.intercalate_singleton, String.intercalate_singleton] at h
    exact congrArg (fun z => [z]) h
  | [x], y :: y' :: ys, hdx, _, _, _, h => by
    rw [String.intercalate_singleton, String.intercalate_cons_cons] at h
    have hx : d ∉ x.toList := hdx x (List.mem_cons_self ..)
    have hl := congrArg String.toList h
    simp only [String.toList_append, String.toList_singleton] at hl
    have hmem : d ∈ x.toList := by
      rw [hl]
      simp
    exact absurd hmem hx
  | x :: x' :: xs, [y], _, hdy, _, _, h => by
    rw [String.intercalate_cons_cons, String.intercalate_singleton] at h
    have hy : d ∉ y.toList := hdy y (List.mem_cons_self ..)
    have hl := congrArg String.toList h
    simp only [String.toList_append, String.toList_singleton] at hl
    have hmem : d ∈ y.toList := by
      rw [← hl]
      simp
    exact absurd hmem hy
  | x :: x' :: xs, y :: y' :: ys, hdx, hdy, hnx, hny, h => by
    rw [String.intercalate_cons_cons, String.intercalate_cons_cons] at h
    have hx : d ∉ x.toList := hdx x (List.mem_cons_self ..)
    have hy : d ∉ y.toList := hdy y (List.mem_cons_self ..)
    have ⟨hxy, hrest⟩ := string_append_delim_inj hx hy h
    have hdx' : ∀ s ∈ (x' :: xs), d ∉ s.toList := fun s hs => hdx s (List.mem_cons_of_mem _ hs)
    have hdy' : ∀ s ∈ (y' :: ys), d ∉ s.toList := fun s hs => hdy s (List.mem_cons_of_mem _ hs)
    have hnx' : ∀ s ∈ (x' :: xs), s ≠ "" := fun s hs => hnx s (List.mem_cons_of_mem _ hs)
    have hny' : ∀ s ∈ (y' :: ys), s ≠ "" := fun s hs => hny s (List.mem_cons_of_mem _ hs)
    have htail := intercalate_char_inj d hdx' hdy' hnx' hny' hrest
    rw [hxy, htail]

private theorem boolTag_props (b : Bool) : '/' ∉ (boolTag b).toList ∧ boolTag b ≠ "" := by
  cases b <;> decide

private theorem threadMode_props (m : ThreadMode) : '/' ∉ m.tag.toList ∧ m.tag ≠ "" := by
  cases m <;> decide

private theorem ehMode_props (m : EhMode) : '/' ∉ m.tag.toList ∧ m.tag ≠ "" := by
  cases m <;> decide

private theorem longjmpMode_props (m : LongjmpMode) : '/' ∉ m.tag.toList ∧ m.tag ≠ "" := by
  cases m <;> decide

private theorem ltoMode_props (m : LtoMode) : '/' ∉ m.tag.toList ∧ m.tag ≠ "" := by
  cases m <;> decide

private theorem mallocVariant_props (m : MallocVariant) : '/' ∉ m.tag.toList ∧ m.tag ≠ "" := by
  cases m <;> decide

private theorem abiFingerprint_fields_props (fp : AbiFingerprint) :
    (∀ s ∈ fp.toCacheKeyFields, '/' ∉ s.toList) ∧ (∀ s ∈ fp.toCacheKeyFields, s ≠ "") := by
  constructor
  · intro s hs
    simp only [AbiFingerprint.toCacheKeyFields, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (boolTag_props _).1
    · exact (threadMode_props _).1
    · exact (ehMode_props _).1
    · exact (longjmpMode_props _).1
    · exact (ltoMode_props _).1
    · exact (boolTag_props _).1
    · exact (boolTag_props _).1
    · exact (boolTag_props _).1
    · exact (boolTag_props _).1
    · exact (boolTag_props _).1
    · exact (boolTag_props _).1
    · exact (mallocVariant_props _).1
  · intro s hs
    simp only [AbiFingerprint.toCacheKeyFields, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (boolTag_props _).2
    · exact (threadMode_props _).2
    · exact (ehMode_props _).2
    · exact (longjmpMode_props _).2
    · exact (ltoMode_props _).2
    · exact (boolTag_props _).2
    · exact (boolTag_props _).2
    · exact (boolTag_props _).2
    · exact (boolTag_props _).2
    · exact (boolTag_props _).2
    · exact (boolTag_props _).2
    · exact (mallocVariant_props _).2

/-- **Theorem DA-1 (`AbiFingerprint` Cache Key Injectivity)**:
Every field of `AbiFingerprint` is losslessly encoded in `AbiFingerprint.toCacheKey`:
two fingerprints with identical cache keys are necessarily equal (`#50`, `#51`). -/
theorem abiFingerprint_cacheKey_injective (a b : AbiFingerprint)
    (h : a.toCacheKey = b.toCacheKey) : a = b := by
  unfold AbiFingerprint.toCacheKey at h
  have hslash : "/" = String.singleton '/' := rfl
  rw [hslash] at h
  have hfields : a.toCacheKeyFields = b.toCacheKeyFields :=
    intercalate_char_inj '/'
      (abiFingerprint_fields_props a).1
      (abiFingerprint_fields_props b).1
      (abiFingerprint_fields_props a).2
      (abiFingerprint_fields_props b).2
      h
  cases a; cases b
  simp only [AbiFingerprint.toCacheKeyFields, List.cons.injEq, and_true] at hfields
  rcases hfields with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have e1 := boolTag_inj h1
  have e2 := threadMode_tag_inj h2
  have e3 := ehMode_tag_inj h3
  have e4 := longjmpMode_tag_inj h4
  have e5 := ltoMode_tag_inj h5
  have e6 := boolTag_inj h6
  have e7 := boolTag_inj h7
  have e8 := boolTag_inj h8
  have e9 := boolTag_inj h9
  have e10 := boolTag_inj h10
  have e11 := boolTag_inj h11
  have e12 := mallocVariant_tag_inj h12
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  rfl

/-- **Theorem DA-2 (Universal ABI Cache-Collision Impossibility)**:
If two `AbiFingerprint`s produce different Clang ABI flags (`toClangFlags`), they
MUST produce distinct cache keys (`toCacheKey`). -/
theorem abiFlags_ne_implies_cacheKey_ne (a b : AbiFingerprint)
    (h : a.toClangFlags ≠ b.toClangFlags) : a.toCacheKey ≠ b.toCacheKey := by
  intro heq
  exact h (congrArg AbiFingerprint.toClangFlags (abiFingerprint_cacheKey_injective a b heq))

private theorem portAbiKey_libDir_inj_aux (m1 m2 : Bool) (l1 l2 : LtoMode) (p1 p2 : Bool)
    (h : ({ memory64 := m1, lto := l1, pic := p1 : PortAbiKey }).toLibDirRelative =
         ({ memory64 := m2, lto := l2, pic := p2 : PortAbiKey }).toLibDirRelative) :
    m1 = m2 ∧ l1 = l2 ∧ p1 = p2 := by
  cases m1 <;> cases m2 <;> cases l1 <;> cases l2 <;> cases p1 <;> cases p2
  all_goals first | exact ⟨rfl, rfl, rfl⟩ | exact absurd h (by decide)

private theorem portAbiKey_libDir_inj (a b : PortAbiKey)
    (h : a.toLibDirRelative = b.toLibDirRelative) :
    a.memory64 = b.memory64 ∧ a.lto = b.lto ∧ a.pic = b.pic := by
  cases a; cases b
  exact portAbiKey_libDir_inj_aux _ _ _ _ _ _ h

private def portArchiveParts (t : ThreadMode) (e : EhMode) (j : LongjmpMode) (r : Bool) : List String :=
  (match t with | .single => [] | .wasmWorkers => ["ww"] | .pthreads => ["mt"]) ++
  (match e with | .none => [] | .emscripten => ["emeh"] | .wasmLegacy => ["legeh"] | .wasmExnref => ["exneh"]) ++
  (match j with | .emscripten => [] | .none => ["nosjlj"] | .wasmLegacy => ["legacysjlj"] | .wasmExnref => ["wasmsjlj"]) ++
  (if r then [] else ["nortti"])

private theorem portArchiveParts_props (t : ThreadMode) (e : EhMode) (j : LongjmpMode) (r : Bool) :
    (∀ s ∈ portArchiveParts t e j r, '-' ∉ s.toList) ∧
    (∀ s ∈ portArchiveParts t e j r, s ≠ "") := by
  have hsub : ∀ s ∈ portArchiveParts t e j r,
      s ∈ ["ww", "mt", "emeh", "legeh", "exneh", "nosjlj", "legacysjlj", "wasmsjlj", "nortti"] := by
    intro s hs
    unfold portArchiveParts at hs
    simp only [List.mem_append] at hs
    rcases hs with ((ht | he) | hj) | hr
    · cases t <;> simp at ht <;> subst ht <;> decide
    · cases e <;> simp at he <;> subst he <;> decide
    · cases j <;> simp at hj <;> subst hj <;> decide
    · cases r <;> simp at hr <;> subst hr <;> decide
  have hall : ∀ s ∈ ["ww", "mt", "emeh", "legeh", "exneh", "nosjlj", "legacysjlj", "wasmsjlj", "nortti"],
      '-' ∉ s.toList ∧ s ≠ "" := by
    decide
  exact ⟨fun s hs => (hall s (hsub s hs)).1, fun s hs => (hall s (hsub s hs)).2⟩

private theorem mem_portParts_thread (s : String) (t : ThreadMode) (e : EhMode) (j : LongjmpMode) (r : Bool)
    (hs : s ∈ ["ww", "mt"]) :
    s ∈ portArchiveParts t e j r ↔
      s ∈ (match t with | .single => [] | .wasmWorkers => ["ww"] | .pthreads => ["mt"]) := by
  unfold portArchiveParts
  simp only [List.mem_append]
  have hne : s ∉ (match e with | .none => [] | .emscripten => ["emeh"] | .wasmLegacy => ["legeh"] | .wasmExnref => ["exneh"]) := by
    have h : ∀ x ∈ ["ww", "mt"], ∀ e' : EhMode,
        x ∉ (match e' with | .none => [] | .emscripten => ["emeh"] | .wasmLegacy => ["legeh"] | .wasmExnref => ["exneh"]) := by
      intro x hx e'; cases e' <;> (revert x hx; decide)
    exact h s hs e
  have hnj : s ∉ (match j with | .emscripten => [] | .none => ["nosjlj"] | .wasmLegacy => ["legacysjlj"] | .wasmExnref => ["wasmsjlj"]) := by
    have h : ∀ x ∈ ["ww", "mt"], ∀ j' : LongjmpMode,
        x ∉ (match j' with | .emscripten => [] | .none => ["nosjlj"] | .wasmLegacy => ["legacysjlj"] | .wasmExnref => ["wasmsjlj"]) := by
      intro x hx j'; cases j' <;> (revert x hx; decide)
    exact h s hs j
  have hnr : s ∉ (if r then [] else ["nortti"]) := by
    have h : ∀ x ∈ ["ww", "mt"], ∀ r' : Bool, x ∉ (if r' then [] else ["nortti"]) := by
      intro x hx r'; cases r' <;> (revert x hx; decide)
    exact h s hs r
  simp [hne, hnj, hnr]

private theorem mem_portParts_eh (s : String) (t : ThreadMode) (e : EhMode) (j : LongjmpMode) (r : Bool)
    (hs : s ∈ ["emeh", "legeh", "exneh"]) :
    s ∈ portArchiveParts t e j r ↔
      s ∈ (match e with | .none => [] | .emscripten => ["emeh"] | .wasmLegacy => ["legeh"] | .wasmExnref => ["exneh"]) := by
  unfold portArchiveParts
  simp only [List.mem_append]
  have hnt : s ∉ (match t with | .single => [] | .wasmWorkers => ["ww"] | .pthreads => ["mt"]) := by
    have h : ∀ x ∈ ["emeh", "legeh", "exneh"], ∀ t' : ThreadMode,
        x ∉ (match t' with | .single => [] | .wasmWorkers => ["ww"] | .pthreads => ["mt"]) := by
      intro x hx t'; cases t' <;> (revert x hx; decide)
    exact h s hs t
  have hnj : s ∉ (match j with | .emscripten => [] | .none => ["nosjlj"] | .wasmLegacy => ["legacysjlj"] | .wasmExnref => ["wasmsjlj"]) := by
    have h : ∀ x ∈ ["emeh", "legeh", "exneh"], ∀ j' : LongjmpMode,
        x ∉ (match j' with | .emscripten => [] | .none => ["nosjlj"] | .wasmLegacy => ["legacysjlj"] | .wasmExnref => ["wasmsjlj"]) := by
      intro x hx j'; cases j' <;> (revert x hx; decide)
    exact h s hs j
  have hnr : s ∉ (if r then [] else ["nortti"]) := by
    have h : ∀ x ∈ ["emeh", "legeh", "exneh"], ∀ r' : Bool, x ∉ (if r' then [] else ["nortti"]) := by
      intro x hx r'; cases r' <;> (revert x hx; decide)
    exact h s hs r
  simp [hnt, hnj, hnr]

private theorem mem_portParts_sjlj (s : String) (t : ThreadMode) (e : EhMode) (j : LongjmpMode) (r : Bool)
    (hs : s ∈ ["nosjlj", "legacysjlj", "wasmsjlj"]) :
    s ∈ portArchiveParts t e j r ↔
      s ∈ (match j with | .emscripten => [] | .none => ["nosjlj"] | .wasmLegacy => ["legacysjlj"] | .wasmExnref => ["wasmsjlj"]) := by
  unfold portArchiveParts
  simp only [List.mem_append]
  have hnt : s ∉ (match t with | .single => [] | .wasmWorkers => ["ww"] | .pthreads => ["mt"]) := by
    have h : ∀ x ∈ ["nosjlj", "legacysjlj", "wasmsjlj"], ∀ t' : ThreadMode,
        x ∉ (match t' with | .single => [] | .wasmWorkers => ["ww"] | .pthreads => ["mt"]) := by
      intro x hx t'; cases t' <;> (revert x hx; decide)
    exact h s hs t
  have hne : s ∉ (match e with | .none => [] | .emscripten => ["emeh"] | .wasmLegacy => ["legeh"] | .wasmExnref => ["exneh"]) := by
    have h : ∀ x ∈ ["nosjlj", "legacysjlj", "wasmsjlj"], ∀ e' : EhMode,
        x ∉ (match e' with | .none => [] | .emscripten => ["emeh"] | .wasmLegacy => ["legeh"] | .wasmExnref => ["exneh"]) := by
      intro x hx e'; cases e' <;> (revert x hx; decide)
    exact h s hs e
  have hnr : s ∉ (if r then [] else ["nortti"]) := by
    have h : ∀ x ∈ ["nosjlj", "legacysjlj", "wasmsjlj"], ∀ r' : Bool, x ∉ (if r' then [] else ["nortti"]) := by
      intro x hx r'; cases r' <;> (revert x hx; decide)
    exact h s hs r
  simp [hnt, hne, hnr]

private theorem mem_portParts_rtti (t : ThreadMode) (e : EhMode) (j : LongjmpMode) (r : Bool) :
    "nortti" ∈ portArchiveParts t e j r ↔ r = false := by
  unfold portArchiveParts
  simp only [List.mem_append]
  have hnt : "nortti" ∉ (match t with | .single => [] | .wasmWorkers => ["ww"] | .pthreads => ["mt"]) := by
    cases t <;> decide
  have hne : "nortti" ∉ (match e with | .none => [] | .emscripten => ["emeh"] | .wasmLegacy => ["legeh"] | .wasmExnref => ["exneh"]) := by
    cases e <;> decide
  have hnj : "nortti" ∉ (match j with | .emscripten => [] | .none => ["nosjlj"] | .wasmLegacy => ["legacysjlj"] | .wasmExnref => ["wasmsjlj"]) := by
    cases j <;> decide
  simp only [hnt, hne, hnj, false_or]
  cases r <;> simp

private theorem portArchiveParts_inj (t1 t2 : ThreadMode) (e1 e2 : EhMode)
    (j1 j2 : LongjmpMode) (r1 r2 : Bool)
    (h : portArchiveParts t1 e1 j1 r1 = portArchiveParts t2 e2 j2 r2) :
    t1 = t2 ∧ e1 = e2 ∧ j1 = j2 ∧ r1 = r2 := by
  have ht : t1 = t2 := by
    have hww : ("ww" ∈ portArchiveParts t1 e1 j1 r1) ↔ ("ww" ∈ portArchiveParts t2 e2 j2 r2) := by rw [h]
    have hmt : ("mt" ∈ portArchiveParts t1 e1 j1 r1) ↔ ("mt" ∈ portArchiveParts t2 e2 j2 r2) := by rw [h]
    rw [mem_portParts_thread "ww" t1 e1 j1 r1 (by decide), mem_portParts_thread "ww" t2 e2 j2 r2 (by decide)] at hww
    rw [mem_portParts_thread "mt" t1 e1 j1 r1 (by decide), mem_portParts_thread "mt" t2 e2 j2 r2 (by decide)] at hmt
    cases t1 <;> cases t2 <;> simp at hww hmt ⊢
  have he : e1 = e2 := by
    have h1 : ("emeh" ∈ portArchiveParts t1 e1 j1 r1) ↔ ("emeh" ∈ portArchiveParts t2 e2 j2 r2) := by rw [h]
    have h2 : ("legeh" ∈ portArchiveParts t1 e1 j1 r1) ↔ ("legeh" ∈ portArchiveParts t2 e2 j2 r2) := by rw [h]
    have h3 : ("exneh" ∈ portArchiveParts t1 e1 j1 r1) ↔ ("exneh" ∈ portArchiveParts t2 e2 j2 r2) := by rw [h]
    rw [mem_portParts_eh "emeh" t1 e1 j1 r1 (by decide), mem_portParts_eh "emeh" t2 e2 j2 r2 (by decide)] at h1
    rw [mem_portParts_eh "legeh" t1 e1 j1 r1 (by decide), mem_portParts_eh "legeh" t2 e2 j2 r2 (by decide)] at h2
    rw [mem_portParts_eh "exneh" t1 e1 j1 r1 (by decide), mem_portParts_eh "exneh" t2 e2 j2 r2 (by decide)] at h3
    cases e1 <;> cases e2 <;> simp at h1 h2 h3 ⊢
  have hj : j1 = j2 := by
    have h1 : ("nosjlj" ∈ portArchiveParts t1 e1 j1 r1) ↔ ("nosjlj" ∈ portArchiveParts t2 e2 j2 r2) := by rw [h]
    have h2 : ("legacysjlj" ∈ portArchiveParts t1 e1 j1 r1) ↔ ("legacysjlj" ∈ portArchiveParts t2 e2 j2 r2) := by rw [h]
    have h3 : ("wasmsjlj" ∈ portArchiveParts t1 e1 j1 r1) ↔ ("wasmsjlj" ∈ portArchiveParts t2 e2 j2 r2) := by rw [h]
    rw [mem_portParts_sjlj "nosjlj" t1 e1 j1 r1 (by decide), mem_portParts_sjlj "nosjlj" t2 e2 j2 r2 (by decide)] at h1
    rw [mem_portParts_sjlj "legacysjlj" t1 e1 j1 r1 (by decide), mem_portParts_sjlj "legacysjlj" t2 e2 j2 r2 (by decide)] at h2
    rw [mem_portParts_sjlj "wasmsjlj" t1 e1 j1 r1 (by decide), mem_portParts_sjlj "wasmsjlj" t2 e2 j2 r2 (by decide)] at h3
    cases j1 <;> cases j2 <;> simp at h1 h2 h3 ⊢
  have hr : r1 = r2 := by
    have h1 : ("nortti" ∈ portArchiveParts t1 e1 j1 r1) ↔ ("nortti" ∈ portArchiveParts t2 e2 j2 r2) := by rw [h]
    rw [mem_portParts_rtti, mem_portParts_rtti] at h1
    cases r1 <;> cases r2 <;> simp at h1 ⊢
  exact ⟨ht, he, hj, hr⟩

private theorem portAbiKey_archiveSuffix_inj (a b : PortAbiKey)
    (h : a.toArchiveSuffix = b.toArchiveSuffix) :
    a.threadMode = b.threadMode ∧ a.ehMode = b.ehMode ∧
    a.longjmpMode = b.longjmpMode ∧ a.rtti = b.rtti := by
  cases a with | mk _ _ _ t1 e1 j1 r1 =>
  cases b with | mk _ _ _ t2 e2 j2 r2 =>
  unfold PortAbiKey.toArchiveSuffix at h
  change (if (portArchiveParts t1 e1 j1 r1).isEmpty then "" else "-" ++ "-".intercalate (portArchiveParts t1 e1 j1 r1)) =
         (if (portArchiveParts t2 e2 j2 r2).isEmpty then "" else "-" ++ "-".intercalate (portArchiveParts t2 e2 j2 r2)) at h
  have hparts : portArchiveParts t1 e1 j1 r1 = portArchiveParts t2 e2 j2 r2 := by
    have hp1 := portArchiveParts_props t1 e1 j1 r1
    have hp2 := portArchiveParts_props t2 e2 j2 r2
    cases h1 : portArchiveParts t1 e1 j1 r1 with
    | nil =>
      cases h2 : portArchiveParts t2 e2 j2 r2 with
      | nil => rfl
      | cons y ys =>
        rw [h1, h2] at h
        simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
        have hl := congrArg String.toList h
        simp [String.toList_append] at hl
    | cons x xs =>
      cases h2 : portArchiveParts t2 e2 j2 r2 with
      | nil =>
        rw [h1, h2] at h
        simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
        have hl := congrArg String.toList h
        simp [String.toList_append] at hl
      | cons y ys =>
        rw [h1, h2] at h
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
        have hl := congrArg String.toList h
        simp only [String.toList_append] at hl
        have hdash : "-".toList = ['-'] := rfl
        rw [hdash] at hl
        simp only [List.singleton_append, List.cons.injEq, true_and] at hl
        have hinter : (String.singleton '-').intercalate (x :: xs) =
                      (String.singleton '-').intercalate (y :: ys) :=
          String.toList_inj.mp hl
        rw [h1] at hp1
        rw [h2] at hp2
        exact intercalate_char_inj '-' hp1.1 hp2.1 hp1.2 hp2.2 hinter
  exact portArchiveParts_inj t1 t2 e1 e2 j1 j2 r1 r2 hparts

/-- **Theorem DA-3 (`PortAbiKey` Full Cache-Path Injectivity)**:
The pair `(toLibDirRelative, toArchiveSuffix)` used to store compiled port `.a` archives
in `Ports.lean` is strictly injective across ALL 7 ABI fields (`memory64`, `lto`, `pic`,
`threadMode`, `ehMode`, `longjmpMode`, `rtti`), closing cross-ABI port cache poisoning (`#50`, `#51`). -/
theorem portAbiKey_cachePath_injective (a b : PortAbiKey)
    (hdir : a.toLibDirRelative = b.toLibDirRelative)
    (hsuf : a.toArchiveSuffix = b.toArchiveSuffix) : a = b := by
  have ⟨hm, hl, hp⟩ := portAbiKey_libDir_inj a b hdir
  have ⟨ht, he, hj, hr⟩ := portAbiKey_archiveSuffix_inj a b hsuf
  cases a; cases b
  simp only at hm hl hp ht he hj hr
  subst hm hl hp ht he hj hr
  rfl

/-- **Theorem DA-4 (Atomic 2-Arg Clang/Linker Flag Consumption)**:
Every flag registered in `clangTwoArgFlags` (including `-mllvm`, `-Xclang`, `-imacros`,
`-isystem`, `-include-pch`, `-undefined`, `-u`, `-z`) has `lookupFlagArity = .one` and consumes
exactly 2 tokens in `Driver.classifyClangOrLinkerFlag` whenever a next token exists,
so its operand is NEVER misclassified as a positional source/linker file (`#52`, `#54`). -/
theorem classifyClangOrLinkerFlag_twoArg_atomic (flag : String) (hmem : flag ∈ clangTwoArgFlags)
    (val : String) : (Driver.classifyClangOrLinkerFlag flag (some val)).1 = 2 := by
  have har : lookupFlagArity flag = .one := by
    have hall : ∀ f ∈ clangTwoArgFlags, lookupFlagArity f = .one := by decide
    exact hall flag hmem
  have hbeq : (FlagArity.one == FlagArity.one) = true := rfl
  unfold Driver.classifyClangOrLinkerFlag
  rw [har, hbeq]
  simp only [↓reduceIte]
  split
  · rfl
  · split <;> rfl

/-- **Theorem DA-5 (`-Wl,--library-path=<dir>` Pending-State Safety, `#10`)**:
Routing `-Wl,--library-path=<dir>` records `-L<dir>` in `linkerInputs`, leaves `pending = .none`,
and keeps `hasRealInput = false`, so the immediately following `.o`/`.a` token is never eaten. -/
theorem wlLibraryPathEq_no_pending (tok : String)
    (hpref : tok.startsWith "--library-path=" = true)
    (hnotL : tok.startsWith "-L" = false)
    (hne : ∀ s ∈ ["--start-group", "--end-group", "-(", "-)",
      "--whole-archive", "--no-whole-archive", "--start-lib", "--end-lib",
      "-Bstatic", "--Bstatic", "-Bdynamic", "--Bdynamic",
      "-dn", "--dn", "-dy", "--dy", "-call_shared", "--call_shared",
      "-non_shared", "--non_shared", "-static", "--static",
      "-L", "--library-path"], tok ≠ s)
    (hnonempty : tok.isEmpty = false) :
    let res := Driver.routeWasmLdToken {} tok
    res.pending = .none ∧ res.hasRealInput = false ∧ res.linkerInputs = #["-L" ++ strDrop tok 15] := by
  have hIgn : Driver.isIgnoredWasmLdFlag tok = false := by
    unfold Driver.isIgnoredWasmLdFlag
    simp [hne "--start-group" (by decide), hne "--end-group" (by decide),
          hne "-(" (by decide), hne "-)" (by decide)]
  have hPos : Driver.isPositionalWasmLdFlag tok = false := by
    unfold Driver.isPositionalWasmLdFlag
    simp [hne "--whole-archive" (by decide), hne "--no-whole-archive" (by decide),
          hne "--start-lib" (by decide), hne "--end-lib" (by decide),
          hne "-Bstatic" (by decide), hne "--Bstatic" (by decide),
          hne "-Bdynamic" (by decide), hne "--Bdynamic" (by decide),
          hne "-dn" (by decide), hne "--dn" (by decide),
          hne "-dy" (by decide), hne "--dy" (by decide),
          hne "-call_shared" (by decide), hne "--call_shared" (by decide),
          hne "-non_shared" (by decide), hne "--non_shared" (by decide),
          hne "-static" (by decide), hne "--static" (by decide)]
  have hNotEqL : (tok == "-L" || tok == "--library-path") = false := by
    simp [hne "-L" (by decide), hne "--library-path" (by decide)]
  simp only [Driver.routeWasmLdToken, hnonempty, Bool.false_eq_true, ↓reduceIte,
             hIgn, hPos, hNotEqL, hnotL, hpref]
  exact ⟨trivial, trivial, rfl⟩

/-- **Theorem DA-6 (`--target=wasm64*` & `-shared` Flag Equivalence, `#52`, `#54`)**:
1. `--target=wasm64-unknown-emscripten` sets `MEMORY64 = 1`.
2. `--target=wasm32-unknown-emscripten` sets `MEMORY64 = 0`.
3. `-shared` defaults `SIDE_MODULE = 1` when not overridden by the user. -/
theorem targetAlias_wasm64_sets_memory64 (st : SettingsManager)
    (hNoAlt : st.reverseAltNames.getD "MEMORY64" #[] = #[]) :
    (applyTargetTripleSetting st "wasm64-unknown-emscripten").getInt "MEMORY64" = 1 ∧
    (applyTargetTripleSetting st "wasm32-unknown-emscripten").getInt "MEMORY64" = 0 := by
  have h64 : "wasm64-unknown-emscripten".startsWith "wasm64" = true :=
    String.startsWith_string_iff.mpr (by decide)
  have h32a : "wasm32-unknown-emscripten".startsWith "wasm64" = false :=
    String.startsWith_string_eq_false_iff.mpr (by decide)
  have h32b : "wasm32-unknown-emscripten".startsWith "wasm32" = true :=
    String.startsWith_string_iff.mpr (by decide)
  constructor
  · unfold applyTargetTripleSetting SettingsManager.getInt SettingsManager.get SettingsManager.setRaw
    simp only [h64, ↓reduceIte, hNoAlt]
    cases st.getBool "STRICT" <;> simp [SettingValue.asInt]
  · unfold applyTargetTripleSetting SettingsManager.getInt SettingsManager.get SettingsManager.setRaw
    simp only [h32a, Bool.false_eq_true, ↓reduceIte, h32b, hNoAlt]
    cases st.getBool "STRICT" <;> simp [SettingValue.asInt]

theorem sharedFlag_defaults_sideModule (st : SettingsManager)
    (hnotUser : st.userSettings.contains "SIDE_MODULE" = false)
    (hNoAlt : st.reverseAltNames.getD "SIDE_MODULE" #[] = #[]) :
    (applySharedFlagSetting st).getInt "SIDE_MODULE" = 1 := by
  unfold applySharedFlagSetting SettingsManager.defaultSetting SettingsManager.getInt
    SettingsManager.get SettingsManager.setRaw
  simp only [hnotUser, Bool.false_eq_true, ↓reduceIte, hNoAlt]
  cases st.getBool "STRICT" <;> simp [SettingValue.asInt]

/-- **Theorem DA-7 (`libembind` No-RTTI Flag Completeness, `#50`)**:
When `USE_RTTI = false`, `libembindExtraCflags` always includes BOTH `-fno-rtti`
and `-DEMSCRIPTEN_HAS_UNBOUND_TYPE_NAMES=0`. -/
theorem libembind_no_rtti_contains_flags (mtFlags : Array String) :
    "-fno-rtti" ∈ (libembindExtraCflags false mtFlags).toList ∧
    "-DEMSCRIPTEN_HAS_UNBOUND_TYPE_NAMES=0" ∈ (libembindExtraCflags false mtFlags).toList := by
  simp [libembindExtraCflags]

/-- **Theorem DA-8 (`libstandalonewasm` Defines Completeness, `#50`)**:
`libstandalonewasmExtraCflags` unconditionally includes `-DEMSCRIPTEN_STANDALONE_WASM`,
and includes `-DEMSCRIPTEN_MEMORY_GROWTH`, `-DEMSCRIPTEN_PURE_WASI`, `-DEMSCRIPTEN_NOCATCH`
whenever the corresponding feature flags are enabled. -/
theorem libstandalonewasm_defines_complete (memGrow isPure nocatch : Bool)
    (muslFlags mtFlags : Array String) :
    let fs := (libstandalonewasmExtraCflags memGrow isPure nocatch muslFlags mtFlags).toList
    "-DEMSCRIPTEN_STANDALONE_WASM" ∈ fs ∧
    (memGrow = true → "-DEMSCRIPTEN_MEMORY_GROWTH" ∈ fs) ∧
    (isPure = true → "-DEMSCRIPTEN_PURE_WASI" ∈ fs) ∧
    (nocatch = true → "-DEMSCRIPTEN_NOCATCH" ∈ fs) := by
  cases memGrow <;> cases isPure <;> cases nocatch <;>
    simp [libstandalonewasmExtraCflags]

/-- **Theorem DA-9a (`emstrip` Preserves `dylink.0` by Default, upstream `#26563`)**:
For EVERY non-empty argument list `args` that does not query help/version/`--only-keep-debug`,
explicitly remove `dylink.0`, or already keep `dylink.0`, `Tools.finalizeEmstripArgs args`
prepends `"--keep-section=dylink.0"` so `SIDE_MODULE=1` binaries remain linkable after stripping. -/
theorem finalizeEmstripArgs_preserves_dylink_by_default (args : Array String)
    (hNonEmpty : args.toList.isEmpty = false)
    (hNoSkip : Tools.emstripSkipKeepDylinkList args.toList = false)
    (hNoRem : Tools.emstripExplicitlyRemovesSectionList "dylink.0" args.toList = false)
    (hNoKeep : Tools.emstripExplicitlyKeepsSectionList "dylink.0" args.toList = false) :
    "--keep-section=dylink.0" ∈ (Tools.finalizeEmstripArgs args).toList := by
  unfold Tools.finalizeEmstripArgs
  simp [hNonEmpty, hNoSkip, hNoRem, hNoKeep]

/-- **Theorem DA-9b (`emstrip` Respects Explicit `dylink.0` Removal, upstream `#26563`)**:
Whenever the caller explicitly requests removing `dylink.0`, `Tools.finalizeEmstripArgs`
returns `args` unchanged without injecting `--keep-section=dylink.0`. -/
theorem finalizeEmstripArgs_respects_explicit_remove (args : Array String)
    (hRem : Tools.emstripExplicitlyRemovesSectionList "dylink.0" args.toList = true) :
    Tools.finalizeEmstripArgs args = args := by
  unfold Tools.finalizeEmstripArgs
  simp [hRem]

/-- **Theorem DA-9c (`emstripExplicitlyRemovesSectionList` Recognizes All Removal Flag Forms)**:
For any non-empty section name `sec` and any trailing arguments `tail`, `-R <sec>`,
`--remove-section <sec>`, `--remove-section=<sec>`, `-R<sec>`, and `-R=<sec>` at the head
are universally detected as explicit removal. -/
theorem emstripExplicitlyRemovesSectionList_forms (sec : String) (tail : List String)
    (hNonEmpty : sec ≠ "") :
    Tools.emstripExplicitlyRemovesSectionList sec ("-R" :: sec :: tail) = true ∧
    Tools.emstripExplicitlyRemovesSectionList sec ("--remove-section" :: sec :: tail) = true ∧
    Tools.emstripExplicitlyRemovesSectionList sec (("--remove-section=" ++ sec) :: tail) = true ∧
    Tools.emstripExplicitlyRemovesSectionList sec (("-R" ++ sec) :: tail) = true ∧
    Tools.emstripExplicitlyRemovesSectionList sec (("-R=" ++ sec) :: tail) = true := by
  have hNeList : ∀ a b : String, a.toList ≠ b.toList → a ≠ b := fun _ _ h heq => h (congrArg String.toList heq)
  have hEq1 : "--remove-section=" ++ sec ≠ "--" := hNeList _ _ (by simp [String.toList_append])
  have hEq2 : "--remove-section=" ++ sec ≠ "-R" := hNeList _ _ (by simp [String.toList_append])
  have hEq3 : "--remove-section=" ++ sec ≠ "--remove-section" := by
    intro h
    have hl := congrArg String.length h
    have : "--remove-section=".length = 17 := rfl
    have : "--remove-section".length = 16 := rfl
    simp [String.length_append] at hl; omega
  have hR1 : "-R" ++ sec ≠ "--" := hNeList _ _ (by simp [String.toList_append])
  have hR2 : "-R" ++ sec ≠ "-R" := by
    intro h
    have hl := congrArg String.toList h
    simp [String.toList_append] at hl
    exact hNonEmpty (by cases sec; simp_all)
  have hR3 : "-R" ++ sec ≠ "--remove-section" := hNeList _ _ (by simp [String.toList_append])
  have hRe1 : "-R=" ++ sec ≠ "--" := hNeList _ _ (by simp [String.toList_append])
  have hRe2 : "-R=" ++ sec ≠ "-R" := hNeList _ _ (by simp [String.toList_append])
  have hRe3 : "-R=" ++ sec ≠ "--remove-section" := hNeList _ _ (by simp [String.toList_append])
  refine ⟨by simp [Tools.emstripExplicitlyRemovesSectionList],
          by simp [Tools.emstripExplicitlyRemovesSectionList], ?_, ?_, ?_⟩
  · rw [Tools.emstripExplicitlyRemovesSectionList.eq_def]
    split
    · contradiction
    · next heq => exact absurd (List.cons.inj heq).1 hEq1
    · next a' rest' _ heq => cases heq; simp [hEq2, hEq3]
  · rw [Tools.emstripExplicitlyRemovesSectionList.eq_def]
    split
    · contradiction
    · next heq => exact absurd (List.cons.inj heq).1 hR1
    · next a' rest' _ heq => cases heq; simp [hR2, hR3]
  · rw [Tools.emstripExplicitlyRemovesSectionList.eq_def]
    split
    · contradiction
    · next heq => exact absurd (List.cons.inj heq).1 hRe1
    · next a' rest' _ heq => cases heq; simp [hRe2, hRe3]

/-- **Theorem DA-9d (`Tools.finalizeEmstripArgs` Is Universally Idempotent)**:
For EVERY argument array `args`, applying `finalizeEmstripArgs` twice produces the exact
same array as applying it once (never duplicating `--keep-section=dylink.0`). -/
theorem finalizeEmstripArgs_idempotent (args : Array String) :
    Tools.finalizeEmstripArgs (Tools.finalizeEmstripArgs args) = Tools.finalizeEmstripArgs args := by
  by_cases hc :
      (args.toList.isEmpty || Tools.emstripSkipKeepDylinkList args.toList ||
       Tools.emstripExplicitlyRemovesSectionList "dylink.0" args.toList ||
       Tools.emstripExplicitlyKeepsSectionList "dylink.0" args.toList) = true
  · have h1 : Tools.finalizeEmstripArgs args = args := by
      unfold Tools.finalizeEmstripArgs; simp only [hc, ↓reduceIte]
    rw [h1, h1]
  · have hcf :
        (args.toList.isEmpty || Tools.emstripSkipKeepDylinkList args.toList ||
         Tools.emstripExplicitlyRemovesSectionList "dylink.0" args.toList ||
         Tools.emstripExplicitlyKeepsSectionList "dylink.0" args.toList) = false :=
      Bool.eq_false_iff.mpr hc
    have h1 : Tools.finalizeEmstripArgs args = #["--keep-section=dylink.0"] ++ args := by
      unfold Tools.finalizeEmstripArgs; simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    rw [h1]
    unfold Tools.finalizeEmstripArgs
    have hKeep :
        Tools.emstripExplicitlyKeepsSectionList "dylink.0"
          ((#["--keep-section=dylink.0"] ++ args).toList) = true := by
      have hList : (#["--keep-section=dylink.0"] ++ args).toList = "--keep-section=dylink.0" :: args.toList := by
        simp
      rw [hList, Tools.emstripExplicitlyKeepsSectionList.eq_def]
      simp
    simp only [hKeep, Bool.or_true, ↓reduceIte]

end LeanEmscripten.Proofs
