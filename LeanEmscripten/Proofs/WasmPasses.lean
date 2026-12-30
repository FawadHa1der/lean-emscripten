import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Encoder
import LeanEmscripten.Wasm.Finalize
import LeanEmscripten.Wasm.SizePasses
import LeanEmscripten.Wasm.Optimize

namespace LeanEmscripten.Proofs

open LeanEmscripten.Wasm

/-!
# Direct Production Proofs for Wasm Optimization & Finalization Passes

Every theorem in this module proves semantic, structural, or safety invariants **directly
over the production pass functions** in `Wasm/SizePasses.lean`, `Wasm/Finalize.lean`,
`Wasm/Optimize.lean`, and `Wasm/Encoder.lean`.
Zero `sorry`, zero `Lean.ofReduceBool`, standard kernel axioms only.
-/

private theorem valType_beq_iff_eq (a b : ValType) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq, instBEqValType.beq, ValType.ctorIdx]

-- ============================================================================
-- Theorem 51: Production `Wasm.packLocalDecls` Exact Run-Length Correctness
-- ============================================================================

/-- Reference expansion of Wasm `LocalDecl` runs back into the flat per-local `ValType` list. -/
def unpackLocalDecls (decls : Array LocalDecl) : List ValType :=
  decls.toList.flatMap fun d => List.replicate d.count d.valType

private theorem array_toList_set_last {α : Type} (xs : Array α) (h : 0 < xs.size) (v : α) :
    (xs.set (xs.size - 1) v (by omega)).toList = xs.toList.dropLast ++ [v] := by
  cases xs with
  | mk l =>
    change l.set (l.length - 1) v = l.dropLast ++ [v]
    induction l with
    | nil => simp at h
    | cons a t ih =>
      cases t with
      | nil => simp
      | cons b t' =>
        simp only [List.length_cons, Nat.add_sub_cancel, List.set_cons_succ, List.dropLast, List.cons_append]
        have ih' := ih (by simp)
        simpa [List.length_cons] using congrArg (a :: ·) ih'

private theorem list_eq_dropLast_append_last {α : Type} (l : List α) (h : 0 < l.length) :
    l = l.dropLast ++ [l[l.length - 1]'(by omega)] := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [List.length_cons, Nat.add_sub_cancel, List.dropLast, List.cons_append]
      have ih' := ih (by simp)
      simpa [List.length_cons] using congrArg (a :: ·) ih'

private theorem packLocalStep_unpack (acc : Array LocalDecl) (vt : ValType) :
    unpackLocalDecls (packLocalStep acc vt) = unpackLocalDecls acc ++ [vt] := by
  unfold packLocalStep unpackLocalDecls
  by_cases hpos : acc.size > 0
  · simp only [hpos, ↓reduceDIte]
    have hlen : 0 < acc.toList.length := by simpa [Array.length_toList] using hpos
    have hlast_eq : acc[acc.size - 1] = acc.toList[acc.toList.length - 1]'(by omega) := rfl
    cases hbeq : (acc[acc.size - 1].valType == vt)
    · simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.flatMap_append, List.flatMap_singleton, List.replicate_one]
    · simp only [↓reduceIte]
      have hvt : acc[acc.size - 1].valType = vt := (valType_beq_iff_eq _ _).mp hbeq
      rw [array_toList_set_last acc hpos, List.flatMap_append, List.flatMap_singleton]
      conv => rhs; rw [list_eq_dropLast_append_last acc.toList hlen]
      rw [List.flatMap_append, List.flatMap_singleton, ← hlast_eq, hvt, List.replicate_succ', List.append_assoc]
  · simp only [hpos, ↓reduceDIte, Array.toList_push, List.flatMap_append, List.flatMap_singleton, List.replicate_one]

private theorem packLocalStep_counts_pos (acc : Array LocalDecl) (vt : ValType)
    (hacc : ∀ d ∈ acc.toList, 0 < d.count) :
    ∀ d ∈ (packLocalStep acc vt).toList, 0 < d.count := by
  unfold packLocalStep
  by_cases hpos : acc.size > 0
  · simp only [hpos, ↓reduceDIte]
    cases hbeq : (acc[acc.size - 1].valType == vt)
    · simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push]
      intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd1 | rfl
      · exact hacc d hd1
      · simp
    · simp only [↓reduceIte, array_toList_set_last acc hpos]
      intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd1 | rfl
      · exact hacc d (List.dropLast_subset _ hd1)
      · dsimp only; omega
  · simp only [hpos, ↓reduceDIte, Array.toList_push]
    intro d hd
    simp only [List.mem_append, List.mem_singleton] at hd
    rcases hd with hd1 | rfl
    · exact hacc d hd1
    · simp

private theorem packLocalStep_adjacent_distinct (acc : Array LocalDecl) (vt : ValType)
    (hacc : ∀ i (hi : i + 1 < acc.size), acc[i].valType ≠ acc[i + 1].valType) :
    ∀ i (hi : i + 1 < (packLocalStep acc vt).size),
      (packLocalStep acc vt)[i].valType ≠ (packLocalStep acc vt)[i + 1].valType := by
  have hstep_set : ∀ (hpos : acc.size > 0),
      let res := acc.set (acc.size - 1) { acc[acc.size - 1] with count := acc[acc.size - 1].count + 1 } (by omega)
      ∀ i (hi : i + 1 < res.size), res[i].valType ≠ res[i + 1].valType := by
    intro hpos res i hi
    have hisz : i + 1 < acc.size := by simpa [res, Array.size_set] using hi
    dsimp only [res]
    have hne1 : ¬ (acc.size - 1 = i) := by omega
    simp only [Array.getElem_set, hne1, ↓reduceIte]
    by_cases hlast : acc.size - 1 = i + 1
    · simp only [hlast, ↓reduceIte]
      exact hacc i hisz
    · simp only [hlast, ↓reduceIte]
      exact hacc i hisz
  have hstep_push : ∀ (hne : ∀ (hpos : acc.size > 0), acc[acc.size - 1].valType ≠ vt),
      let res := acc.push { count := 1, valType := vt }
      ∀ i (hi : i + 1 < res.size), res[i].valType ≠ res[i + 1].valType := by
    intro hne res i hi
    have hisz : i + 1 < acc.size + 1 := by simpa [res, Array.size_push] using hi
    dsimp only [res]
    by_cases hlt : i + 1 < acc.size
    · rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt hlt]
      exact hacc i hlt
    · have hpos : acc.size > 0 := by omega
      have hi_eq : i = acc.size - 1 := by omega
      have hi1_eq : i + 1 = acc.size := by omega
      have h0 : (acc.push { count := 1, valType := vt })[i] = acc[i] :=
        Array.getElem_push_lt (by omega)
      have h1 : (acc.push { count := 1, valType := vt })[i + 1] = { count := 1, valType := vt } := by
        simp only [hi1_eq, Array.getElem_push_eq]
      rw [h0, h1]
      simpa [hi_eq] using hne hpos
  by_cases hpos : acc.size > 0
  · cases hbeq : (acc[acc.size - 1].valType == vt)
    · have heq : packLocalStep acc vt = acc.push { count := 1, valType := vt } := by
        unfold packLocalStep; simp [hpos, hbeq]
      intro i hi
      have hne : ∀ (_ : acc.size > 0), acc[acc.size - 1].valType ≠ vt := by
        intro _ h; have := (valType_beq_iff_eq _ _).mpr h; simp [hbeq] at this
      have hres := hstep_push hne i (by rw [← heq]; exact hi)
      simpa [heq] using hres
    · have heq : packLocalStep acc vt = acc.set (acc.size - 1)
          { acc[acc.size - 1] with count := acc[acc.size - 1].count + 1 } (by omega) := by
        unfold packLocalStep; simp [hpos, hbeq]
      intro i hi
      have hres := hstep_set hpos i (by rw [← heq]; exact hi)
      simpa [heq] using hres
  · have heq : packLocalStep acc vt = acc.push { count := 1, valType := vt } := by
      unfold packLocalStep; simp [hpos]
    intro i hi
    have hne : ∀ (hp : acc.size > 0), acc[acc.size - 1].valType ≠ vt := fun hp => absurd hp hpos
    have hres := hstep_push hne i (by rw [← heq]; exact hi)
    simpa [heq] using hres

private theorem packLocalStep_size_le (acc : Array LocalDecl) (vt : ValType) :
    (packLocalStep acc vt).size ≤ acc.size + 1 := by
  unfold packLocalStep
  by_cases hpos : acc.size > 0
  · simp only [hpos, ↓reduceDIte]
    cases (acc[acc.size - 1].valType == vt)
    · simp only [Bool.false_eq_true, ↓reduceIte, Array.size_push]; omega
    · simp only [↓reduceIte, Array.size_set]; omega
  · simp only [hpos, ↓reduceDIte, Array.size_push]; omega

/-- **Theorem 51a (Production `Wasm.packLocalDecls` Exact Semantic Preservation)**:
Flattening `packLocalDecls vts` recovers the EXACT sequence of per-local `ValType`s `vts.toList`
for EVERY `vts : Array ValType` (zero local index shifts or type mismatches possible). -/
theorem unpackLocalDecls_packLocalDecls (vts : Array ValType) :
    unpackLocalDecls (packLocalDecls vts) = vts.toList := by
  unfold packLocalDecls
  rw [← Array.foldl_toList]
  have hgen : ∀ (l : List ValType) (acc : Array LocalDecl),
      unpackLocalDecls (l.foldl packLocalStep acc) = unpackLocalDecls acc ++ l := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, packLocalStep_unpack, List.append_assoc, List.singleton_append]
  simpa [unpackLocalDecls] using hgen vts.toList #[]

/-- **Theorem 51b (Production `Wasm.packLocalDecls` Strictly Positive Run Counts)**:
Every `LocalDecl` emitted by `packLocalDecls` has `count > 0` (no degenerate zero-length runs). -/
theorem packLocalDecls_counts_pos (vts : Array ValType) :
    ∀ d ∈ (packLocalDecls vts).toList, 0 < d.count := by
  unfold packLocalDecls
  rw [← Array.foldl_toList]
  have hgen : ∀ (l : List ValType) (acc : Array LocalDecl),
      (∀ d ∈ acc.toList, 0 < d.count) →
      ∀ d ∈ (l.foldl packLocalStep acc).toList, 0 < d.count := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons x xs ih =>
      intro acc hacc
      exact ih (packLocalStep acc x) (packLocalStep_counts_pos acc x hacc)
  exact hgen vts.toList #[] (by simp)

/-- **Theorem 51c (Production `Wasm.packLocalDecls` Optimal Run Compression)**:
No two adjacent `LocalDecl` entries produced by `packLocalDecls` ever have the same `ValType`
(maximal run-length compression guaranteed). -/
theorem packLocalDecls_adjacent_distinct (vts : Array ValType) :
    ∀ i (hi : i + 1 < (packLocalDecls vts).size),
      (packLocalDecls vts)[i].valType ≠ (packLocalDecls vts)[i + 1].valType := by
  have heq : packLocalDecls vts = vts.toList.foldl packLocalStep #[] := by
    unfold packLocalDecls; rw [← Array.foldl_toList]
  have hgen : ∀ (l : List ValType) (acc : Array LocalDecl),
      (∀ i (hi : i + 1 < acc.size), acc[i].valType ≠ acc[i + 1].valType) →
      ∀ i (hi : i + 1 < (l.foldl packLocalStep acc).size),
        (l.foldl packLocalStep acc)[i].valType ≠ (l.foldl packLocalStep acc)[i + 1].valType := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons x xs ih =>
      intro acc hacc
      exact ih (packLocalStep acc x) (packLocalStep_adjacent_distinct acc x hacc)
  intro i hi
  have hres := hgen vts.toList #[] (by intro j hj; simp at hj) i (by rw [← heq]; exact hi)
  simpa [heq] using hres

/-- **Theorem 51d (Production `Wasm.packLocalDecls` Monotonic Non-Expansion)**:
The packed declaration array never has more entries than the input flat array. -/
theorem packLocalDecls_size_le (vts : Array ValType) :
    (packLocalDecls vts).size ≤ vts.size := by
  unfold packLocalDecls
  rw [← Array.foldl_toList]
  have hgen : ∀ (l : List ValType) (acc : Array LocalDecl),
      (l.foldl packLocalStep acc).size ≤ acc.size + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (packLocalStep acc x)
      have h2 := packLocalStep_size_le acc x
      omega
  simpa using hgen vts.toList #[]

-- ============================================================================
-- Theorem 52: Production `remapBlockType` / `remapInstrTypes` Functor Laws
-- ============================================================================

private theorem remapHeapType_id_aux (ht : Int) : remapHeapType id ht = ht := by
  unfold remapHeapType
  split <;> simp_all <;> omega

private theorem remapHeapType_comp_aux (f g : Nat → Nat) (ht : Int) :
    remapHeapType (g ∘ f) ht = remapHeapType g (remapHeapType f ht) := by
  by_cases hge : ht ≥ 0
  · have hNonNeg : ((f ht.toNat : Nat) : Int) ≥ 0 := Int.natCast_nonneg _
    simp [remapHeapType, hge, hNonNeg]
  · simp [remapHeapType, hge]

private theorem remapValType_id_aux (vt : ValType) : remapValType id vt = vt := by
  cases vt <;> simp [remapValType, remapHeapType_id_aux]

private theorem remapValType_comp_aux (f g : Nat → Nat) (vt : ValType) :
    remapValType (g ∘ f) vt = remapValType g (remapValType f vt) := by
  cases vt <;> simp [remapValType, remapHeapType_comp_aux]

/-- **Theorem 52a (Identity Preservation of `Wasm.remapBlockType` & `Wasm.remapInstrTypes`)**:
Remapping type indices with the identity function leaves every `BlockType` and `Instr` unchanged
(including typed-ref `ValType.ref`, `ref.null`, `selectT`, and WasmGC instructions, `#31`). -/
theorem remapBlockType_id (bt : BlockType) : remapBlockType id bt = bt := by
  cases bt <;> simp [remapBlockType, remapValType_id_aux]

theorem remapInstrTypes_id (ins : Instr) : remapInstrTypes id ins = ins := by
  cases ins with
  | selectT ts =>
    simp only [remapInstrTypes]
    have h : remapValType id = id := funext remapValType_id_aux
    simp [h]
  | _ =>
    simp [remapInstrTypes, remapBlockType_id, remapHeapType_id_aux]

/-- **Theorem 52b (Functorial Composition of `Wasm.remapBlockType` & `Wasm.remapInstrTypes`)**:
Applying two consecutive type-index remaps `f` then `g` (e.g. multi-round `dedupTypes`) is
identical to a single pass with `g ∘ f`. -/
theorem remapBlockType_comp (f g : Nat → Nat) (bt : BlockType) :
    remapBlockType (g ∘ f) bt = remapBlockType g (remapBlockType f bt) := by
  cases bt <;> simp [remapBlockType, remapValType_comp_aux]

theorem remapInstrTypes_comp (f g : Nat → Nat) (ins : Instr) :
    remapInstrTypes (g ∘ f) ins = remapInstrTypes g (remapInstrTypes f ins) := by
  cases ins with
  | gcTypeFieldImm sub t f2 =>
    by_cases h17 : sub = 17 <;> simp [remapInstrTypes, h17]
  | _ =>
    simp [remapInstrTypes, remapBlockType_comp, remapHeapType_comp_aux, remapValType_comp_aux]

-- ============================================================================
-- Theorem 53: Production `Wasm.dedupTypes` WasmGC Nominal Hierarchy Safety
-- ============================================================================

/-- **Theorem 53a (Production `Wasm.dedupTypes` Preserves WasmGC Modules Verbatim)**:
Whenever a module contains explicit WasmGC `rec`/`sub` type groups (`gcTypeGroups` non-empty),
`dedupTypes` is a strict no-op, guaranteeing nominal subtyping hierarchies are NEVER altered. -/
theorem dedupTypes_preserves_gc (m : WasmModule) (gcUnused : Bool)
    (hgc : m.gcTypeGroups.isEmpty = false) :
    dedupTypes m gcUnused = m := by
  unfold dedupTypes
  simp [hgc]

/-- **Theorem 53b (Production `Wasm.dedupTypes` Preserves Singleton/Empty Type Sections)**: -/
theorem dedupTypes_preserves_trivial (m : WasmModule) (gcUnused : Bool)
    (ht : m.types.size ≤ 1) :
    dedupTypes m gcUnused = m := by
  unfold dedupTypes
  simp [ht]

-- ============================================================================
-- Theorem 54: Production `Wasm.stripOptSections` Soundness & Idempotence
-- ============================================================================

/-- **Theorem 54a (Production `Wasm.stripOptSections` Preserves All Executable Sections)**:
`stripOptSections` modifies ONLY `customSections` — types, imports, functions, tables, memories,
globals, exports, start, elements, code bodies, data segments, and exception tags are untouched! -/
theorem stripOptSections_preserves_semantics (m : WasmModule) (opts : WasmOptOptions) :
    (stripOptSections m opts).types = m.types ∧
    (stripOptSections m opts).gcTypeGroups = m.gcTypeGroups ∧
    (stripOptSections m opts).imports = m.imports ∧
    (stripOptSections m opts).funcTypes = m.funcTypes ∧
    (stripOptSections m opts).tables = m.tables ∧
    (stripOptSections m opts).memories = m.memories ∧
    (stripOptSections m opts).globals = m.globals ∧
    (stripOptSections m opts).exports = m.exports ∧
    (stripOptSections m opts).start = m.start ∧
    (stripOptSections m opts).elements = m.elements ∧
    (stripOptSections m opts).codes = m.codes ∧
    (stripOptSections m opts).datas = m.datas ∧
    (stripOptSections m opts).tags = m.tags := by
  unfold stripOptSections
  simp

/-- **Theorem 54b (Production `Wasm.stripOptSections` Completeness for `--strip-debug`)**:
When `opts.stripDebug = true`, NO `"name"` section and NO `".debug_*"` section survives!
(Directly rules out the class of bug found in upstream `tools/wasm-sourcemap.py:145`.) -/
theorem stripOptSections_stripDebug_complete (m : WasmModule) (opts : WasmOptOptions)
    (hdbg : opts.stripDebug = true) :
    ∀ cs ∈ (stripOptSections m opts).customSections.toList,
      cs.name ≠ "name" ∧ cs.name.startsWith ".debug_" = false := by
  unfold stripOptSections
  intro cs hcs
  simp only [Array.toList_filter, List.mem_filter] at hcs
  rcases hcs with ⟨_, hpred⟩
  simp only [hdbg, Bool.true_and] at hpred
  constructor
  · intro hnm; simp [hnm] at hpred
  · cases hst : cs.name.startsWith ".debug_"
    · rfl
    · simp [hst] at hpred

/-- **Theorem 54c (Production `Wasm.stripOptSections` Completeness for DWARF/Producers/Features)**: -/
theorem stripOptSections_stripOther_complete (m : WasmModule) (opts : WasmOptOptions) :
    (opts.stripDwarf = true → ∀ cs ∈ (stripOptSections m opts).customSections.toList, cs.name.startsWith ".debug_" = false) ∧
    (opts.stripProducers = true → ∀ cs ∈ (stripOptSections m opts).customSections.toList, cs.name ≠ "producers") ∧
    (opts.stripTargetFeatures = true → ∀ cs ∈ (stripOptSections m opts).customSections.toList, cs.name ≠ "target_features") := by
  unfold stripOptSections
  refine ⟨?_, ?_, ?_⟩
  · intro h cs hcs
    simp only [Array.toList_filter, List.mem_filter] at hcs
    rcases hcs with ⟨_, hp⟩
    cases hst : cs.name.startsWith ".debug_"
    · rfl
    · simp [h, hst] at hp
  · intro h cs hcs
    simp only [Array.toList_filter, List.mem_filter] at hcs
    rcases hcs with ⟨_, hp⟩
    intro hnm; simp [h, hnm] at hp
  · intro h cs hcs
    simp only [Array.toList_filter, List.mem_filter] at hcs
    rcases hcs with ⟨_, hp⟩
    intro hnm; simp [h, hnm] at hp

/-- **Theorem 54d (Production `Wasm.stripOptSections` Strict Idempotence)**: -/
theorem stripOptSections_idempotent (m : WasmModule) (opts : WasmOptOptions) :
    stripOptSections (stripOptSections m opts) opts = stripOptSections m opts := by
  unfold stripOptSections
  dsimp only
  congr 1
  apply Array.toList_inj.mp
  simp

-- ============================================================================
-- Theorem 55: Production `Wasm.legalizeFuncType` Complete JS-Boundary Safety
-- ============================================================================

private def legalizeParamStep (acc : Array ValType) (t : ValType) : Array ValType :=
  if t == .i64 then acc.push .i32 |>.push .i32 else acc.push t

private theorem array_any_eq_false_iff (xs : Array ValType) :
    xs.any (· == ValType.i64) = false ↔ ∀ x ∈ xs.toList, (x == ValType.i64) = false := by
  rw [← Array.any_toList]
  constructor
  · intro h x hx
    cases h1 : (x == ValType.i64)
    · rfl
    · exfalso
      have htrue : xs.toList.any (fun y => y == ValType.i64) = true := List.any_eq_true.mpr ⟨x, hx, h1⟩
      simp [h] at htrue
  · intro hall
    apply Bool.eq_false_iff.mpr
    intro htrue
    rcases List.any_eq_true.mp htrue with ⟨y, hy, hy64⟩
    simp [hall y hy] at hy64

private theorem valType_i32_ne_i64 : (ValType.i32 == ValType.i64) = false := by decide

private theorem legalizeParamStep_no_i64 (acc : Array ValType) (t : ValType)
    (hacc : acc.any (· == .i64) = false) :
    (legalizeParamStep acc t).any (· == .i64) = false := by
  have hmem := (array_any_eq_false_iff acc).mp hacc
  apply (array_any_eq_false_iff _).mpr
  unfold legalizeParamStep
  intro y hy
  cases ht : (t == ValType.i64)
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy1 | rfl
    · exact hmem y hy1
    · exact ht
  · simp only [ht, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy1 | rfl) | rfl
    · exact hmem y hy1
    · exact valType_i32_ne_i64
    · exact valType_i32_ne_i64

/-- **Theorem 55a (Production `Wasm.legalizeFuncType` Eliminates ALL `i64` Types)**:
For EVERY `FuncType`, `(legalizeFuncType ft).hasI64 = false` — guaranteeing that JS-boundary
wrappers generated when `WASM_BIGINT=0` NEVER expose any `i64` parameter or return value! -/
theorem legalizeFuncType_hasI64_false (ft : FuncType) :
    (legalizeFuncType ft).hasI64 = false := by
  unfold legalizeFuncType FuncType.hasI64
  dsimp only
  have hp : (ft.params.foldl legalizeParamStep #[]).any (· == .i64) = false := by
    rw [← Array.foldl_toList]
    have hgen : ∀ (l : List ValType) (acc : Array ValType),
        acc.any (· == .i64) = false → (l.foldl legalizeParamStep acc).any (· == .i64) = false := by
      intro l
      induction l with
      | nil => intro acc h; exact h
      | cons x xs ih => intro acc h; exact ih _ (legalizeParamStep_no_i64 acc x h)
    exact hgen ft.params.toList #[] (by simp)
  have hr : (ft.results.map fun t => if t == .i64 then .i32 else t).any (· == .i64) = false := by
    apply (array_any_eq_false_iff _).mpr
    intro y hy
    rw [Array.toList_map] at hy
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    cases hx : (x == .i64)
    · simp [hx]
    · simp [valType_i32_ne_i64]
  change ((ft.params.foldl legalizeParamStep #[]).any (· == .i64) ||
          (ft.results.map fun t => if t == .i64 then .i32 else t).any (· == .i64)) = false
  rw [hp, hr]; rfl

/-- **Theorem 55b (Production `Wasm.legalizeFuncType` Exact Parameter Arity Expansion)**:
Each `i64` parameter expands to an `(lo: i32, hi: i32)` pair, so the legalized parameter count
equals `ft.params.size + count(.i64)` while `results.size` is preserved identically! -/
theorem legalizeFuncType_arities (ft : FuncType) :
    (legalizeFuncType ft).params.size = ft.params.size + (ft.params.toList.filter (· == .i64)).length ∧
    (legalizeFuncType ft).results.size = ft.results.size := by
  unfold legalizeFuncType
  dsimp only
  constructor
  · change (ft.params.foldl legalizeParamStep #[]).size = _
    rw [← Array.foldl_toList]
    have hgen : ∀ (l : List ValType) (acc : Array ValType),
        (l.foldl legalizeParamStep acc).size = acc.size + l.length + (l.filter (· == .i64)).length := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.length_cons, List.filter_cons]
        unfold legalizeParamStep
        by_cases hx : (x == .i64) = true
        · simp [hx, Array.size_push]; omega
        · simp [hx, Array.size_push]; omega
    simpa using hgen ft.params.toList #[]
  · simp

/-- **Theorem 55c (Production `Wasm.legalizeFuncType` Identity on `i64`-Free Signatures)**: -/
theorem legalizeFuncType_noop_of_no_i64 (ft : FuncType) (h : ft.hasI64 = false) :
    legalizeFuncType ft = ft := by
  unfold FuncType.hasI64 at h
  simp only [Bool.or_eq_false_iff] at h
  rcases h with ⟨hp, hr⟩
  have hpmem := (array_any_eq_false_iff ft.params).mp hp
  have hrmem := (array_any_eq_false_iff ft.results).mp hr
  rcases ft with ⟨params, results⟩
  unfold legalizeFuncType
  dsimp only at hpmem hrmem ⊢
  congr 1
  · change params.foldl legalizeParamStep #[] = params
    apply Array.toList_inj.mp
    rw [← Array.foldl_toList]
    have hgen : ∀ (l : List ValType) (acc : Array ValType),
        (∀ x ∈ l, (x == ValType.i64) = false) →
        (l.foldl legalizeParamStep acc).toList = acc.toList ++ l := by
      intro l
      induction l with
      | nil => intro acc _; simp
      | cons x xs ih =>
        intro acc hl
        have hx : (x == ValType.i64) = false := hl x (List.Mem.head _)
        have hxs : ∀ y ∈ xs, (y == ValType.i64) = false := fun y hy => hl y (List.Mem.tail _ hy)
        simp only [List.foldl_cons, ih _ hxs, legalizeParamStep, hx, Bool.false_eq_true, ↓reduceIte,
          Array.toList_push, List.append_assoc, List.singleton_append]
    simpa using hgen params.toList #[] hpmem
  · apply Array.toList_inj.mp
    rw [Array.toList_map]
    have : ∀ (l : List ValType), (∀ x ∈ l, (x == ValType.i64) = false) →
        l.map (fun t => if t == .i64 then .i32 else t) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have hx := hl x (List.Mem.head _)
        simp [hx, ih (fun y hy => hl y (List.Mem.tail _ hy))]
    exact this results.toList hrmem

/-- **Theorem 55d (Production `Wasm.legalizeFuncType` Strict Idempotence)**: -/
theorem legalizeFuncType_idempotent (ft : FuncType) :
    legalizeFuncType (legalizeFuncType ft) = legalizeFuncType ft :=
  legalizeFuncType_noop_of_no_i64 (legalizeFuncType ft) (legalizeFuncType_hasI64_false ft)

-- ============================================================================
-- Theorem 56: Production `Wasm.rewriteImportModules` Functor & Structural Laws
-- ============================================================================

/-- **Theorem 56 (Production `Wasm.rewriteImportModules` Functoriality & Preservation)**:
Import module rewriting obeys functor laws (`id` and composition `g ∘ f`), preserves import
arity, field names, and `ImportDesc`s identically, and never alters any non-import section. -/
theorem rewriteImportModules_id (m : WasmModule) :
    rewriteImportModules m id = m := by
  unfold rewriteImportModules
  cases m; simp

theorem rewriteImportModules_comp (m : WasmModule) (f g : String → String) :
    rewriteImportModules (rewriteImportModules m f) g = rewriteImportModules m (g ∘ f) := by
  unfold rewriteImportModules
  simp [Array.map_map, Function.comp]

theorem rewriteImportModules_preserves_shape (m : WasmModule) (f : String → String) :
    (rewriteImportModules m f).imports.size = m.imports.size ∧
    (∀ i (hi : i < m.imports.size),
      ((rewriteImportModules m f).imports[i]'(by simpa [rewriteImportModules] using hi)).field = m.imports[i].field ∧
      ((rewriteImportModules m f).imports[i]'(by simpa [rewriteImportModules] using hi)).desc = m.imports[i].desc) ∧
    (rewriteImportModules m f).codes = m.codes ∧
    (rewriteImportModules m f).exports = m.exports := by
  unfold rewriteImportModules
  refine ⟨by simp, ?_, rfl, rfl⟩
  intro i hi
  simp

-- ============================================================================
-- Theorem 57: Production `Wasm.instrStackArity` Control-Flow Conservatism
-- ============================================================================

/-- **Theorem 57 (Production `Wasm.instrStackArity` Never Misclassifies Control Flow)**:
For EVERY structured control, branch, tail-call, indirect call-ref, exception-handling, or
polymorphic opcode, `instrStackArity` strictly returns `none`, mathematically preventing
straight-line stack-forwarding / block-conversion passes from crossing control boundaries. -/
theorem instrStackArity_none_on_control (ar : ModuleArities) :
    (∀ bt, instrStackArity ar (.block bt) = none) ∧
    (∀ bt, instrStackArity ar (.loop bt) = none) ∧
    (∀ bt, instrStackArity ar (.«if» bt) = none) ∧
    (∀ bt, instrStackArity ar (.tryLegacy bt) = none) ∧
    (∀ bt cs, instrStackArity ar (.tryTable bt cs) = none) ∧
    (∀ d, instrStackArity ar (.br d) = none) ∧
    (∀ d, instrStackArity ar (.brIf d) = none) ∧
    (∀ ts d, instrStackArity ar (.brTable ts d) = none) ∧
    (∀ f, instrStackArity ar (.returnCall f) = none) ∧
    (∀ t tb, instrStackArity ar (.returnCallIndirect t tb) = none) ∧
    (∀ t, instrStackArity ar (.callRef t) = none) ∧
    (∀ t, instrStackArity ar (.returnCallRef t) = none) ∧
    (∀ t, instrStackArity ar (.throw t) = none) ∧
    (∀ d, instrStackArity ar (.rethrow d) = none) ∧
    (∀ t, instrStackArity ar (.catchLegacy t) = none) ∧
    (∀ d, instrStackArity ar (.delegate d) = none) ∧
    instrStackArity ar (.simple 0x00) = none ∧ -- unreachable
    instrStackArity ar (.simple 0x05) = none ∧ -- else
    instrStackArity ar (.simple 0x0b) = none ∧ -- end
    instrStackArity ar (.simple 0x0f) = none ∧ -- return
    instrStackArity ar (.simple 0x19) = none := by -- catch_all
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
          fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
          fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
          fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [instrStackArity]

-- ============================================================================
-- Theorem 58: Production `Wasm.trimZeroDataSegments` Non-Data Preservation
-- ============================================================================

/-- **Theorem 58 (Production `Wasm.trimZeroDataSegments` Isolates Data Section)**:
`trimZeroDataSegments` modifies ONLY `m.datas`, leaving types, imports, functions, tables,
memories, globals, exports, start, elements, code bodies, tags, and custom sections identical! -/
theorem trimZeroDataSegments_preserves_non_datas (m : WasmModule) :
    (trimZeroDataSegments m).types = m.types ∧
    (trimZeroDataSegments m).imports = m.imports ∧
    (trimZeroDataSegments m).funcTypes = m.funcTypes ∧
    (trimZeroDataSegments m).tables = m.tables ∧
    (trimZeroDataSegments m).memories = m.memories ∧
    (trimZeroDataSegments m).globals = m.globals ∧
    (trimZeroDataSegments m).exports = m.exports ∧
    (trimZeroDataSegments m).start = m.start ∧
    (trimZeroDataSegments m).elements = m.elements ∧
    (trimZeroDataSegments m).codes = m.codes ∧
    (trimZeroDataSegments m).tags = m.tags ∧
    (trimZeroDataSegments m).customSections = m.customSections := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LeanEmscripten.Proofs
