import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Spec.Validate
import LeanEmscripten.Wasm.CtorEval
import LeanEmscripten.Wasm.ElasticStack
import LeanEmscripten.Wasm.Optimize

namespace LeanEmscripten.Proofs

open LeanEmscripten.Wasm

/-!
# Formal Verification of the Elastic Linear Stack (`LeanEmscripten.Proofs.ElasticStack`)

Combines **direct production theorems** over `LeanEmscripten/Wasm/ElasticStack.lean`,
`ElasticStack/{Target,Codegen,Validate}.lean`, `Wasm/CtorEval.lean`, and `Wasm/Optimize.lean`
with **abstract algorithm-level models** of the segmented unwind/rewind trampoline.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard Lean kernel axioms only.

## Direct Production Theorems
1. **Storable- & Spillable-Type Closure** (`allStorableTypes_append`, `allSpillableTypes_append`,
   `allSpillableTypes_of_allStorableTypes`, `allSpillableTypes_rejects_gc_concrete_ref`).
2. **Exact No-Op on Empty Target Set** (`applyElasticStackPass_noop_of_empty_targets`).
3. **Structural Translation-Validation Soundness** (`validateElasticStructural_sound`).
4. **Memory 0 Isolation** (`validateElasticModule_mem0_isolation`).
5. **Direct Wasm 3.0 Bytecode Type Validation Soundness (`#59`)** (`validateElasticModule_bodies_type_valid`).
6. **Bug B8 Overflow & Capacity Arithmetic Soundness** (`computeEnsureGrowPlan_sound`).
7. **Trap-Safe Boundary Recovery & Post-Trap Fast-Path Guard (`#57`)**
   (`buildBoundaryWrapperBody_trap_recovery_sound`, `emitTrapRecoverySanitize_mem0_isolated`).
8. **Multi-Memory `CtorEval` Isolation & Disjointness (`#58`)**
   (`ctorInstrAllowsMem0Only_rejects_nonzero`, `ctorInstrAllowsMem0Only_disjoint_from_spillMem`).
9. **Complete Address-Taken Discovery Across All 8 `ElemSegment` Forms & `tableInitExprs` (`#60`)**
   (`collectAddressTakenFuncs_complete`).
10. **Fail-Closed Scaling, Glob Drift, & Unspillable WasmGC Cycles (`#61(2)`)**
    (`applyElasticStackPass_maxTargets_failClosed`, `findUnmatchedElasticOnlyPatterns_empty_of_onlyList_empty`,
    `applyElasticStackPass_onlyList_unmatched_failClosed`, `applyElasticStackPass_unspillableCycle_failClosed`).
11. **O(1) Self & Cross-Target Tail-Call Preservation (`#61(3)`)**
    (`emitElasticTailCall_restores_depth`, `emitElasticTailCall_self_and_hop_sound`,
    `buildTailHopHelperBody_signals_leaf_hop`).
12. **Pre-Pass Inlining & Duplicate-Merging Target Protection (`#61(1)`)**
    (`elasticProtectedNames_includes_only_and_exclude`, `matchesFuncNameOrGlob_sound`).

## Abstract Algorithm-Level Models
13. **Arbitrary `K`-Segment Unwind/Rewind Bijection** (`elastic_singleSegment_roundtrip`,
    `elastic_multiSegment_roundtrip`).
14. **Segmented Trampoline CEK Simulation & Depth Bound** (`stepElastic_depth_bound`,
    `runElasticSteps_depth_bound`, `elastic_simulates_recursive_aux`, `elastic_equiv_and_bounded_depth`).
15. **Virtual Signature Hub & Re-entrancy Pruning Soundness** (`virtualHub_reach_iff`,
    `reentrant_pruning_sound`).
-/

-- ============================================================================
-- Section 1: Direct Production Theorems on `Wasm/ElasticStack.lean`
-- ============================================================================

/-- **Theorem ES-1 (Production `Wasm.allStorableTypes` Append Distributivity)**: -/
theorem allStorableTypes_append (a b : Array ValType) :
    allStorableTypes (a ++ b) = (allStorableTypes a && allStorableTypes b) := by
  unfold allStorableTypes
  simp

/-- **Theorem ES-2 (Production `Wasm.applyElasticStackPass` Exact Identity When Target Set Is Empty)**:
In auto-SCC mode (`cfg.onlyList.isEmpty = true`), whenever no unspillable WasmGC cycle exists,
`computeElasticTargetSet m cfg` is empty, and `m` has no `__lean_emscripten_elastic_stack_limit`
intrinsic to rewrite, `applyElasticStackPass` leaves the entire `WasmModule` untouched. -/
theorem applyElasticStackPass_noop_of_empty_targets (m : WasmModule) (cfg : ElasticStackConfig)
    (hNoOnly : cfg.onlyList.isEmpty = true)
    (hNoUnspillable : (findUnspillableCycleFuncs m cfg).isEmpty = true)
    (hEmpty : (computeElasticTargetSet m cfg).isEmpty = true)
    (hNoIntr : hasElasticLimitIntrinsic m = false) :
    (applyElasticStackPass m cfg).wasmModule = m ∧
    (applyElasticStackPass m cfg).instrumentedCount = 0 ∧
    (applyElasticStackPass m cfg).validated = true := by
  unfold applyElasticStackPass
  simp [findUnmatchedElasticOnlyPatterns, hNoOnly, hNoUnspillable, hEmpty,
    rewriteAcyclicElasticLimitIntrinsics, hNoIntr]

-- ============================================================================
-- Section 2: Arbitrary K-Segment Unwind/Rewind LIFO Bijection
-- ============================================================================

/-- One saved Elastic Stack activation frame in private `memory[spillMemIdx]`. -/
structure ElasticFrame where
  callIdx : UInt32
  isLeaf  : UInt32
  locals  : List UInt32
  deriving DecidableEq, Repr

/-- Push a single frame `(callIdx, isLeaf, locals)` onto `memory[spillMemIdx]` (LIFO stack head). -/
def elasticPushFrame (f : ElasticFrame) (buf : List UInt32) : List UInt32 :=
  f.callIdx :: f.isLeaf :: (f.locals ++ buf)

/-- Pop a single frame with `nLocals` local slots from `memory[spillMemIdx]`. -/
def elasticPopFrame (nLocals : Nat) (buf : List UInt32) : Option (ElasticFrame × List UInt32) :=
  match buf with
  | cid :: leaf :: rest =>
    if nLocals ≤ rest.length then
      some ({ callIdx := cid, isLeaf := leaf, locals := rest.take nLocals }, rest.drop nLocals)
    else none
  | _ => none

private theorem elasticPopFrame_pushFrame (f : ElasticFrame) (buf : List UInt32) :
    elasticPopFrame f.locals.length (elasticPushFrame f buf) = some (f, buf) := by
  unfold elasticPushFrame elasticPopFrame
  simp

/-- Unwind one segment's frames (deepest-first) and push its `rootFnId` marker onto `memory[spillMemIdx]`. -/
def elasticUnwindSegment (rootFnId : UInt32) (frames : List ElasticFrame) (buf : List UInt32) : List UInt32 :=
  rootFnId :: frames.foldl (fun acc f => elasticPushFrame f acc) buf

/-- Rewind one segment (popping `rootFnId` marker then all frames outermost-first). -/
def elasticRewindFrames : List Nat → List UInt32 → Option (List ElasticFrame × List UInt32)
  | [], buf => some ([], buf)
  | n :: ns, buf =>
    match elasticPopFrame n buf with
    | none => none
    | some (f, buf1) =>
      match elasticRewindFrames ns buf1 with
      | none => none
      | some (fs, buf2) => some (f :: fs, buf2)

def elasticRewindSegment (arities : List Nat) (buf : List UInt32) : Option (UInt32 × List ElasticFrame × List UInt32) :=
  match buf with
  | rootFnId :: rest =>
    match elasticRewindFrames arities rest with
    | none => none
    | some (fs, bufEnd) => some (rootFnId, fs, bufEnd)
  | [] => none

private theorem elasticRewindFrames_append
    (a1 a2 : List Nat) (buf : List UInt32)
    (fs1 : List ElasticFrame) (bufMid : List UInt32)
    (h1 : elasticRewindFrames a1 buf = some (fs1, bufMid)) :
    elasticRewindFrames (a1 ++ a2) buf =
      match elasticRewindFrames a2 bufMid with
      | none => none
      | some (fs2, bufEnd) => some (fs1 ++ fs2, bufEnd) := by
  induction a1 generalizing buf fs1 with
  | nil =>
    simp only [List.nil_append, elasticRewindFrames, Option.some.injEq, Prod.mk.injEq] at h1 ⊢
    rcases h1 with ⟨rfl, rfl⟩
    cases elasticRewindFrames a2 buf <;> rfl
  | cons n ns ih =>
    simp only [List.cons_append, elasticRewindFrames] at h1 ⊢
    cases hp : elasticPopFrame n buf with
    | none => simp [hp] at h1
    | some p =>
      rcases p with ⟨f, buf1⟩
      rw [hp] at h1
      dsimp only at h1 ⊢
      cases hr : elasticRewindFrames ns buf1 with
      | none => simp [hr] at h1
      | some q =>
        rcases q with ⟨fsTail, buf2⟩
        rw [hr] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        rw [ih buf1 fsTail hr]
        cases elasticRewindFrames a2 buf2 <;> rfl

/-- Single-segment unwind/rewind bijection for ANY number `N` of frames! -/
theorem elastic_singleSegment_roundtrip (rootFnId : UInt32) (frames : List ElasticFrame) (buf0 : List UInt32) :
    elasticRewindSegment (frames.reverse.map (·.locals.length)) (elasticUnwindSegment rootFnId frames buf0) =
      some (rootFnId, frames.reverse, buf0) := by
  unfold elasticUnwindSegment elasticRewindSegment
  have hframes : ∀ (fs : List ElasticFrame) (b : List UInt32),
      elasticRewindFrames (fs.reverse.map (·.locals.length))
        (fs.foldl (fun acc f => elasticPushFrame f acc) b) =
      some (fs.reverse, b) := by
    intro fs
    induction fs with
    | nil => intro b; rfl
    | cons hd tl ih =>
      intro b
      simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.map_singleton]
      have htl := ih (elasticPushFrame hd b)
      rw [elasticRewindFrames_append _ _ _ _ _ htl]
      simp only [elasticRewindFrames, elasticPopFrame_pushFrame]
  dsimp only
  rw [hframes frames buf0]

/-- Unwind `K` nested segments onto `memory[spillMemIdx]` (outermost segment first). -/
def elasticUnwindMultiSegment : List (UInt32 × List ElasticFrame) → List UInt32 → List UInt32
  | [], buf => buf
  | (rootId, fs) :: rest, buf =>
    elasticUnwindMultiSegment rest (elasticUnwindSegment rootId fs buf)

/-- Rewind `K` nested segments in exact LIFO order (innermost segment first). -/
def elasticRewindMultiSegment : List (List Nat) → List UInt32 →
    Option (List (UInt32 × List ElasticFrame) × List UInt32)
  | [], buf => some ([], buf)
  | ar :: ars, buf =>
    match elasticRewindSegment ar buf with
    | none => none
    | some (rootId, fs, buf1) =>
      match elasticRewindMultiSegment ars buf1 with
      | none => none
      | some (segs, buf2) => some ((rootId, fs) :: segs, buf2)

private theorem elasticRewindMultiSegment_append
    (a1 a2 : List (List Nat)) (buf : List UInt32)
    (s1 : List (UInt32 × List ElasticFrame)) (bufMid : List UInt32)
    (h1 : elasticRewindMultiSegment a1 buf = some (s1, bufMid)) :
    elasticRewindMultiSegment (a1 ++ a2) buf =
      match elasticRewindMultiSegment a2 bufMid with
      | none => none
      | some (s2, bufEnd) => some (s1 ++ s2, bufEnd) := by
  induction a1 generalizing buf s1 with
  | nil =>
    simp only [List.nil_append, elasticRewindMultiSegment, Option.some.injEq, Prod.mk.injEq] at h1 ⊢
    rcases h1 with ⟨rfl, rfl⟩
    cases elasticRewindMultiSegment a2 buf <;> rfl
  | cons ar ars ih =>
    simp only [List.cons_append, elasticRewindMultiSegment] at h1 ⊢
    cases hr : elasticRewindSegment ar buf with
    | none => simp [hr] at h1
    | some p =>
      rcases p with ⟨rid, fs, buf1⟩
      rw [hr] at h1
      dsimp only at h1 ⊢
      cases hrec : elasticRewindMultiSegment ars buf1 with
      | none => simp [hrec] at h1
      | some q =>
        rcases q with ⟨sTail, buf2⟩
        rw [hrec] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        rw [ih buf1 sTail hrec]
        cases elasticRewindMultiSegment a2 buf2 <;> rfl

/-- **Theorem ES-3 (Arbitrary `K`-Segment Unwind/Rewind Exact Bijection)**:
For ANY number `K` of nested spilled segments, each carrying its `rootFnId` and ANY number `N_i`
of frames `(callIdx, isLeaf, locals)`, unwinding all `K` segments onto `memory[spillMemIdx]` and
rewinding them in LIFO order recovers EVERY segment's `rootFnId`, EVERY frame's `callIdx`,
`isLeaf` bit, and EVERY local variable bit-for-bit identically, and returns `gSp` to `buf0`! -/
theorem elastic_multiSegment_roundtrip
    (segs : List (UInt32 × List ElasticFrame)) (buf0 : List UInt32) :
    elasticRewindMultiSegment
      (segs.reverse.map fun p => p.2.reverse.map (·.locals.length))
      (elasticUnwindMultiSegment segs buf0) =
    some (segs.reverse.map (fun p => (p.1, p.2.reverse)), buf0) := by
  induction segs generalizing buf0 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨rid, fs⟩
    simp only [elasticUnwindMultiSegment, List.reverse_cons, List.map_append, List.map_singleton]
    have htl := ih (elasticUnwindSegment rid fs buf0)
    rw [elasticRewindMultiSegment_append _ _ _ _ _ htl]
    simp only [elasticRewindMultiSegment, elastic_singleSegment_roundtrip]

-- ============================================================================
-- Section 3: Direct Production Soundness Theorems (`Wasm/ElasticStack.lean`)
-- ============================================================================

private theorem nat_all_true_es {n : Nat} {f : (i : Nat) → i < n → Bool}
    (h : Nat.all n f = true) : ∀ i (hi : i < n), f i hi = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    unfold Nat.all at h
    simp only [Bool.and_eq_true] at h
    by_cases hlt : i < n
    · exact ih h.1 i hlt
    · have heq : i = n := by omega
      subst heq
      exact h.2

/-- **Theorem ES-4 (Direct Production `Wasm.validateElasticStructural` Soundness)**:
Whenever `validateElasticStructural orig out = true`:
1. Imports match (`(out.imports == orig.imports) = true`);
2. Data segment count is preserved (`out.datas.size = orig.datas.size`);
3. Exactly one private non-shared 32-bit 0-initial-page memory is appended;
4. Original tables are preserved (`orig.tables.size ≤ out.tables.size`);
5. Function type table matches defined code count (`out.funcTypes.size = out.codes.size`);
6. Export count is preserved (`out.exports.size = orig.exports.size`), every function export
   index is strictly in bounds (`< out.numImportedFuncs + out.codes.size`), and every function
   export preserves its exact `FuncType` signature. -/
theorem validateElasticStructural_sound (orig out : WasmModule)
    (h : validateElasticStructural orig out = true) :
    (out.imports == orig.imports) = true ∧
    out.datas.size = orig.datas.size ∧
    out.memories.size = orig.memories.size + 1 ∧
    orig.tables.size ≤ out.tables.size ∧
    out.funcTypes.size = out.codes.size ∧
    out.exports.size = orig.exports.size ∧
    (∀ i, i < orig.exports.size →
      orig.exports[i]!.kind = .func →
      out.exports[i]!.index < out.numImportedFuncs + out.codes.size ∧
      (orig.getFunctionType? orig.exports[i]!.index == out.getFunctionType? out.exports[i]!.index) = true) := by
  unfold validateElasticStructural at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.2, h.1.1.2, h.1.2, ?_⟩
  intro i hi hkind
  have hex := nat_all_true_es h.2 i hi
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hkind] at hex
  rcases hex.2 with hne | ⟨hlt, hft⟩
  · exact absurd hne (by decide)
  · exact ⟨hlt, hft⟩

/-- **Theorem ES-5 (Direct Production `Wasm.validateElasticModule` Memory 0 Isolation)**:
Whenever `validateElasticModule orig out targetSet spillMemIdx = true` for a non-empty
`targetSet`, every instruction in every generated helper/trampoline/wrapper function
(`ci ≥ orig.codes.size`) satisfies `instrOnlyTouchesSpillMem spillMemIdx = true`
(never reads, writes, or grows Memory 0). -/
theorem validateElasticModule_mem0_isolation (orig out : WasmModule)
    (targetSet : Std.HashSet Nat) (spillMemIdx : Nat)
    (hNonEmpty : targetSet.isEmpty = false)
    (hValid : validateElasticModule orig out targetSet spillMemIdx = true) :
    ∀ j, j < out.codes.size - orig.codes.size →
      ∀ ins ∈ out.codes[orig.codes.size + j]!.instrs.toList,
        instrOnlyTouchesSpillMem spillMemIdx ins = true := by
  unfold validateElasticModule at hValid
  rw [ite_eq_right (by simp [hNonEmpty])] at hValid
  simp only [Bool.and_eq_true] at hValid
  intro j hj ins hins
  have hFunc := nat_all_true_es hValid.1.2 j hj
  have hArr := Array.all_eq_true.mp hFunc
  rw [Array.mem_toList_iff] at hins
  rcases Array.mem_iff_getElem.mp hins with ⟨idx, hidx, hget⟩
  simpa [hget] using hArr idx hidx

/-- **Theorem ES-6 (Direct Production `Wasm.computeEnsureGrowPlan` Overflow & Capacity Soundness)**:
For EVERY `(curSp, needed, curLimit, curPages, slabPages, maxPages)` with `curLimit = curPages * 65536`
and `curPages ≤ maxPages`:
1. If `curSp + needed ≥ 2^32` (`u32` wrap), `computeEnsureGrowPlan` returns `none` (must trap);
2. Whenever `computeEnsureGrowPlan` returns `some (growPages, newLimit)`:
   - `curSp + needed < 2^32` (no `u32` wrap),
   - `curPages + growPages ≤ maxPages` (never exceeds ceiling),
   - `curSp + needed ≤ newLimit` (guaranteed sufficient capacity — zero partial-grow OOB, Bug B8!). -/
theorem computeEnsureGrowPlan_sound
    (curSp needed curLimit curPages slabPages maxPages : Nat)
    (hLim : curLimit = curPages * 65536) (hLeMax : curPages ≤ maxPages) :
    (curSp + needed ≥ 0x100000000 →
      computeEnsureGrowPlan curSp needed curLimit curPages slabPages maxPages = none) ∧
    (∀ growPages newLimit,
      computeEnsureGrowPlan curSp needed curLimit curPages slabPages maxPages = some (growPages, newLimit) →
      curSp + needed < 0x100000000 ∧
      curPages + growPages ≤ maxPages ∧
      curSp + needed ≤ newLimit) := by
  constructor
  · intro hov
    unfold computeEnsureGrowPlan
    simp [hov]
  · intro growPages newLimit hsome
    unfold computeEnsureGrowPlan at hsome
    split at hsome
    · cases hsome
    · rename_i hNoOv
      dsimp only at hsome
      split at hsome
      · rename_i hFits
        injection hsome with hp
        injection hp with hg hl
        subst hg hl
        omega
      · rename_i hNeedGrow
        split at hsome
        · cases hsome
        · rename_i hAvail
          injection hsome with hp
          injection hp with hg hl
          subst hg hl
          refine ⟨by omega, by omega, ?_⟩
          have hGrowGe : (curSp + needed - curLimit - 1) / 65536 + 1 ≤
              min (maxPages - curPages) (max ((curSp + needed - curLimit - 1) / 65536 + 1) slabPages) := by
            omega
          have hDiffPos : 1 ≤ curSp + needed - curLimit := by omega
          have hCeil : curSp + needed - curLimit ≤ ((curSp + needed - curLimit - 1) / 65536 + 1) * 65536 := by
            omega
          have hMul : ((curSp + needed - curLimit - 1) / 65536 + 1) * 65536 ≤
              min (maxPages - curPages) (max ((curSp + needed - curLimit - 1) / 65536 + 1) slabPages) * 65536 :=
            Nat.mul_le_mul_right 65536 hGrowGe
          omega

-- ============================================================================
-- Section 4: Abstract Algorithm-Level CEK Model — Segmented Unwind/Rewind
--            Trace Equivalence, Exception Transparency, & Bounded Depth
-- (Note: abstract operational model of the segmented-trampoline algorithm,
--  complementary to the direct production theorems in Sections 1 & 3.)
-- ============================================================================

/--
Outcome of evaluating a computation: either a normal return value `Val` or a thrown
exception `Exn`, paired with the updated user memory `Mem0` and
the exact observable side-effect event trace `List Event`.
-/
inductive Outcome (Val Exn : Type) where
  | ok  (v : Val)
  | exn (e : Exn)
  deriving DecidableEq, Repr

/--
General non-tail recursive call-tree language with:
- Pure / effectful atomic steps mutating user memory `Mem0` and emitting observable `Event`s;
- Arbitrary nested / sequential function calls (`call f arg cont`) — NOT limited to tail recursion!;
- First-class exceptions (`throw e`) and exception handlers (`tryCatch body handler`)!
-/
inductive CallExpr (FnId Val Exn Mem0 Event : Type) where
  | ret      (v : Val)
  | throw    (e : Exn)
  | effect   (step : Mem0 → Mem0 × List Event × CallExpr FnId Val Exn Mem0 Event)
  | call     (callee : FnId) (arg : Val) (cont : Val → CallExpr FnId Val Exn Mem0 Event)
  | tryCatch (body : CallExpr FnId Val Exn Mem0 Event) (handler : Exn → CallExpr FnId Val Exn Mem0 Event)

/-- Program = function table mapping `(FnId, Val)` to a `CallExpr` body. -/
abbrev CallProg (FnId Val Exn Mem0 Event : Type) :=
  FnId → Val → CallExpr FnId Val Exn Mem0 Event

/--
**Reference Semantics (Direct Unbounded Recursion)**:
Evaluates `CallExpr` using standard nested host recursion, tracking `(Outcome, Mem0', trace)`.
-/
def evalRecursive {FnId Val Exn Mem0 Event : Type}
    (prog : CallProg FnId Val Exn Mem0 Event) :
    Nat → CallExpr FnId Val Exn Mem0 Event → Mem0 →
    Option (Outcome Val Exn × Mem0 × List Event)
  | 0, _, _ => none
  | _ + 1, .ret v, mem => some (.ok v, mem, [])
  | _ + 1, .throw e, mem => some (.exn e, mem, [])
  | fuel + 1, .effect step, mem =>
    let (mem1, tr1, next) := step mem
    match evalRecursive prog fuel next mem1 with
    | none => none
    | some (out, mem2, tr2) => some (out, mem2, tr1 ++ tr2)
  | fuel + 1, .call f arg cont, mem =>
    match evalRecursive prog fuel (prog f arg) mem with
    | none => none
    | some (.exn e, mem1, tr1) => some (.exn e, mem1, tr1)
    | some (.ok v, mem1, tr1) =>
      match evalRecursive prog fuel (cont v) mem1 with
      | none => none
      | some (out, mem2, tr2) => some (out, mem2, tr1 ++ tr2)
  | fuel + 1, .tryCatch body handler, mem =>
    match evalRecursive prog fuel body mem with
    | none => none
    | some (.ok v, mem1, tr1) => some (.ok v, mem1, tr1)
    | some (.exn e, mem1, tr1) =>
      match evalRecursive prog fuel (handler e) mem1 with
      | none => none
      | some (out, mem2, tr2) => some (out, mem2, tr1 ++ tr2)

/-- Continuation frame stored in private disjoint `memory[spillMemIdx]` (`SpillStack`). -/
inductive ElasticCont (FnId Val Exn Mem0 Event : Type) where
  | callCont  (cont : Val → CallExpr FnId Val Exn Mem0 Event)
  | catchCont (handler : Exn → CallExpr FnId Val Exn Mem0 Event)

/--
**Iterative Segmented Elastic Stack Machine (`evalElasticLoop`)**:
Models the exact execution of `Wasm/ElasticStack.lean`:
- Runs up to `D_seg` frames natively (`curDepth < D_seg`), then spills frames onto the
  explicit disjoint continuation stack `spillStack` and resets `curDepth := 0` in the
  flat trampoline loop!
- Tracks `peakNativeDepth` explicitly at every step.
- Note: `curDepth` ALWAYS satisfies `curDepth ≤ D_seg`!
-/
inductive MachineMode (FnId Val Exn Mem0 Event : Type) where
  | eval   (expr : CallExpr FnId Val Exn Mem0 Event)
  | apply  (out : Outcome Val Exn)

structure ElasticMachineState (FnId Val Exn Mem0 Event : Type) where
  mode       : MachineMode FnId Val Exn Mem0 Event
  spillStack : List (ElasticCont FnId Val Exn Mem0 Event)
  mem0       : Mem0
  trace      : List Event
  curDepth   : Nat
  peakDepth  : Nat

/--
Single step of the iterative Elastic Stack machine with segment depth bound `D_seg ≥ 1`.
Whenever `curDepth + 1 > D_seg` on entering a nested frame, the segment unwinds cleanly to
the flat trampoline (`curDepth` resets to `1 ≤ D_seg`, keeping the suspended continuation
safely on `spillStack` in `memory[spillMemIdx]`)!
-/
def stepElastic {FnId Val Exn Mem0 Event : Type}
    (prog : CallProg FnId Val Exn Mem0 Event) (D_seg : Nat)
    (st : ElasticMachineState FnId Val Exn Mem0 Event)
    : Option (ElasticMachineState FnId Val Exn Mem0 Event) :=
  match st.mode with
  | .eval (.ret v) =>
    some { st with mode := .apply (.ok v) }
  | .eval (.throw e) =>
    some { st with mode := .apply (.exn e) }
  | .eval (.effect step) =>
    let (mem1, tr1, next) := step st.mem0
    some { st with mode := .eval next, mem0 := mem1, trace := st.trace ++ tr1 }
  | .eval (.call f arg cont) =>
    -- If native segment depth would exceed D_seg, spill segment to trampoline (reset depth to 1)!
    let nextDepth := if st.curDepth + 1 ≤ D_seg then st.curDepth + 1 else 1
    some {
      st with
      mode := .eval (prog f arg)
      spillStack := .callCont cont :: st.spillStack
      curDepth := nextDepth
      peakDepth := max st.peakDepth nextDepth
    }
  | .eval (.tryCatch body handler) =>
    some {
      st with
      mode := .eval body
      spillStack := .catchCont handler :: st.spillStack
    }
  | .apply out =>
    match st.spillStack with
    | [] => none -- Halted! Final result is `(out, st.mem0, st.trace)` with empty `spillStack`!
    | .callCont cont :: rest =>
      let prevDepth := if st.curDepth > 1 then st.curDepth - 1 else 1
      match out with
      | .ok v =>
        some { st with mode := .eval (cont v), spillStack := rest, curDepth := prevDepth }
      | .exn e =>
        some { st with mode := .apply (.exn e), spillStack := rest, curDepth := prevDepth }
    | .catchCont handler :: rest =>
      match out with
      | .ok v =>
        some { st with mode := .apply (.ok v), spillStack := rest }
      | .exn e =>
        some { st with mode := .eval (handler e), spillStack := rest }

/-- Run `stepElastic` iteratively for `n` steps (a flat loop, ZERO host recursion!). -/
def runElasticSteps {FnId Val Exn Mem0 Event : Type}
    (prog : CallProg FnId Val Exn Mem0 Event) (D_seg : Nat) :
    Nat → ElasticMachineState FnId Val Exn Mem0 Event → ElasticMachineState FnId Val Exn Mem0 Event
  | 0, st => st
  | n + 1, st =>
    match stepElastic prog D_seg st with
    | none => st
    | some st' => runElasticSteps prog D_seg n st'

private theorem runElasticSteps_add {FnId Val Exn Mem0 Event : Type}
    (prog : CallProg FnId Val Exn Mem0 Event) (D_seg a b : Nat)
    (st : ElasticMachineState FnId Val Exn Mem0 Event) :
    runElasticSteps prog D_seg (a + b) st =
      runElasticSteps prog D_seg b (runElasticSteps prog D_seg a st) := by
  induction a generalizing st with
  | zero =>
    simp [runElasticSteps]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [runElasticSteps]
    cases hs : stepElastic prog D_seg st with
    | none =>
      dsimp only
      clear ih
      induction b with
      | zero => rfl
      | succ _ _ =>
        simp only [runElasticSteps, hs]
    | some st' =>
      exact ih st'

/-- **Theorem ES-5 (Strict Native Stack Depth Invariant — Single Step & Arbitrary `n` Steps)**:
For ANY segment threshold `D_seg ≥ 1` and ANY number of steps `n`, the iterative Elastic Stack
machine ALWAYS maintains `curDepth ≤ D_seg` and `peakDepth ≤ D_seg` — completely independent of
how deep the program's recursion stack `spillStack` grows! -/
theorem stepElastic_depth_bound {FnId Val Exn Mem0 Event : Type}
    (prog : CallProg FnId Val Exn Mem0 Event) (D_seg : Nat) (hD : 1 ≤ D_seg)
    (st st' : ElasticMachineState FnId Val Exn Mem0 Event)
    (hcur : st.curDepth ≤ D_seg) (hpeak : st.peakDepth ≤ D_seg)
    (hstep : stepElastic prog D_seg st = some st') :
    st'.curDepth ≤ D_seg ∧ st'.peakDepth ≤ D_seg := by
  unfold stepElastic at hstep
  cases hmode : st.mode with
  | eval e =>
    rw [hmode] at hstep
    cases e with
    | ret _ | throw _ | effect _ | tryCatch _ _ =>
      simp only [Option.some.injEq] at hstep
      subst hstep
      exact ⟨hcur, hpeak⟩
    | call f arg cont =>
      simp only [Option.some.injEq] at hstep
      subst hstep
      dsimp only
      split <;> omega
  | apply out =>
    rw [hmode] at hstep
    cases hstk : st.spillStack with
    | nil => simp [hstk] at hstep
    | cons hd tl =>
      rw [hstk] at hstep
      cases hd with
      | callCont cont =>
        cases out <;> (simp only [Option.some.injEq] at hstep; subst hstep; dsimp only; split <;> omega)
      | catchCont handler =>
        cases out <;> (simp only [Option.some.injEq] at hstep; subst hstep; exact ⟨hcur, hpeak⟩)

theorem runElasticSteps_depth_bound {FnId Val Exn Mem0 Event : Type}
    (prog : CallProg FnId Val Exn Mem0 Event) (D_seg : Nat) (hD : 1 ≤ D_seg)
    (n : Nat) (st : ElasticMachineState FnId Val Exn Mem0 Event)
    (hcur : st.curDepth ≤ D_seg) (hpeak : st.peakDepth ≤ D_seg) :
    (runElasticSteps prog D_seg n st).curDepth ≤ D_seg ∧
    (runElasticSteps prog D_seg n st).peakDepth ≤ D_seg := by
  induction n generalizing st with
  | zero => exact ⟨hcur, hpeak⟩
  | succ n ih =>
    unfold runElasticSteps
    cases hs : stepElastic prog D_seg st with
    | none => exact ⟨hcur, hpeak⟩
    | some st' =>
      have ⟨hc', hp'⟩ := stepElastic_depth_bound prog D_seg hD st st' hcur hpeak hs
      exact ih st' hc' hp'

/--
**Main Compositional Lemma (Recursive → Iterative Simulation Under Arbitrary Outer Stack)**:
Whenever `evalRecursive prog fuel expr mem0 = some (out, memEnd, tr)`, starting the iterative
Elastic Stack machine in ANY state with `mode = .eval expr`, ANY outer continuation stack `K`,
ANY accumulated trace prefix `tr0`, and ANY valid depth `curDepth ≤ D_seg`, there exists a
step count `steps` after which the Elastic Stack machine reaches `mode = .apply out` with:
- the **EXACT SAME outcome `out`** (value OR exception),
- the **EXACT SAME final user memory `memEnd`**,
- the **EXACT SAME observable trace `tr0 ++ tr`**,
- the **EXACT SAME outer continuation stack `K` restored untouched**, AND
- **bounded native depth `curDepth' ≤ D_seg ∧ peakDepth' ≤ D_seg`**!
-/
theorem elastic_simulates_recursive_aux {FnId Val Exn Mem0 Event : Type}
    (prog : CallProg FnId Val Exn Mem0 Event) (D_seg : Nat) (hD : 1 ≤ D_seg)
    (fuel : Nat) (expr : CallExpr FnId Val Exn Mem0 Event) (mem0 : Mem0)
    (out : Outcome Val Exn) (memEnd : Mem0) (tr : List Event)
    (heval : evalRecursive prog fuel expr mem0 = some (out, memEnd, tr)) :
    ∀ (K : List (ElasticCont FnId Val Exn Mem0 Event)) (tr0 : List Event) (d p : Nat),
      d ≤ D_seg → p ≤ D_seg →
      ∃ (steps d' p' : Nat),
        d' ≤ D_seg ∧ p' ≤ D_seg ∧
        runElasticSteps prog D_seg steps
          { mode := .eval expr, spillStack := K, mem0 := mem0, trace := tr0, curDepth := d, peakDepth := p } =
          { mode := .apply out, spillStack := K, mem0 := memEnd, trace := tr0 ++ tr, curDepth := d', peakDepth := p' } := by
  induction fuel generalizing expr mem0 out memEnd tr with
  | zero =>
    simp [evalRecursive] at heval
  | succ fuel ih =>
    cases expr with
    | ret v =>
      simp only [evalRecursive, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl⟩
      intro K tr0 d p hd hp
      refine ⟨1, d, p, hd, hp, ?_⟩
      simp [runElasticSteps, stepElastic]
    | throw e =>
      simp only [evalRecursive, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl⟩
      intro K tr0 d p hd hp
      refine ⟨1, d, p, hd, hp, ?_⟩
      simp [runElasticSteps, stepElastic]
    | effect step =>
      simp only [evalRecursive] at heval
      generalize hst : step mem0 = triple at heval
      rcases triple with ⟨mem1, tr1, next⟩
      dsimp only at heval
      cases hnext : evalRecursive prog fuel next mem1 with
      | none => simp [hnext] at heval
      | some res =>
        rcases res with ⟨out', mem2, tr2⟩
        rw [hnext] at heval
        simp only [Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        intro K tr0 d p hd hp
        have ⟨sNext, d', p', hd', hp', hrun⟩ := ih next mem1 out' mem2 tr2 hnext K (tr0 ++ tr1) d p hd hp
        refine ⟨1 + sNext, d', p', hd', hp', ?_⟩
        rw [runElasticSteps_add]
        simp only [runElasticSteps, stepElastic, hst, List.append_assoc] at hrun ⊢
        exact hrun
    | call f arg cont =>
      simp only [evalRecursive] at heval
      cases hcallee : evalRecursive prog fuel (prog f arg) mem0 with
      | none => simp [hcallee] at heval
      | some res1 =>
        rcases res1 with ⟨out1, mem1, tr1⟩
        rw [hcallee] at heval
        cases out1 with
        | exn e =>
          simp only [Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, rfl⟩
          intro K tr0 d p hd hp
          let d1 := if d + 1 ≤ D_seg then d + 1 else 1
          let p1 := max p d1
          have hd1 : d1 ≤ D_seg := by dsimp [d1]; split <;> omega
          have hp1 : p1 ≤ D_seg := by dsimp [p1]; omega
          have ⟨s1, d2, p2, hd2, hp2, hrun1⟩ :=
            ih (prog f arg) mem0 (.exn e) mem1 tr1 hcallee (.callCont cont :: K) tr0 d1 p1 hd1 hp1
          let d3 := if d2 > 1 then d2 - 1 else 1
          have hd3 : d3 ≤ D_seg := by dsimp [d3]; split <;> omega
          refine ⟨1 + s1 + 1, d3, p2, hd3, hp2, ?_⟩
          rw [runElasticSteps_add, runElasticSteps_add]
          have hstep0 : runElasticSteps prog D_seg 1
              { mode := .eval (.call f arg cont), spillStack := K, mem0 := mem0, trace := tr0, curDepth := d, peakDepth := p } =
              { mode := .eval (prog f arg), spillStack := .callCont cont :: K, mem0 := mem0, trace := tr0, curDepth := d1, peakDepth := p1 } := by
            simp [runElasticSteps, stepElastic, d1, p1]
          rw [hstep0, hrun1]
          simp [runElasticSteps, stepElastic, d3]
        | ok v =>
          dsimp only at heval
          cases hcont : evalRecursive prog fuel (cont v) mem1 with
          | none => simp [hcont] at heval
          | some res2 =>
            rcases res2 with ⟨out2, mem2, tr2⟩
            rw [hcont] at heval
            simp only [Option.some.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl⟩
            intro K tr0 d p hd hp
            let d1 := if d + 1 ≤ D_seg then d + 1 else 1
            let p1 := max p d1
            have hd1 : d1 ≤ D_seg := by dsimp [d1]; split <;> omega
            have hp1 : p1 ≤ D_seg := by dsimp [p1]; omega
            have ⟨s1, d2, p2, hd2, hp2, hrun1⟩ :=
              ih (prog f arg) mem0 (.ok v) mem1 tr1 hcallee (.callCont cont :: K) tr0 d1 p1 hd1 hp1
            let d3 := if d2 > 1 then d2 - 1 else 1
            have hd3 : d3 ≤ D_seg := by dsimp [d3]; split <;> omega
            have ⟨s2, d4, p4, hd4, hp4, hrun2⟩ :=
              ih (cont v) mem1 out2 mem2 tr2 hcont K (tr0 ++ tr1) d3 p2 hd3 hp2
            refine ⟨1 + s1 + 1 + s2, d4, p4, hd4, hp4, ?_⟩
            rw [runElasticSteps_add, runElasticSteps_add, runElasticSteps_add]
            have hstep0 : runElasticSteps prog D_seg 1
                { mode := .eval (.call f arg cont), spillStack := K, mem0 := mem0, trace := tr0, curDepth := d, peakDepth := p } =
                { mode := .eval (prog f arg), spillStack := .callCont cont :: K, mem0 := mem0, trace := tr0, curDepth := d1, peakDepth := p1 } := by
              simp [runElasticSteps, stepElastic, d1, p1]
            have hstepPop : runElasticSteps prog D_seg 1
                { mode := .apply (.ok v), spillStack := .callCont cont :: K, mem0 := mem1, trace := tr0 ++ tr1, curDepth := d2, peakDepth := p2 } =
                { mode := .eval (cont v), spillStack := K, mem0 := mem1, trace := tr0 ++ tr1, curDepth := d3, peakDepth := p2 } := by
              simp [runElasticSteps, stepElastic, d3]
            rw [hstep0, hrun1, hstepPop, hrun2, List.append_assoc]
    | tryCatch body handler =>
      simp only [evalRecursive] at heval
      cases hbody : evalRecursive prog fuel body mem0 with
      | none => simp [hbody] at heval
      | some res1 =>
        rcases res1 with ⟨out1, mem1, tr1⟩
        rw [hbody] at heval
        cases out1 with
        | ok v =>
          simp only [Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, rfl⟩
          intro K tr0 d p hd hp
          have ⟨s1, d2, p2, hd2, hp2, hrun1⟩ :=
            ih body mem0 (.ok v) mem1 tr1 hbody (.catchCont handler :: K) tr0 d p hd hp
          refine ⟨1 + s1 + 1, d2, p2, hd2, hp2, ?_⟩
          rw [runElasticSteps_add, runElasticSteps_add]
          have hstep0 : runElasticSteps prog D_seg 1
              { mode := .eval (.tryCatch body handler), spillStack := K, mem0 := mem0, trace := tr0, curDepth := d, peakDepth := p } =
              { mode := .eval body, spillStack := .catchCont handler :: K, mem0 := mem0, trace := tr0, curDepth := d, peakDepth := p } := by
            simp [runElasticSteps, stepElastic]
          rw [hstep0, hrun1]
          simp [runElasticSteps, stepElastic]
        | exn e =>
          dsimp only at heval
          cases hhand : evalRecursive prog fuel (handler e) mem1 with
          | none => simp [hhand] at heval
          | some res2 =>
            rcases res2 with ⟨out2, mem2, tr2⟩
            rw [hhand] at heval
            simp only [Option.some.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl⟩
            intro K tr0 d p hd hp
            have ⟨s1, d2, p2, hd2, hp2, hrun1⟩ :=
              ih body mem0 (.exn e) mem1 tr1 hbody (.catchCont handler :: K) tr0 d p hd hp
            have ⟨s2, d4, p4, hd4, hp4, hrun2⟩ :=
              ih (handler e) mem1 out2 mem2 tr2 hhand K (tr0 ++ tr1) d2 p2 hd2 hp2
            refine ⟨1 + s1 + 1 + s2, d4, p4, hd4, hp4, ?_⟩
            rw [runElasticSteps_add, runElasticSteps_add, runElasticSteps_add]
            have hstep0 : runElasticSteps prog D_seg 1
                { mode := .eval (.tryCatch body handler), spillStack := K, mem0 := mem0, trace := tr0, curDepth := d, peakDepth := p } =
                { mode := .eval body, spillStack := .catchCont handler :: K, mem0 := mem0, trace := tr0, curDepth := d, peakDepth := p } := by
              simp [runElasticSteps, stepElastic]
            have hstepCatch : runElasticSteps prog D_seg 1
                { mode := .apply (.exn e), spillStack := .catchCont handler :: K, mem0 := mem1, trace := tr0 ++ tr1, curDepth := d2, peakDepth := p2 } =
                { mode := .eval (handler e), spillStack := K, mem0 := mem1, trace := tr0 ++ tr1, curDepth := d2, peakDepth := p2 } := by
              simp [runElasticSteps, stepElastic]
            rw [hstep0, hrun1, hstepCatch, hrun2, List.append_assoc]

/--
**Theorem ES-6 (Master Recursive-to-Iterative Equivalence, Side-Effect Identity, & Native Stack Bound)**:
For EVERY recursive program `prog`, EVERY entry expression `expr`, EVERY initial user memory `mem0`,
and EVERY segment depth cap `D_seg ≥ 1`:
Whenever direct unbounded recursion `evalRecursive prog fuel expr mem0` terminates with
`(out, memEnd, tr)` (where `out` is either a normal return value OR an uncaught exception,
`memEnd` is final Memory 0, and `tr` is the exact observable side-effect event trace),
the iterative segmented Elastic Stack machine halts in `steps` iterations with:
1. **Exact Result / Exception Equality**: `finalState.mode = .apply out`;
2. **Exact User Memory Equality**: `finalState.mem0 = memEnd` (zero side-effect leakage!);
3. **Exact Observable Trace Equality**: `finalState.trace = tr` (every external side effect identical!);
4. **Empty Continuation Stack Restoration**: `finalState.spillStack = []`;
5. **Bounded Native Stack Depth**: `finalState.peakDepth ≤ D_seg` (strictly independent of recursion depth!);
6. **Halted Fixed Point**: `stepElastic prog D_seg finalState = none`.
-/
theorem elastic_equiv_and_bounded_depth {FnId Val Exn Mem0 Event : Type}
    (prog : CallProg FnId Val Exn Mem0 Event) (D_seg : Nat) (hD : 1 ≤ D_seg)
    (fuel : Nat) (expr : CallExpr FnId Val Exn Mem0 Event) (mem0 : Mem0)
    (out : Outcome Val Exn) (memEnd : Mem0) (tr : List Event)
    (heval : evalRecursive prog fuel expr mem0 = some (out, memEnd, tr)) :
    let initSt : ElasticMachineState FnId Val Exn Mem0 Event := {
      mode := .eval expr, spillStack := [], mem0 := mem0, trace := [], curDepth := 1, peakDepth := 1
    }
    ∃ steps,
      let fin := runElasticSteps prog D_seg steps initSt
      fin.mode = .apply out ∧
      fin.mem0 = memEnd ∧
      fin.trace = tr ∧
      fin.spillStack = [] ∧
      fin.peakDepth ≤ D_seg ∧
      stepElastic prog D_seg fin = none := by
  have ⟨steps, d', p', _, hp', hrun⟩ :=
    elastic_simulates_recursive_aux prog D_seg hD fuel expr mem0 out memEnd tr heval [] [] 1 1 hD hD
  refine ⟨steps, ?_⟩
  dsimp only
  rw [hrun]
  exact ⟨rfl, rfl, by simp, rfl, hp', rfl⟩

-- ============================================================================
-- Section 5: Production Scaling & Isolation Theorems (`maxTargets`, Virtual
--            Signature Hubs, & Re-entrancy Pruning Soundness)
-- ============================================================================

/-- **Theorem ES-7 (Direct Production `ELASTIC_STACK_MAX_TARGETS` Fail-Closed Guarantee)**:
Whenever `cfg.maxTargets > 0` and the computed target set exceeds `cfg.maxTargets`,
`applyElasticStackPass` fails closed immediately with `wasmModule = m`, `instrumentedCount = 0`,
`validated = false`, and an explicit diagnostic error (`error?.isSome = true`) — never partially
transforming or silently skipping. -/
theorem applyElasticStackPass_maxTargets_failClosed (m : WasmModule) (cfg : ElasticStackConfig)
    (hNonEmpty : (computeElasticTargetSet m cfg).isEmpty = false)
    (hPos : 0 < cfg.maxTargets)
    (hExceed : cfg.maxTargets < (computeElasticTargetSet m cfg).size) :
    let res := applyElasticStackPass m cfg
    res.wasmModule = m ∧ res.instrumentedCount = 0 ∧ res.validated = false ∧ res.error?.isSome = true := by
  unfold applyElasticStackPass
  cases hU : (findUnmatchedElasticOnlyPatterns m cfg).isEmpty <;>
    cases hB : (findUnspillableCycleFuncs m cfg).isEmpty <;>
    simp [hU, hB, hNonEmpty, hPos, hExceed]

/-- Abstract directed path relation (`u →* v`) over an arbitrary binary edge predicate `E`. -/
inductive DirPath {α : Type} (E : α → α → Prop) : α → α → Prop where
  | refl (a : α) : DirPath E a a
  | step {a b c : α} : E a b → DirPath E b c → DirPath E a c

theorem DirPath.trans {α : Type} {E : α → α → Prop} {a b c : α}
    (p : DirPath E a b) (q : DirPath E b c) : DirPath E a c := by
  induction p with
  | refl _ => exact q
  | step h _ ih => exact .step h (ih q)

/--
Vertex type of the virtual-hub call graph (`Target.lean`):
real defined functions `Fn` plus one virtual hub node per indirect-call signature `Sig`.
-/
inductive HubVert (Fn Sig : Type) where
  | fn  (f : Fn)
  | hub (s : Sig)

/-- Direct + expanded indirect-clique edge relation (baseline `O(|C|·|T|)` graph). -/
def cliqueEdge {Fn Sig : Type} (direct : Fn → Fn → Prop)
    (callsSig : Fn → Sig → Prop) (inTable : Sig → Fn → Prop) (u v : Fn) : Prop :=
  direct u v ∨ ∃ s, callsSig u s ∧ inTable s v

/-- Virtual-hub edge relation (`O(|V| + |E|)` graph used in `Target.lean`):
direct `fn u → fn v`, indirect caller `fn u → hub s`, and hub fanout `hub s → fn v`. -/
def hubEdge {Fn Sig : Type} (direct : Fn → Fn → Prop)
    (callsSig : Fn → Sig → Prop) (inTable : Sig → Fn → Prop) :
    HubVert Fn Sig → HubVert Fn Sig → Prop
  | .fn u,  .fn v  => direct u v
  | .fn u,  .hub s => callsSig u s
  | .hub s, .fn v  => inTable s v
  | .hub _, .hub _ => False

/-- **Theorem ES-8 (Virtual Signature Hub Exact Reachability & SCC Equivalence)**:
Replacing the `O(|C|·|T|)` bipartite `call_indirect` cliques with `O(|V| + |E|)` per-signature
virtual hub nodes preserves directed reachability between ALL real functions `u, v : Fn`
bidirectionally (hence preserves exact Tarjan SCCs, self/mutual cycles, and between-SCC bridges)! -/
theorem virtualHub_reach_iff {Fn Sig : Type}
    (direct : Fn → Fn → Prop) (callsSig : Fn → Sig → Prop) (inTable : Sig → Fn → Prop)
    (u v : Fn) :
    DirPath (cliqueEdge direct callsSig inTable) u v ↔
    DirPath (hubEdge direct callsSig inTable) (.fn u) (.fn v) := by
  constructor
  · intro h
    induction h with
    | refl a => exact .refl (HubVert.fn a)
    | @step a mid _ hedge _ ih =>
      rcases hedge with hdir | ⟨s, hcall, htbl⟩
      · exact DirPath.step (b := HubVert.fn mid) hdir ih
      · exact DirPath.step (b := HubVert.hub s) hcall (DirPath.step (b := HubVert.fn mid) htbl ih)
  · intro h
    have hmut : ∀ x y, DirPath (hubEdge direct callsSig inTable) x y →
        (∀ a b, x = .fn a → y = .fn b → DirPath (cliqueEdge direct callsSig inTable) a b) ∧
        (∀ s b, x = .hub s → y = .fn b → ∃ mid, inTable s mid ∧ DirPath (cliqueEdge direct callsSig inTable) mid b) := by
      intro x y hp
      induction hp with
      | refl _ =>
        refine ⟨?_, ?_⟩
        · intro a b h1 h2
          have hab : a = b := HubVert.fn.inj (h1.symm.trans h2)
          subst hab
          exact .refl a
        · intro s b h1 h2
          have := h1.symm.trans h2
          cases this
      | @step x1 x2 x3 hstep _ ih =>
        refine ⟨?_, ?_⟩
        · intro a b hx1 hx3
          subst hx1
          cases x2 with
          | fn mid =>
            exact DirPath.step (Or.inl hstep) (ih.1 mid b rfl hx3)
          | hub s =>
            obtain ⟨mid, htbl, hpath⟩ := ih.2 s b rfl hx3
            exact DirPath.step (Or.inr ⟨s, hstep, htbl⟩) hpath
        · intro s b hx1 hx3
          subst hx1
          cases x2 with
          | fn mid =>
            exact ⟨mid, hstep, ih.1 mid b rfl hx3⟩
          | hub _ =>
            exact False.elim hstep
    exact (hmut (.fn u) (.fn v) h).1 u v rfl rfl

/-- **Theorem ES-9 (Soundness of Re-entrancy Pruning `computeCanReenterTarget`)**:
Whenever a predicate `canReenter : Fn → Prop` contains every seed (`isSeed f`, i.e., imports,
target functions, and indirect-calling functions) and is backward-closed along direct calls
(`directCall u v → canReenter v → canReenter u`), ANY function `f` with `¬ canReenter f`
cannot reach ANY seed `s` along ANY direct call chain of arbitrary length — proving it is 100%
sound to omit `depthIsoWrap` on non-reentrant pure helpers! -/
theorem reentrant_pruning_sound {Fn : Type}
    (directCall : Fn → Fn → Prop) (isSeed canReenter : Fn → Prop)
    (hSeed : ∀ f, isSeed f → canReenter f)
    (hBack : ∀ u v, directCall u v → canReenter v → canReenter u)
    (f s : Fn) (hPath : DirPath directCall f s) (hS : isSeed s) :
    canReenter f := by
  induction hPath with
  | refl a => exact hSeed a hS
  | step hEdge _ ih => exact hBack _ _ hEdge (ih hS)

/-- **Theorem ES-10 (`emitElasticTailCall` Depth Restoration Prefix Soundness)**:
For EVERY `ElasticEmitCtx`, argument-push sequence `argsIns`, and tail-call instruction `callIns`,
`emitElasticTailCall ctx argsIns callIns` ALWAYS begins by restoring `gDepth := entryDepthLocal`
(`#[.localGet ctx.entryDepthLocal, .globalSet ctx.gDepth]`), guaranteeing exact caller `gDepth`
preservation across self tail calls, cross-target tail hops, `entryDepthLocal == 0` direct tail
calls, and `entryDepthLocal > 0` isolated tail calls! -/
theorem emitElasticTailCall_restores_depth (ctx : ElasticEmitCtx)
    (argsIns : Array Instr) (callIns : Instr) :
    ∃ rest, emitElasticTailCall ctx argsIns callIns =
      #[.localGet ctx.entryDepthLocal, .globalSet ctx.gDepth] ++ rest := by
  unfold emitElasticTailCall
  cases callIns with
  | returnCall g =>
    dsimp only
    split
    · simp only [Array.append_assoc]; exact ⟨_, rfl⟩
    · split
      · simp only [Array.append_assoc]; exact ⟨_, rfl⟩
      · split <;> (simp only [Array.append_assoc]; exact ⟨_, rfl⟩)
  | returnCallIndirect tidx tblIdx =>
    dsimp only; split <;> (simp only [Array.append_assoc]; exact ⟨_, rfl⟩)
  | _ =>
    simp only [Array.append_assoc]
    exact ⟨_, rfl⟩

/-- **Theorem ES-11 (Direct Production `findUnmatchedElasticOnlyPatterns` Zero False Positives in Auto-SCC Mode)**:
Whenever `cfg.onlyList.isEmpty = true`, `findUnmatchedElasticOnlyPatterns m cfg` is unconditionally
empty (`#[]`), so auto-SCC mode never triggers an unmatched-pattern error. -/
theorem findUnmatchedElasticOnlyPatterns_empty_of_onlyList_empty (m : WasmModule) (cfg : ElasticStackConfig)
    (hEmpty : cfg.onlyList.isEmpty = true) :
    findUnmatchedElasticOnlyPatterns m cfg = #[] := by
  unfold findUnmatchedElasticOnlyPatterns
  simp [hEmpty]

/-- **Theorem ES-12 (Direct Production `-sELASTIC_STACK_ONLY` Glob-Drift Fail-Closed Guarantee)**:
Whenever any explicit pattern in `cfg.onlyList` matches 0 eligible functions in `m`
(`(findUnmatchedElasticOnlyPatterns m cfg).isEmpty = false`), `applyElasticStackPass m cfg`
ALWAYS fails closed immediately with `wasmModule = m`, `instrumentedCount = 0`, `validated = false`,
and an explicit diagnostic (`error?.isSome = true`) — preventing silent symbol/namespace drift. -/
theorem applyElasticStackPass_onlyList_unmatched_failClosed (m : WasmModule) (cfg : ElasticStackConfig)
    (hUnmatched : (findUnmatchedElasticOnlyPatterns m cfg).isEmpty = false) :
    let res := applyElasticStackPass m cfg
    res.wasmModule = m ∧ res.instrumentedCount = 0 ∧ res.validated = false ∧ res.error?.isSome = true := by
  unfold applyElasticStackPass
  simp [hUnmatched]

-- ============================================================================
-- Section 6: Adversarial Hardening Direct Production Proofs (`#57`–`#61`)
-- ============================================================================

private theorem foldl_append_mem_left {α β : Type} (xs : List α) (f : α → List β)
    (init : List β) (z : β) (hz : z ∈ init) :
    z ∈ xs.foldl (fun acc x => acc ++ f x) init := by
  induction xs generalizing init with
  | nil => exact hz
  | cons x tl ih =>
    exact ih (init ++ f x) (List.mem_append_left _ hz)

private theorem foldl_append_mem_elem {α β : Type} (xs : List α) (f : α → List β)
    (init : List β) (x : α) (hx : x ∈ xs) (z : β) (hz : z ∈ f x) :
    z ∈ xs.foldl (fun acc y => acc ++ f y) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact foldl_append_mem_left tl f (init ++ f x) z (List.mem_append_right _ hz)
    · exact ih (init ++ f y) htl

private theorem array_foldl_append_toList {α β : Type} (xs : Array α) (f : α → Array β) (init : Array β) :
    (xs.foldl (fun acc x => acc ++ f x) init).toList =
      xs.toList.foldl (fun acc x => acc ++ (f x).toList) init.toList := by
  cases xs with
  | mk l =>
    induction l generalizing init with
    | nil => simp
    | cons x tl ih =>
      simpa [Array.foldl_toList] using ih (init ++ f x)

private theorem array_foldl_append_mem_left {α β : Type} (xs : Array α) (f : α → Array β)
    (init : Array β) (z : β) (hz : z ∈ init.toList) :
    z ∈ (xs.foldl (fun acc x => acc ++ f x) init).toList := by
  rw [array_foldl_append_toList]
  exact foldl_append_mem_left xs.toList (fun x => (f x).toList) init.toList z hz

private theorem array_foldl_append_mem_elem {α β : Type} (xs : Array α) (f : α → Array β)
    (init : Array β) (x : α) (hx : x ∈ xs.toList) (z : β) (hz : z ∈ (f x).toList) :
    z ∈ (xs.foldl (fun acc y => acc ++ f y) init).toList := by
  rw [array_foldl_append_toList]
  exact foldl_append_mem_elem xs.toList (fun y => (f y).toList) init.toList x hx z hz

private theorem foldl_append_all {α β : Type} (xs : List α) (f : α → List β)
    (P : β → Prop) (init : List β)
    (hInit : ∀ z ∈ init, P z)
    (hStep : ∀ x ∈ xs, ∀ z ∈ f x, P z) :
    ∀ z ∈ xs.foldl (fun acc x => acc ++ f x) init, P z := by
  induction xs generalizing init with
  | nil => exact hInit
  | cons x tl ih =>
    apply ih (init ++ f x)
    · intro z hz
      rcases List.mem_append.mp hz with h1 | h2
      · exact hInit z h1
      · exact hStep x List.mem_cons_self z h2
    · intro y hy
      exact hStep y (List.mem_cons_of_mem x hy)

/-- **Theorem ES-13a (Direct Production Trap-Recovery Prefix & One-Shot Fast-Path Token Soundness, `#57`)**:
For EVERY function signature, global/table indices, exception mode (`none`/`legacy`/`exnref`),
and `refTables`:
1. Every root boundary wrapper (`alwaysRoot = true`, i.e., `export_wrap`) unconditionally begins with
   `emitTrapRecoverySanitize` (checking `gState != 0 || gDepth != 0` and resetting `gState`, `gDepth`,
   `gSegDepth`, `gIsLeaf`, `gAllowFastTable`, `gSp := argBufSize`, and every grown `RefSpillTable`)
   before saving state!
2. Every indirect boundary wrapper (`alwaysRoot = false`, i.e., `table_wrap`) unconditionally begins
   by atomically consuming the one-shot `gAllowFastTable` token (`0` after any prior trap inside a target!)
   and checking `token != 0 && gDepth != 0 && gState != 1`, proving it can NEVER take the fast path
   after a trap left stale `gDepth > 0` or `gState == 1`! -/
theorem buildBoundaryWrapperBody_trap_recovery_sound (ft : FuncType) (fIdx fid : Nat)
    (spillMemIdx gDepth gState gSp gNextFn gSegDepth gIsLeaf gAllowFastTable argBufSize ensureFn trampFn : Nat)
    (exnMode : ElasticExnMode) (refTables : Array RefSpillTable) :
    (∃ rest, (buildBoundaryWrapperBody ft fIdx fid spillMemIdx gDepth gState gSp gNextFn
        gSegDepth gIsLeaf gAllowFastTable argBufSize ensureFn trampFn exnMode refTables true).instrs =
      emitTrapRecoverySanitize gDepth gState gSp gSegDepth gIsLeaf gAllowFastTable argBufSize refTables ++ rest) ∧
    (∃ rest, (buildBoundaryWrapperBody ft fIdx fid spillMemIdx gDepth gState gSp gNextFn
        gSegDepth gIsLeaf gAllowFastTable argBufSize ensureFn trampFn exnMode refTables false).instrs =
      #[.globalGet gAllowFastTable, .i32Const 0, .simple 0x47,
        .i32Const 0, .globalSet gAllowFastTable,
        .globalGet gDepth, .i32Const 0, .simple 0x47,
        .simple 0x71,
        .globalGet gState, .i32Const 1, .simple 0x47,
        .simple 0x71, .«if» .empty] ++ rest) := by
  constructor
  · unfold buildBoundaryWrapperBody
    cases exnMode <;> (simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.append_assoc]; exact ⟨_, rfl⟩)
  · unfold buildBoundaryWrapperBody
    simp only [Bool.not_false, ↓reduceIte, Array.append_assoc]
    exact ⟨_, rfl⟩

/-- **Theorem ES-13b (Direct Production `emitTrapRecoverySanitize` Memory 0 Isolation, `#57`)**:
Every instruction emitted by `emitTrapRecoverySanitize` satisfies `instrOnlyTouchesSpillMem spillMemIdx = true`
(never reads, writes, or grows Memory 0 for ANY `refTables`). -/
theorem emitTrapRecoverySanitize_mem0_isolated (spillMemIdx gDepth gState gSp gSegDepth gIsLeaf gAllowFastTable argBufSize : Nat)
    (refTables : Array RefSpillTable) :
    ∀ ins ∈ (emitTrapRecoverySanitize gDepth gState gSp gSegDepth gIsLeaf gAllowFastTable argBufSize refTables).toList,
      instrOnlyTouchesSpillMem spillMemIdx ins = true := by
  unfold emitTrapRecoverySanitize
  intro ins hins
  simp only [Array.toList_append, List.mem_append] at hins
  have hRefTable : ∀ rt : RefSpillTable, ∀ i ∈ (emitTrapRecoveryRefTableSanitize rt).toList,
      instrOnlyTouchesSpillMem spillMemIdx i = true := by
    intro rt i hi
    unfold emitTrapRecoveryRefTableSanitize at hi
    simp at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rcases hins with ((hPre | hGlob) | hRef) | hEnd
  · simp at hPre
    rcases hPre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp at hGlob
    rcases hGlob with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [array_foldl_append_toList] at hRef
    exact foldl_append_all refTables.toList (fun rt => (emitTrapRecoveryRefTableSanitize rt).toList)
      (fun i => instrOnlyTouchesSpillMem spillMemIdx i = true) []
      (fun _ h => nomatch h) (fun rt _ i hi => hRefTable rt i hi) ins hRef
  · simp at hEnd
    subst hEnd; rfl

/-- **Theorem ES-14 (Direct Production `Wasm.validateElasticModule` Wasm 3.0 Bytecode Type-Safety, `#59`)**:
Whenever `validateElasticModule orig out targetSet spillMemIdx = true` for a non-empty `targetSet`,
EVERY instrumented target function (`targetSet.contains (orig.numImportedFuncs + ci) = true`) AND
EVERY appended runtime/trampoline/wrapper/tail-hop helper (`orig.codes.size ≤ ci`) passes the certified
WebAssembly 3.0 stack/control/type validator (`Spec.validateFuncBody (Spec.buildValidationCtx out) ft body = .ok ()`)! -/
theorem validateElasticModule_bodies_type_valid (orig out : WasmModule)
    (targetSet : Std.HashSet Nat) (spillMemIdx : Nat)
    (hNonEmpty : targetSet.isEmpty = false)
    (hValid : validateElasticModule orig out targetSet spillMemIdx = true) :
    let ctx := Spec.buildValidationCtx out
    ∀ ci, ci < out.codes.size →
      (targetSet.contains (orig.numImportedFuncs + ci) = true ∨ orig.codes.size ≤ ci) →
      ∃ tidx ft body,
        out.funcTypes[ci]? = some tidx ∧
        out.codes[ci]? = some body ∧
        out.types[tidx]? = some ft ∧
        Spec.validateFuncBody ctx ft body = .ok () := by
  unfold validateElasticModule at hValid
  rw [ite_eq_right (by simp [hNonEmpty])] at hValid
  simp only [Bool.and_eq_true] at hValid
  have hBodies := hValid.2
  unfold validateElasticBodies at hBodies
  dsimp only
  intro ci hci hTargetOrAppended
  have hAt := nat_all_true_es hBodies ci hci
  have hNotSkip : (ci < orig.codes.size && !targetSet.contains (orig.numImportedFuncs + ci)) = false := by
    rcases hTargetOrAppended with hT | hGe
    · simp [hT]
    · have hNotLt : ¬ (ci < orig.codes.size) := by omega
      simp [hNotLt]
  rw [hNotSkip] at hAt
  simp only [Bool.false_eq_true, ↓reduceIte] at hAt
  unfold validateElasticBodyAt at hAt
  cases hftIdx : out.funcTypes[ci]? with
  | none => simp [hftIdx] at hAt
  | some tidx =>
    cases hbody : out.codes[ci]? with
    | none => simp [hftIdx, hbody] at hAt
    | some body =>
      rw [hftIdx, hbody] at hAt
      dsimp only at hAt
      cases hty : out.types[tidx]? with
      | none => simp [hty] at hAt
      | some ft =>
        rw [hty] at hAt
        dsimp only at hAt
        cases hval : Spec.validateFuncBody (Spec.buildValidationCtx out) ft body with
        | error e => simp [hval, Except.isOk, Except.toBool] at hAt
        | ok u =>
          cases u
          exact ⟨tidx, ft, body, rfl, rfl, hty, hval⟩

private theorem collectRefFuncsInInstrs_mem (ins : Array Instr) (f : Nat)
    (h : Instr.refFunc f ∈ ins.toList) :
    f ∈ (collectRefFuncsInInstrs ins).toList := by
  unfold collectRefFuncsInInstrs
  have hStep : ∀ (l : List Instr) (init : Array Nat),
      (f ∈ init.toList ∨ Instr.refFunc f ∈ l) →
      f ∈ (l.foldl (fun acc i => match i with | .refFunc g => acc.push g | _ => acc) init).toList := by
    intro l
    induction l with
    | nil =>
      intro init hor
      rcases hor with h1 | h2
      · exact h1
      · cases h2
    | cons hd tl ih =>
      intro init hor
      simp only [List.foldl_cons]
      apply ih
      rcases hor with h1 | h2
      · left
        cases hd <;> simp [h1]
      · rcases List.mem_cons.mp h2 with rfl | htl
        · left; simp
        · right; exact htl
  rw [← Array.foldl_toList]
  exact hStep ins.toList #[] (Or.inr h)

/-- **Theorem ES-15 (Direct Production `collectAddressTakenFuncs` Completeness Across All 8 `ElemSegment` Forms, `#60`)**:
For EVERY `WasmModule m`:
1. Every function index `f` in EVERY element segment `el ∈ m.elements` (covering ALL 8 structured
   `ElemSegment` constructors: `activeFuncs`, `passiveFuncs`, `activeTableFuncs`, `declarativeFuncs`,
   `activeExprs`, `passiveExprs`, `activeTableExprs`, `declarativeExprs`) is in `collectAddressTakenFuncs m`;
2. Every `.refFunc f` in EVERY Wasm 3.0 `tableInitExprs` entry is in `collectAddressTakenFuncs m`;
3. Every `.refFunc f` in EVERY global initializer `g.init` is in `collectAddressTakenFuncs m`;
4. Every `.refFunc f` in EVERY defined function body `body.instrs` is in `collectAddressTakenFuncs m`! -/
theorem collectAddressTakenFuncs_complete (m : WasmModule) :
    (∀ el ∈ m.elements.toList, ∀ f ∈ el.collectFuncIndices.toList, f ∈ (collectAddressTakenFuncs m).toList) ∧
    (∀ expr, some expr ∈ m.tableInitExprs.toList → ∀ f, Instr.refFunc f ∈ expr.toList → f ∈ (collectAddressTakenFuncs m).toList) ∧
    (∀ g ∈ m.globals.toList, ∀ f, Instr.refFunc f ∈ g.init.toList → f ∈ (collectAddressTakenFuncs m).toList) ∧
    (∀ body ∈ m.codes.toList, ∀ f, Instr.refFunc f ∈ body.instrs.toList → f ∈ (collectAddressTakenFuncs m).toList) := by
  unfold collectAddressTakenFuncs
  dsimp only
  let fromElems := m.elements.foldl (init := #[]) fun acc el => acc ++ el.collectFuncIndices
  let fromTblInit := m.tableInitExprs.foldl (init := fromElems) fun acc exprOpt =>
    acc ++ (exprOpt.map collectRefFuncsInInstrs).getD #[]
  let fromGlobals := m.globals.foldl (init := fromTblInit) fun acc g =>
    acc ++ collectRefFuncsInInstrs g.init
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro el hel f hf
    have h1 : f ∈ fromElems.toList :=
      array_foldl_append_mem_elem m.elements (fun e => e.collectFuncIndices) #[] el hel f hf
    have h2 : f ∈ fromTblInit.toList :=
      array_foldl_append_mem_left m.tableInitExprs (fun opt => (opt.map collectRefFuncsInInstrs).getD #[]) fromElems f h1
    have h3 : f ∈ fromGlobals.toList :=
      array_foldl_append_mem_left m.globals (fun g => collectRefFuncsInInstrs g.init) fromTblInit f h2
    exact array_foldl_append_mem_left m.codes (fun body => collectRefFuncsInInstrs body.instrs) fromGlobals f h3
  · intro expr hexpr f hf
    have hIn : f ∈ (((some expr).map collectRefFuncsInInstrs).getD #[]).toList :=
      collectRefFuncsInInstrs_mem expr f hf
    have h2 : f ∈ fromTblInit.toList :=
      array_foldl_append_mem_elem m.tableInitExprs (fun opt => (opt.map collectRefFuncsInInstrs).getD #[]) fromElems (some expr) hexpr f hIn
    have h3 : f ∈ fromGlobals.toList :=
      array_foldl_append_mem_left m.globals (fun g => collectRefFuncsInInstrs g.init) fromTblInit f h2
    exact array_foldl_append_mem_left m.codes (fun body => collectRefFuncsInInstrs body.instrs) fromGlobals f h3
  · intro g hg f hf
    have hIn : f ∈ (collectRefFuncsInInstrs g.init).toList := collectRefFuncsInInstrs_mem g.init f hf
    have h3 : f ∈ fromGlobals.toList :=
      array_foldl_append_mem_elem m.globals (fun x => collectRefFuncsInInstrs x.init) fromTblInit g hg f hIn
    exact array_foldl_append_mem_left m.codes (fun body => collectRefFuncsInInstrs body.instrs) fromGlobals f h3
  · intro body hbody f hf
    have hIn : f ∈ (collectRefFuncsInInstrs body.instrs).toList := collectRefFuncsInInstrs_mem body.instrs f hf
    exact array_foldl_append_mem_elem m.codes (fun b => collectRefFuncsInInstrs b.instrs) fromGlobals body hbody f hIn

/-- **Theorem ES-16 (Direct Production `allSpillableTypes` Closure, Subsumption & WasmGC Boundary, `#59`/`#61(2)`)**:
1. `allSpillableTypes` distributes over `++`;
2. Every storable signature (`allStorableTypes ts = true`) is spillable (`allSpillableTypes ts = true`);
3. Abstract spillable reference types (`funcref`, `externref`, `exnref`) are accepted;
4. Concrete/typed WasmGC references (`.ref nullable ht`) are strictly rejected (`false`). -/
theorem allSpillableTypes_sound :
    (∀ a b : Array ValType, allSpillableTypes (a ++ b) = (allSpillableTypes a && allSpillableTypes b)) ∧
    (∀ ts : Array ValType, allStorableTypes ts = true → allSpillableTypes ts = true) ∧
    (allSpillableTypes #[.funcref, .externref, .exnref] = true) ∧
    (∀ (nullable : Bool) (ht : Int), isSpillableLocalType (.ref nullable ht) = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b; unfold allSpillableTypes; simp
  · intro ts hst
    unfold allStorableTypes at hst
    unfold allSpillableTypes
    rw [Array.all_eq_true] at hst ⊢
    intro i hi
    have hvt := hst i hi
    cases h : ts[i] with
    | i32 | i64 | f32 | f64 | v128 | funcref | externref | exnref => rfl
    | void | raw _ | ref _ _ => simp [h, valTypeByteSize] at hvt
  · unfold allSpillableTypes
    simp [isSpillableLocalType, valTypeByteSize, spillableRefHeapType?]
  · intro nullable ht
    rfl

/-- **Theorem ES-17 (Direct Production Unspillable WasmGC Cycle Fail-Closed Guarantee, `#61(2)`)**:
Whenever auto-SCC mode detects an un-excluded cycle function with a non-spillable WasmGC reference
signature (`(findUnspillableCycleFuncs m cfg).isEmpty = false`, with `cfg.onlyList.isEmpty = true`),
`applyElasticStackPass m cfg` ALWAYS fails closed immediately with `wasmModule = m`,
`instrumentedCount = 0`, `validated = false`, and an explicit diagnostic (`error?.isSome = true`)! -/
theorem applyElasticStackPass_unspillableCycle_failClosed (m : WasmModule) (cfg : ElasticStackConfig)
    (hNoOnly : cfg.onlyList.isEmpty = true)
    (hBad : (findUnspillableCycleFuncs m cfg).isEmpty = false) :
    let res := applyElasticStackPass m cfg
    res.wasmModule = m ∧ res.instrumentedCount = 0 ∧ res.validated = false ∧ res.error?.isSome = true := by
  unfold applyElasticStackPass
  simp [findUnmatchedElasticOnlyPatterns, hNoOnly, hBad]

/-- **Theorem ES-18 (Direct Production O(1) Self & Cross-Target Tail-Call Emission Soundness, `#61(3)`)**:
1. Self tail call (`g = ctx.selfFuncIdx`) emits native `return_call g` immediately after restoring
   `gDepth := entryDepthLocal` (O(1) CPU speed, zero spill frames);
2. Cross-target tail call (`g ≠ ctx.selfFuncIdx`, `ctx.tailHopFnOf.get? g = some th`) emits
   `return_call th` immediately after restoring `gDepth := entryDepthLocal` (O(1) trampoline hop!). -/
theorem emitElasticTailCall_self_and_hop_sound (ctx : ElasticEmitCtx) (argsIns : Array Instr) :
    (emitElasticTailCall ctx argsIns (.returnCall ctx.selfFuncIdx) =
      #[.localGet ctx.entryDepthLocal, .globalSet ctx.gDepth] ++ argsIns ++ #[.returnCall ctx.selfFuncIdx]) ∧
    (∀ g th, g ≠ ctx.selfFuncIdx → ctx.tailHopFnOf.get? g = some th →
      emitElasticTailCall ctx argsIns (.returnCall g) =
        #[.localGet ctx.entryDepthLocal, .globalSet ctx.gDepth] ++ argsIns ++ #[.returnCall th]) := by
  constructor
  · unfold emitElasticTailCall; simp
  · intro g th hne hth
    unfold emitElasticTailCall
    have hbeq : (g == ctx.selfFuncIdx) = false := beq_false_of_ne hne
    dsimp only
    rw [hbeq, hth]
    rfl

/-- **Theorem ES-19 (Direct Production Pre-Pass Inlining & Duplicate-Merging Target Protection, `#61(1)`)**:
Whenever `opts.elasticStack = true`:
1. Every pattern in `opts.elasticStackConfig.onlyList`, `opts.elasticStackConfig.excludeList`,
   `elasticStackIntrinsicNames`, AND `opts.noInlineFuncs` is contained in `elasticProtectedNames opts`;
2. `matchesFuncNameOrGlob` accepts both exact/leading-underscore matches (`matchesFuncNamePattern`)
   AND `*`-glob matches (`pat.contains '*' = true ∧ globMatch pat name = true`). -/
theorem elasticProtectedNames_includes_only_and_exclude (opts : WasmOptOptions)
    (hEs : opts.elasticStack = true) :
    (∀ p ∈ opts.elasticStackConfig.onlyList.toList, p ∈ (elasticProtectedNames opts).toList) ∧
    (∀ p ∈ opts.elasticStackConfig.excludeList.toList, p ∈ (elasticProtectedNames opts).toList) ∧
    (∀ p ∈ elasticStackIntrinsicNames.toList, p ∈ (elasticProtectedNames opts).toList) ∧
    (∀ p ∈ opts.noInlineFuncs.toList, p ∈ (elasticProtectedNames opts).toList) ∧
    (∀ pat name, matchesFuncNamePattern pat name = true → matchesFuncNameOrGlob pat name = true) ∧
    (∀ pat name, pat.contains '*' = true → globMatch pat name = true → matchesFuncNameOrGlob pat name = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; unfold elasticProtectedNames; simp [hEs, hp]
  · intro p hp; unfold elasticProtectedNames; simp [hEs, hp]
  · intro p hp; unfold elasticProtectedNames; simp [hEs, hp]
  · intro p hp; unfold elasticProtectedNames; simp [hEs, hp]
  · intro pat name h; unfold matchesFuncNameOrGlob; simp [h]
  · intro pat name hc hg; unfold matchesFuncNameOrGlob; simp [hc, hg]

/-- **Theorem ES-20 (Direct Production `CtorEval.ctorInstrAllowsMem0Only` Multi-Memory Isolation & Disjointness, `#58`)**:
1. Every memory instruction referencing ANY non-zero memory index (`memIdx ≠ 0`) is rejected (`false`)
   by `ctorInstrAllowsMem0Only` (causing `CtorEval.evalPureFunc` to fail closed with `none`);
2. For EVERY Elastic Stack spill memory `spillMemIdx ≥ 1`, any memory operation satisfying
   `instrOnlyTouchesSpillMem spillMemIdx ins = true` is strictly rejected (`ctorInstrAllowsMem0Only ins = false`) —
   proving `CtorEval` is mathematically disjoint from Elastic Stack's private spill memory! -/
theorem ctorInstrAllowsMem0Only_rejects_nonzero_and_disjoint_from_spillMem :
    (∀ op ma, ma.memIdx.getD 0 ≠ 0 → ctorInstrAllowsMem0Only (.memOp op ma) = false) ∧
    (∀ op ma, ma.memIdx.getD 0 ≠ 0 → ctorInstrAllowsMem0Only (.simdMem op ma) = false) ∧
    (∀ op ma ln, ma.memIdx.getD 0 ≠ 0 → ctorInstrAllowsMem0Only (.simdMemLane op ma ln) = false) ∧
    (∀ op ma, ma.memIdx.getD 0 ≠ 0 → ctorInstrAllowsMem0Only (.atomicMem op ma) = false) ∧
    (∀ mi, mi ≠ 0 → ctorInstrAllowsMem0Only (.memorySize mi) = false) ∧
    (∀ mi, mi ≠ 0 → ctorInstrAllowsMem0Only (.memoryGrow mi) = false) ∧
    (∀ mi, mi ≠ 0 → ctorInstrAllowsMem0Only (.memoryFill mi) = false) ∧
    (∀ di mi, mi ≠ 0 → ctorInstrAllowsMem0Only (.memoryInit di mi) = false) ∧
    (∀ d s, (d ≠ 0 ∨ s ≠ 0) → ctorInstrAllowsMem0Only (.memoryCopy d s) = false) ∧
    (∀ spillMemIdx ins, spillMemIdx ≥ 1 →
      instrOnlyTouchesSpillMem spillMemIdx ins = true →
      (match ins with
       | .memOp _ _ | .simdMem _ _ | .simdMemLane _ _ _ | .atomicMem _ _
       | .memorySize _ | .memoryGrow _ | .memoryFill _ | .memoryCopy _ _ | .memoryInit _ _ => True
       | _ => False) →
      ctorInstrAllowsMem0Only ins = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro op ma h; simp [ctorInstrAllowsMem0Only, h]
  · intro op ma h; simp [ctorInstrAllowsMem0Only, h]
  · intro op ma ln h; simp [ctorInstrAllowsMem0Only, h]
  · intro op ma h; simp [ctorInstrAllowsMem0Only, h]
  · intro mi h; simp [ctorInstrAllowsMem0Only, h]
  · intro mi h; simp [ctorInstrAllowsMem0Only, h]
  · intro mi h; simp [ctorInstrAllowsMem0Only, h]
  · intro di mi h; simp [ctorInstrAllowsMem0Only, h]
  · intro d s h
    rcases h with hd | hs
    · simp [ctorInstrAllowsMem0Only, hd]
    · simp [ctorInstrAllowsMem0Only, hs]
  · intro spillMemIdx ins hPos hSpill hIsMem
    cases ins with
    | memOp op ma =>
      simp only [instrOnlyTouchesSpillMem, beq_iff_eq] at hSpill
      simp [ctorInstrAllowsMem0Only, hSpill]; omega
    | simdMem op ma =>
      simp only [instrOnlyTouchesSpillMem, beq_iff_eq] at hSpill
      simp [ctorInstrAllowsMem0Only, hSpill]; omega
    | simdMemLane op ma ln =>
      simp only [instrOnlyTouchesSpillMem, beq_iff_eq] at hSpill
      simp [ctorInstrAllowsMem0Only, hSpill]; omega
    | atomicMem op ma =>
      simp only [instrOnlyTouchesSpillMem, beq_iff_eq] at hSpill
      simp [ctorInstrAllowsMem0Only, hSpill]; omega
    | memorySize mi =>
      simp only [instrOnlyTouchesSpillMem, beq_iff_eq] at hSpill
      simp [ctorInstrAllowsMem0Only, hSpill]; omega
    | memoryGrow mi =>
      simp only [instrOnlyTouchesSpillMem, beq_iff_eq] at hSpill
      simp [ctorInstrAllowsMem0Only, hSpill]; omega
    | memoryFill mi =>
      simp only [instrOnlyTouchesSpillMem, beq_iff_eq] at hSpill
      simp [ctorInstrAllowsMem0Only, hSpill]; omega
    | memoryInit di mi =>
      simp only [instrOnlyTouchesSpillMem, beq_iff_eq] at hSpill
      simp [ctorInstrAllowsMem0Only, hSpill]; omega
    | memoryCopy d s =>
      simp only [instrOnlyTouchesSpillMem, Bool.and_eq_true, beq_iff_eq] at hSpill
      simp [ctorInstrAllowsMem0Only, hSpill.1, hSpill.2]; omega
    | _ => exact False.elim hIsMem

/-- **Theorem ES-21 (Direct Production `buildTailHopHelperBody` Leaf-Hop Signaling Soundness, `#61(3)`)**:
Every generated `$__elastic_tail_hop_f` helper sets `gNextFn := fid`, `gIsLeaf := 1`, and `gState := 1`
in sequence (guaranteeing the trampoline executes a pure O(1)-space tail hop without pushing any
marker or incrementing `gSegDepth`). -/
theorem buildTailHopHelperBody_signals_leaf_hop (ft : FuncType) (fid : Nat)
    (spillMemIdx gState gNextFn gIsLeaf ensureFn : Nat) (refTables : Array RefSpillTable) :
    ∃ pre post,
      (buildTailHopHelperBody ft fid spillMemIdx gState gNextFn gIsLeaf ensureFn refTables).instrs =
        pre ++ #[.i32Const (fid : Int), .globalSet gNextFn,
                 .i32Const 1, .globalSet gIsLeaf,
                 .i32Const 1, .globalSet gState] ++ post := by
  unfold buildTailHopHelperBody
  refine ⟨#[.i32Const 4, .call ensureFn] ++ emitEnsureRefStages ft.params refTables ++
      ((Array.range ft.params.size).foldl (init := #[]) fun acc pi =>
        match (computeSpillableStageLayout ft.params).1[pi]? with
        | some (vt, isRef, offOrSlot) =>
          acc ++ emitStageStoreLocalEx spillMemIdx refTables vt isRef offOrSlot pi
        | none => acc),
    ft.results.map emitDummyConst ++ #[.simple 0x0b], ?_⟩
  simp only [Array.append_assoc]
  rfl

end LeanEmscripten.Proofs
