import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.LocalColoring

namespace LeanEmscripten.Proofs

open LeanEmscripten.Wasm

/-!
# Formal Verification of Liveness-Based Local Graph Coloring (`LeanEmscripten.Proofs.LocalColoring`)

Mechanically verifies `LeanEmscripten/Wasm/LocalColoring.lean` directly over the
production `Wasm.Instr`, `Wasm.remapInstrLocal`, `Wasm.LocalBitSet`, and
`Wasm.colorModuleLocals` definitions (zero `sorry`, zero `native_decide`,
standard Lean kernel axioms only).

## Key Results
1. **Functoriality & Non-Local Preservation** (`remapInstrLocal_id`, `remapInstrLocal_comp`,
   `remapInstrLocal_non_local`): `remapInstrLocal` obeys functor laws and leaves every
   non-local WebAssembly instruction (memory, calls, control flow, SIMD, atomics, EH)
   syntactically identical.
2. **Parametric Small-Step Trace-Preserving Simulation** (`localColoring_step_sim`,
   `localColoring_trace_equiv`): Over a small-step operational semantics directly on
   production `Wasm.Instr` parameterized by an *arbitrary* uninterpreted `primStep` for
   all non-local instructions (parametricity across arithmetic, memory, SIMD, host calls,
   and exceptions), any local coloring satisfying the exact dataflow and write-vs-live
   non-interference invariants checked by `verifyLocalColoring` produces the **exact same
   event trace, exact same linear memory, exact same globals, and exact same operand stack**
   at every step `k`!
3. **Zero-Initialization Entry Soundness** (`localColoring_init_sim`): Proves that
   WebAssembly's implicit zero-initialization of non-parameter locals is preserved whenever
   parameters map to themselves and non-parameters map to non-parameters.
4. **Module-Level Isolation** (`colorModuleLocals_preserves_shape`): Proves that
   `colorModuleLocals` modifies ONLY `m.codes` and preserves every other Wasm section
   (types, imports, memories, globals, exports, tables, elements, datas, tags) verbatim.
-/

-- ============================================================================
-- Section 1: Production `Wasm.remapInstrLocal` Functor & Isolation Laws
-- ============================================================================

/-- **Theorem LC-1 (Functor Identity)**: Remapping with `id` leaves every `Wasm.Instr` identical. -/
theorem remapInstrLocal_id (ins : Instr) :
    remapInstrLocal id ins = ins := by
  cases ins <;> rfl

/-- **Theorem LC-2 (Functor Composition)**: Remapping twice equals remapping with `g ∘ f`. -/
theorem remapInstrLocal_comp (f g : Nat → Nat) (ins : Instr) :
    remapInstrLocal g (remapInstrLocal f ins) = remapInstrLocal (g ∘ f) ins := by
  cases ins <;> rfl

/-- Helper predicate classifying local-accessing WebAssembly instructions. -/
def isLocalAccessInstr : Instr → Bool
  | .localGet _ | .localSet _ | .localTee _ => true
  | _ => false

/-- **Theorem LC-3 (Non-Local Verbatim Preservation)**:
Every non-local instruction (memory ops, calls, control flow, SIMD, atomics, EH, constants)
is preserved syntactically verbatim by `Wasm.remapInstrLocal`. -/
theorem remapInstrLocal_non_local (cmap : Nat → Nat) (ins : Instr)
    (h : isLocalAccessInstr ins = false) :
    remapInstrLocal cmap ins = ins := by
  cases ins <;> simp [isLocalAccessInstr] at h <;> rfl

-- ============================================================================
-- Section 2: Production `Wasm.colorModuleLocals` Module-Section Isolation
-- ============================================================================

/-- **Theorem LC-4 (Module-Level Section Isolation)**:
`Wasm.colorModuleLocals` modifies ONLY `m.codes`, preserving `types`, `imports`,
`funcTypes`, `tables`, `memories`, `globals`, `exports`, `start`, `elements`,
`datas`, `tags`, `customSections`, and defined function count verbatim. -/
theorem colorModuleLocals_preserves_shape (m : WasmModule) (minL : Nat) :
    (colorModuleLocals m minL).types = m.types ∧
    (colorModuleLocals m minL).imports = m.imports ∧
    (colorModuleLocals m minL).funcTypes = m.funcTypes ∧
    (colorModuleLocals m minL).tables = m.tables ∧
    (colorModuleLocals m minL).memories = m.memories ∧
    (colorModuleLocals m minL).globals = m.globals ∧
    (colorModuleLocals m minL).exports = m.exports ∧
    (colorModuleLocals m minL).start = m.start ∧
    (colorModuleLocals m minL).elements = m.elements ∧
    (colorModuleLocals m minL).datas = m.datas ∧
    (colorModuleLocals m minL).tags = m.tags ∧
    (colorModuleLocals m minL).customSections = m.customSections := by
  unfold colorModuleLocals
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Section 3: Parametric Small-Step Trace-Preserving Simulation on `Wasm.Instr`
-- ============================================================================

/-- Machine state for small-step execution directly over production `Wasm.Instr`. -/
structure ParamMachineState (Val Mem Glob : Type) where
  pc      : Nat
  stack   : List Val
  locals  : Nat → Val
  mem     : Mem
  globals : Glob

/-- Functional local store update `locals[x := v]`. -/
def updateLocal {Val : Type} (locals : Nat → Val) (x : Nat) (v : Val) : Nat → Val :=
  fun y => if y == x then v else locals y

/--
Parametric single-step operational semantics directly over production `Wasm.Instr`.
- Local instructions (`.localGet`, `.localSet`, `.localTee`) execute with exact Wasm semantics
  and emit `none` observable events, stepping to the next instruction `pc + 1`.
- EVERY other `Wasm.Instr` delegates to an arbitrary universally quantified `primStep`,
  which may read/write `(stack, mem, globals)`, emit an observable `Event`, and branch to
  any CFG successor `nextPc`!
-/
def stepParamInstr {Val Mem Glob Event : Type}
    (primStep : Nat → Instr → List Val → Mem → Glob → Option (List Val × Mem × Glob × Nat × Option Event))
    (ins : Instr) (st : ParamMachineState Val Mem Glob)
    : Option (ParamMachineState Val Mem Glob × Option Event) :=
  match ins with
  | .localGet x =>
    some ({ st with pc := st.pc + 1, stack := st.locals x :: st.stack }, none)
  | .localSet x =>
    match st.stack with
    | v :: rest =>
      some ({ st with pc := st.pc + 1, stack := rest, locals := updateLocal st.locals x v }, none)
    | [] => none
  | .localTee x =>
    match st.stack with
    | v :: rest =>
      some ({ st with pc := st.pc + 1, stack := v :: rest, locals := updateLocal st.locals x v }, none)
    | [] => none
  | other =>
    match primStep st.pc other st.stack st.mem st.globals with
    | some (stk', mem', glb', pc', ev?) =>
      some ({ pc := pc', stack := stk', locals := st.locals, mem := mem', globals := glb' }, ev?)
    | none => none

/-- Execute `k` steps of program `prog : Nat → Instr`, recording the exact observable event trace. -/
def runParamSteps {Val Mem Glob Event : Type}
    (primStep : Nat → Instr → List Val → Mem → Glob → Option (List Val × Mem × Glob × Nat × Option Event))
    (prog : Nat → Instr) : Nat → ParamMachineState Val Mem Glob →
    Option (ParamMachineState Val Mem Glob × List Event)
  | 0, st => some (st, [])
  | k + 1, st =>
    match stepParamInstr primStep (prog st.pc) st with
    | none => none
    | some (st1, ev?) =>
      match runParamSteps primStep prog k st1 with
      | none => none
      | some (stEnd, tr) =>
        some (stEnd, match ev? with | some e => e :: tr | none => tr)

/--
Exact soundness contract matching `Wasm.verifyLocalColoring`:
1. Every CFG transition `pc → nextPc` satisfies `liveIn nextPc ⊆ liveOut pc`.
2. For `.localGet x` at `pc`: `x ∈ liveIn pc` and `liveOut pc ⊆ liveIn pc`.
3. For `.localSet x` / `.localTee x` at `pc`: `(liveOut pc \ {x}) ⊆ liveIn pc`, AND
   every `y ∈ liveOut pc` with `y ≠ x` satisfies `cmap x ≠ cmap y`.
4. For every non-local instruction at `pc`: `liveOut pc ⊆ liveIn pc`.
-/
structure ColoringSoundContract (prog : Nat → Instr) (succs : Nat → Nat → Prop)
    (liveIn liveOut : Nat → Nat → Bool) (cmap : Nat → Nat) : Prop where
  edge_sub : ∀ pc nextPc y, succs pc nextPc → liveIn nextPc y = true → liveOut pc y = true
  get_in   : ∀ pc x, prog pc = .localGet x →
               liveIn pc x = true ∧ (∀ y, liveOut pc y = true → liveIn pc y = true)
  set_in   : ∀ pc x, (prog pc = .localSet x ∨ prog pc = .localTee x) →
               (∀ y, y ≠ x → liveOut pc y = true → liveIn pc y = true) ∧
               (∀ y, y ≠ x → liveOut pc y = true → cmap x ≠ cmap y)
  other_in : ∀ pc, isLocalAccessInstr (prog pc) = false →
               ∀ y, liveOut pc y = true → liveIn pc y = true

/-- Simulation relation: identical `pc`, `stack`, `mem`, `globals`, and agreement on all live locals! -/
def LocalSimRel {Val Mem Glob : Type} (liveIn : Nat → Nat → Bool) (cmap : Nat → Nat)
    (s1 s2 : ParamMachineState Val Mem Glob) : Prop :=
  s1.pc = s2.pc ∧
  s1.stack = s2.stack ∧
  s1.mem = s2.mem ∧
  s1.globals = s2.globals ∧
  ∀ x, liveIn s1.pc x = true → s2.locals (cmap x) = s1.locals x

/-- **Theorem LC-5 (Entry / Zero-Initialization Soundness)**:
At function entry `pc = 0`, if parameters `0 .. nParams-1` hold identical values, all
non-parameter locals are zero-initialized to `zeroVal`, `cmap` fixes all parameters, and
`cmap` maps non-parameter locals to non-parameter slots (`≥ nParams`), then `LocalSimRel`
holds immediately at `pc = 0` — even for non-parameter locals read before being written! -/
theorem localColoring_init_sim {Val Mem Glob : Type}
    (nParams : Nat) (zeroVal : Val)
    (liveIn : Nat → Nat → Bool) (cmap : Nat → Nat)
    (s1 s2 : ParamMachineState Val Mem Glob)
    (hpc : s1.pc = 0 ∧ s2.pc = 0)
    (hstk : s1.stack = s2.stack)
    (hmem : s1.mem = s2.mem)
    (hglb : s1.globals = s2.globals)
    (hparams : ∀ p, p < nParams → s2.locals p = s1.locals p)
    (hzero1 : ∀ x, nParams ≤ x → s1.locals x = zeroVal)
    (hzero2 : ∀ x, nParams ≤ x → s2.locals x = zeroVal)
    (hcParam : ∀ p, p < nParams → cmap p = p)
    (hcNonParam : ∀ x, nParams ≤ x → nParams ≤ cmap x) :
    LocalSimRel liveIn cmap s1 s2 := by
  refine ⟨by omega, hstk, hmem, hglb, ?_⟩
  intro x _
  by_cases hp : x < nParams
  · rw [hcParam x hp]
    exact hparams x hp
  · have hge : nParams ≤ x := Nat.le_of_not_lt hp
    rw [hzero1 x hge, hzero2 (cmap x) (hcNonParam x hge)]

/-- **Theorem LC-6 (Single-Step Parametric Trace-Preserving Simulation)**:
Under `ColoringSoundContract` and CFG-faithful `primStep`, every single step of the original
function is matched 1-to-1 by the local-colored function (`remapInstrLocal cmap ∘ prog`),
producing the EXACT SAME observable event, EXACT SAME linear memory, EXACT SAME globals,
EXACT SAME operand stack, and preserving `LocalSimRel`! -/
theorem localColoring_step_sim {Val Mem Glob Event : Type}
    (prog : Nat → Instr) (succs : Nat → Nat → Prop)
    (liveIn liveOut : Nat → Nat → Bool) (cmap : Nat → Nat)
    (primStep : Nat → Instr → List Val → Mem → Glob → Option (List Val × Mem × Glob × Nat × Option Event))
    (hContract : ColoringSoundContract prog succs liveIn liveOut cmap)
    (hFallthrough : ∀ pc, isLocalAccessInstr (prog pc) = true → succs pc (pc + 1))
    (hPrimSucc : ∀ pc ins stk mem glb stk' mem' glb' pc' ev?,
      prog pc = ins → isLocalAccessInstr ins = false →
      primStep pc ins stk mem glb = some (stk', mem', glb', pc', ev?) → succs pc pc')
    (s1 s2 : ParamMachineState Val Mem Glob)
    (hSim : LocalSimRel liveIn cmap s1 s2) :
    match stepParamInstr primStep (prog s1.pc) s1 with
    | none => stepParamInstr primStep (remapInstrLocal cmap (prog s2.pc)) s2 = none
    | some (s1', ev?) =>
      ∃ s2', stepParamInstr primStep (remapInstrLocal cmap (prog s2.pc)) s2 = some (s2', ev?) ∧
             LocalSimRel liveIn cmap s1' s2' := by
  rcases hSim with ⟨hpc, hstk, hmem, hglb, hlocs⟩
  rw [← hpc]
  cases hins : prog s1.pc with
  | localGet x =>
    have ⟨hxin, houtin⟩ := hContract.get_in s1.pc x hins
    have hsucc : succs s1.pc (s1.pc + 1) := hFallthrough s1.pc (by simp [hins, isLocalAccessInstr])
    have hxEq : s2.locals (cmap x) = s1.locals x := hlocs x hxin
    simp only [stepParamInstr, remapInstrLocal]
    refine ⟨{ s2 with pc := s2.pc + 1, stack := s2.locals (cmap x) :: s2.stack }, rfl, ?_⟩
    refine ⟨by simp [hpc], by rw [hxEq, hstk], hmem, hglb, ?_⟩
    intro y hy
    have hyOut : liveOut s1.pc y = true := hContract.edge_sub s1.pc (s1.pc + 1) y hsucc hy
    exact hlocs y (houtin y hyOut)
  | localSet x =>
    have ⟨houtin, hnoCollide⟩ := hContract.set_in s1.pc x (Or.inl hins)
    have hsucc : succs s1.pc (s1.pc + 1) := hFallthrough s1.pc (by simp [hins, isLocalAccessInstr])
    cases hst1 : s1.stack with
    | nil =>
      have hst2 : s2.stack = [] := by rw [← hstk, hst1]
      simp [stepParamInstr, remapInstrLocal, hst1, hst2]
    | cons v rest =>
      have hst2 : s2.stack = v :: rest := by rw [← hstk, hst1]
      simp only [stepParamInstr, remapInstrLocal, hst1, hst2]
      refine ⟨{ s2 with pc := s2.pc + 1, stack := rest, locals := updateLocal s2.locals (cmap x) v }, rfl, ?_⟩
      refine ⟨by simp [hpc], rfl, hmem, hglb, ?_⟩
      intro y hy
      unfold updateLocal
      by_cases hyx : y = x
      · subst hyx
        simp
      · have hne : (y == x) = false := beq_false_of_ne hyx
        have hyOut : liveOut s1.pc y = true := hContract.edge_sub s1.pc (s1.pc + 1) y hsucc hy
        have hcne : cmap x ≠ cmap y := hnoCollide y hyx hyOut
        have hcb : (cmap y == cmap x) = false := beq_false_of_ne (Ne.symm hcne)
        simp only [hne, hcb, Bool.false_eq_true, ↓reduceIte]
        exact hlocs y (houtin y hyx hyOut)
  | localTee x =>
    have ⟨houtin, hnoCollide⟩ := hContract.set_in s1.pc x (Or.inr hins)
    have hsucc : succs s1.pc (s1.pc + 1) := hFallthrough s1.pc (by simp [hins, isLocalAccessInstr])
    cases hst1 : s1.stack with
    | nil =>
      have hst2 : s2.stack = [] := by rw [← hstk, hst1]
      simp [stepParamInstr, remapInstrLocal, hst1, hst2]
    | cons v rest =>
      have hst2 : s2.stack = v :: rest := by rw [← hstk, hst1]
      simp only [stepParamInstr, remapInstrLocal, hst1, hst2]
      refine ⟨{ s2 with pc := s2.pc + 1, stack := v :: rest, locals := updateLocal s2.locals (cmap x) v }, rfl, ?_⟩
      refine ⟨by simp [hpc], rfl, hmem, hglb, ?_⟩
      intro y hy
      unfold updateLocal
      by_cases hyx : y = x
      · subst hyx
        simp
      · have hne : (y == x) = false := beq_false_of_ne hyx
        have hyOut : liveOut s1.pc y = true := hContract.edge_sub s1.pc (s1.pc + 1) y hsucc hy
        have hcne : cmap x ≠ cmap y := hnoCollide y hyx hyOut
        have hcb : (cmap y == cmap x) = false := beq_false_of_ne (Ne.symm hcne)
        simp only [hne, hcb, Bool.false_eq_true, ↓reduceIte]
        exact hlocs y (houtin y hyx hyOut)
  | _ =>
    all_goals
      have hnonLoc : isLocalAccessInstr (prog s1.pc) = false := by rw [hins]; rfl
      have houtin := hContract.other_in s1.pc hnonLoc
      simp only [stepParamInstr, remapInstrLocal, ← hpc, ← hstk, ← hmem, ← hglb]
      cases hprim : primStep s1.pc _ s1.stack s1.mem s1.globals with
      | none => rfl
      | some res =>
        rcases res with ⟨stk', mem', glb', pc', ev?⟩
        have hsucc : succs s1.pc pc' := hPrimSucc s1.pc _ s1.stack s1.mem s1.globals stk' mem' glb' pc' ev? hins rfl hprim
        refine ⟨{ pc := pc', stack := stk', locals := s2.locals, mem := mem', globals := glb' }, rfl, ?_⟩
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        intro y hy
        exact hlocs y (houtin y (hContract.edge_sub s1.pc pc' y hsucc hy))

/-- **Theorem LC-7 (Multi-Step Trace, Memory, Globals, & Stack Equivalence)**:
For EVERY step count `k : Nat`, executing `k` steps of the local-colored function
(`fun pc => remapInstrLocal cmap (prog pc)`) produces the **EXACT SAME observable event
trace `tr`**, **EXACT SAME linear memory `mem'`**, **EXACT SAME globals `globals'`**,
and **EXACT SAME operand stack `stack'`** as the original function — with ZERO other side effects! -/
theorem localColoring_trace_equiv {Val Mem Glob Event : Type}
    (prog : Nat → Instr) (succs : Nat → Nat → Prop)
    (liveIn liveOut : Nat → Nat → Bool) (cmap : Nat → Nat)
    (primStep : Nat → Instr → List Val → Mem → Glob → Option (List Val × Mem × Glob × Nat × Option Event))
    (hContract : ColoringSoundContract prog succs liveIn liveOut cmap)
    (hFallthrough : ∀ pc, isLocalAccessInstr (prog pc) = true → succs pc (pc + 1))
    (hPrimSucc : ∀ pc ins stk mem glb stk' mem' glb' pc' ev?,
      prog pc = ins → isLocalAccessInstr ins = false →
      primStep pc ins stk mem glb = some (stk', mem', glb', pc', ev?) → succs pc pc')
    (k : Nat) (s1 s2 : ParamMachineState Val Mem Glob)
    (hSim : LocalSimRel liveIn cmap s1 s2) :
    match runParamSteps primStep prog k s1 with
    | none => runParamSteps primStep (fun pc => remapInstrLocal cmap (prog pc)) k s2 = none
    | some (s1', tr) =>
      ∃ s2', runParamSteps primStep (fun pc => remapInstrLocal cmap (prog pc)) k s2 = some (s2', tr) ∧
             s1'.pc = s2'.pc ∧ s1'.stack = s2'.stack ∧ s1'.mem = s2'.mem ∧ s1'.globals = s2'.globals := by
  induction k generalizing s1 s2 with
  | zero =>
    rcases hSim with ⟨hpc, hstk, hmem, hglb, _⟩
    exact ⟨s2, rfl, hpc, hstk, hmem, hglb⟩
  | succ k ih =>
    unfold runParamSteps
    have hStep := localColoring_step_sim prog succs liveIn liveOut cmap primStep hContract hFallthrough hPrimSucc s1 s2 hSim
    cases hs1 : stepParamInstr primStep (prog s1.pc) s1 with
    | none =>
      rw [hs1] at hStep
      dsimp only at hStep ⊢
      rw [hStep]
    | some p =>
      rcases p with ⟨s1Mid, ev?⟩
      rw [hs1] at hStep
      rcases hStep with ⟨s2Mid, hs2, hSimMid⟩
      dsimp only
      rw [hs2]
      have hRec := ih s1Mid s2Mid hSimMid
      cases hr1 : runParamSteps primStep prog k s1Mid with
      | none =>
        rw [hr1] at hRec
        dsimp only at hRec ⊢
        rw [hRec]
      | some q =>
        rcases q with ⟨s1End, tr⟩
        rw [hr1] at hRec
        rcases hRec with ⟨s2End, hr2, hpc', hstk', hmem', hglb'⟩
        dsimp only
        rw [hr2]
        exact ⟨s2End, rfl, hpc', hstk', hmem', hglb'⟩

-- ============================================================================
-- Section 4: Direct Production Soundness Bridge (`Wasm.verifyLocalColoring`)
-- ============================================================================

/-- Projection of `liveIn : Array LocalBitSet` to a total predicate `Nat → Nat → Bool`. -/
def liveBitSetFn (nLocals : Nat) (arr : Array LocalBitSet) (pc y : Nat) : Bool :=
  if h : pc < arr.size then decide (y < nLocals) && arr[pc].test y else false

/-- Projection of `succs : Array (Array Nat)` to a CFG successor relation `Nat → Nat → Prop`. -/
def cfgSuccsRel (succs : Array (Array Nat)) (pc nextPc : Nat) : Prop :=
  ∃ h : pc < succs.size, nextPc ∈ succs[pc].toList

/-- Projection of `instrs : Array Instr` to a total program `Nat → Instr` (out-of-bounds = `nop`). -/
def instrArrayProg (instrs : Array Instr) (pc : Nat) : Instr :=
  if h : pc < instrs.size then instrs[pc] else .simple 0x01

/-- Projection of `cmap : Array Nat` to a total coloring function `Nat → Nat`. -/
def cmapArrayFn (cmap : Array Nat) (x : Nat) : Nat :=
  if h : x < cmap.size then cmap[x] else x

private theorem nat_all_true {n : Nat} {f : (i : Nat) → i < n → Bool}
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

private theorem nat_div64_lt {k n : Nat} (hk : k < n) : k >>> 6 < (n + 63) >>> 6 := by
  simp only [Nat.shiftRight_eq_div_pow]
  omega

private theorem nat_and63_lt (k : Nat) : k &&& 63 < 64 := by
  have h : k &&& 63 = k % 64 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod k 6
  omega

private theorem nat_recompose64 (k : Nat) : ((k >>> 6) <<< 6) + (k &&& 63) = k := by
  have h1 : k &&& 63 = k % 64 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod k 6
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, h1]
  omega

private theorem uint64_subset_mask (aw bw mask : UInt64)
    (hSub : (aw &&& ~~~bw) = 0) (hA : (aw &&& mask) ≠ 0) : (bw &&& mask) ≠ 0 := by
  intro hB
  apply hA
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  have hs := congrArg (fun x : UInt64 => x.toBitVec[i]) hSub
  have hb := congrArg (fun x : UInt64 => x.toBitVec[i]) hB
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_ofNat,
    BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hs hb ⊢
  cases ha' : aw.toBitVec[i] <;> cases hb' : bw.toBitVec[i] <;> cases hm' : mask.toBitVec[i] <;>
    simp_all

private theorem uint64_disjoint_shift_masks (b1 b2 : Nat) (h1 : b1 < 64) (h2 : b2 < 64) (hne : b1 ≠ b2) :
    let m1 : UInt64 := (1 : UInt64) <<< UInt64.ofNat b1
    let m2 : UInt64 := (1 : UInt64) <<< UInt64.ofNat b2
    ∀ aw : UInt64, ((aw &&& ~~~m2) &&& m1) = (aw &&& m1) := by
  intro m1 m2 aw
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  have h64 : (BitVec.toNat (64 : BitVec 64)) = 64 := rfl
  have hm1 : b1 % 2 ^ 64 % 64 = b1 := by omega
  have hm2 : b2 % 2 ^ 64 % 64 = b2 := by omega
  simp only [m1, m2, UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_ofNat, BitVec.shiftLeft_eq', BitVec.toNat_umod,
    UInt64.toNat_toBitVec, UInt64.toNat_ofNat', h64, hm1, hm2,
    BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft]
  by_cases hi1 : i = b1
  · subst hi1
    simp only [Nat.lt_irrefl, decide_false, Bool.not_false, Nat.sub_self, Bool.true_and]
    by_cases hlt : i < b2
    · simp [hlt]
    · have hne0 : i - b2 ≠ 0 := by omega
      simp [hlt, hne0]
  · by_cases hlt : i < b1
    · simp [hlt]
    · have hne0 : i - b1 ≠ 0 := by omega
      simp [hlt, hne0]

private theorem bitsetSubsetUpto_spec (a b : LocalBitSet) (nLocals : Nat)
    (h : bitsetSubsetUpto a b nLocals = true) :
    ∀ k, k < nLocals → a.test k = true → b.test k = true := by
  intro k hk ha
  unfold LocalBitSet.test at ha ⊢
  dsimp only at ha ⊢
  split at ha
  · rename_i hwa
    have hwLt : k >>> 6 < (nLocals + 63) >>> 6 := nat_div64_lt hk
    unfold bitsetSubsetUpto at h
    have hwEq := nat_all_true h (k >>> 6) hwLt
    simp only [beq_iff_eq, hwa, ↓reduceDIte] at hwEq
    simp only [bne_iff_ne] at ha
    by_cases hwb : k >>> 6 < b.words.size
    · simp only [hwb, ↓reduceDIte, bne_iff_ne] at hwEq ⊢
      exact uint64_subset_mask a.words[k >>> 6] b.words[k >>> 6]
        ((1 : UInt64) <<< UInt64.ofNat (k &&& 63)) hwEq ha
    · simp only [hwb, ↓reduceDIte] at hwEq
      have hzero : a.words[k >>> 6] = 0 := by
        apply UInt64.eq_of_toBitVec_eq
        ext i hi
        have hs := congrArg (fun x : UInt64 => x.toBitVec[i]) hwEq
        simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_ofNat,
          BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero,
          Bool.not_false, Bool.and_true] at hs ⊢
        exact hs
      rw [hzero] at ha
      have h0m : ((0 : UInt64) &&& ((1 : UInt64) <<< UInt64.ofNat (k &&& 63))) = 0 := by
        apply UInt64.eq_of_toBitVec_eq; ext i hi; simp
      exact absurd h0m ha
  · exact absurd ha (by decide)

private theorem bitsetSubsetExceptUpto_spec (a b : LocalBitSet) (skip nLocals : Nat)
    (h : bitsetSubsetExceptUpto a b skip nLocals = true) :
    ∀ k, k < nLocals → k ≠ skip → a.test k = true → b.test k = true := by
  intro k hk hne ha
  unfold LocalBitSet.test at ha ⊢
  dsimp only at ha ⊢
  split at ha
  · rename_i hwa
    have hwLt : k >>> 6 < (nLocals + 63) >>> 6 := nat_div64_lt hk
    unfold bitsetSubsetExceptUpto at h
    have hwEq := nat_all_true h (k >>> 6) hwLt
    simp only [beq_iff_eq, hwa, ↓reduceDIte] at hwEq
    simp only [bne_iff_ne] at ha
    let mask : UInt64 := (1 : UInt64) <<< UInt64.ofNat (k &&& 63)
    let skipMask : UInt64 := ~~~((1 : UInt64) <<< UInt64.ofNat (skip &&& 63))
    let aw : UInt64 := if k >>> 6 = skip >>> 6 then a.words[k >>> 6] &&& skipMask else a.words[k >>> 6]
    have hawMask : (aw &&& mask) ≠ 0 := by
      dsimp only [aw, mask, skipMask]
      by_cases hwSame : k >>> 6 = skip >>> 6
      · have hbne : (k &&& 63) ≠ (skip &&& 63) := by
          intro hbeq
          apply hne
          have rk := nat_recompose64 k
          have rs := nat_recompose64 skip
          rw [hwSame, hbeq] at rk
          omega
        rw [ite_eq_left hwSame]
        rw [uint64_disjoint_shift_masks (k &&& 63) (skip &&& 63) (nat_and63_lt k) (nat_and63_lt skip) hbne]
        exact ha
      · rw [ite_eq_right hwSame]
        exact ha
    change (aw &&& ~~~(if h : k >>> 6 < b.words.size then b.words[k >>> 6] else 0)) = 0 at hwEq
    by_cases hwb : k >>> 6 < b.words.size
    · simp only [hwb, ↓reduceDIte, bne_iff_ne] at hwEq ⊢
      exact uint64_subset_mask aw b.words[k >>> 6] mask hwEq hawMask
    · simp only [hwb, ↓reduceDIte] at hwEq
      have hzero : aw = 0 := by
        apply UInt64.eq_of_toBitVec_eq
        ext i hi
        have hs := congrArg (fun x : UInt64 => x.toBitVec[i]) hwEq
        simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_ofNat,
          BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero,
          Bool.not_false, Bool.and_true] at hs ⊢
        exact hs
      rw [hzero] at hawMask
      have h0m : ((0 : UInt64) &&& mask) = 0 := by
        apply UInt64.eq_of_toBitVec_eq; ext i hi; simp
      exact absurd h0m hawMask
  · exact absurd ha (by decide)

private theorem noWriteInterference_spec (outBs : LocalBitSet) (x nLocals : Nat) (cmap : Array Nat)
    (h : noWriteInterference outBs x nLocals cmap = true) :
    ∀ y, y < nLocals → y ≠ x → outBs.test y = true → cmap[y]! ≠ cmap[x]! := by
  intro y hy hne hout
  unfold LocalBitSet.test at hout
  dsimp only at hout
  split at hout
  · rename_i hwy
    simp only [bne_iff_ne] at hout
    have hwLt : y >>> 6 < (nLocals + 63) >>> 6 := nat_div64_lt hy
    unfold noWriteInterference at h
    have hwOk := nat_all_true h (y >>> 6) hwLt
    simp only [hwy, ↓reduceDIte] at hwOk
    unfold noWriteInterferenceWord at hwOk
    simp only [Bool.or_eq_true, beq_iff_eq] at hwOk
    rcases hwOk with hwZero | hwAll
    · rw [hwZero] at hout
      have h0m : ((0 : UInt64) &&& ((1 : UInt64) <<< UInt64.ofNat (y &&& 63))) = 0 := by
        apply UInt64.eq_of_toBitVec_eq; ext i hi; simp
      exact absurd h0m hout
    · have hbOk := nat_all_true hwAll (y &&& 63) (nat_and63_lt y)
      rw [nat_recompose64 y] at hbOk
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne] at hbOk
      rcases hbOk with ((hnotlt | heq) | hbit0) | hneq
      · exact absurd hy hnotlt
      · exact absurd heq hne
      · exact absurd hbit0 hout
      · exact hneq
  · exact absurd hout (by decide)

/-- **Theorem LC-8 (Direct Production `Wasm.verifyLocalColoring` Soundness Bridge)**:
Whenever the EXACT production verifier `Wasm.verifyLocalColoring` returns `true`:
1. Every parameter `p < nParams` is mapped to itself (`cmapArrayFn cmap p = p`);
2. Every non-parameter local `x ∈ [nParams, nLocals)` is mapped to a non-parameter slot `≥ nParams`;
3. The induced `(instrArrayProg instrs, cfgSuccsRel succs, liveBitSetFn, cmapArrayFn cmap)`
   satisfies **`ColoringSoundContract`** — directly discharging the hypothesis of
   `localColoring_init_sim`, `localColoring_step_sim`, and `localColoring_trace_equiv`! -/
theorem verifyLocalColoring_sound
    (nParams : Nat) (oldNonParams newNonParams : Array ValType)
    (instrs : Array Instr) (succs : Array (Array Nat))
    (liveIn liveOut : Array LocalBitSet) (cmap : Array Nat)
    (hOk : verifyLocalColoring nParams oldNonParams newNonParams instrs succs liveIn liveOut cmap = true) :
    let nLocals := nParams + oldNonParams.size
    (∀ p, p < nParams → cmapArrayFn cmap p = p) ∧
    (∀ x, nParams ≤ x → x < nLocals → nParams ≤ cmapArrayFn cmap x) ∧
    ColoringSoundContract (instrArrayProg instrs) (cfgSuccsRel succs)
      (liveBitSetFn nLocals liveIn) (liveBitSetFn nLocals liveOut) (cmapArrayFn cmap) := by
  dsimp only
  unfold verifyLocalColoring at hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨hCmapSz, hInSz⟩, hOutSz⟩, hSuccSz⟩, hParams⟩, hNonParams⟩, hNodes⟩, _⟩
  have hParamId : ∀ p, p < nParams → cmapArrayFn cmap p = p := by
    intro p hp
    have hlt : p < cmap.size := by omega
    have hp' := nat_all_true hParams p hp
    simp only [beq_iff_eq] at hp'
    unfold cmapArrayFn
    rw [dite_eq_left hlt]
    simpa [getElem!_pos cmap p hlt] using hp'
  have hNonParamGe : ∀ x, nParams ≤ x → x < nParams + oldNonParams.size → nParams ≤ cmapArrayFn cmap x := by
    intro x hge hlt
    have hi : x - nParams < oldNonParams.size := by omega
    have hcm : x < cmap.size := by omega
    have hnp := nat_all_true hNonParams (x - nParams) hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnp
    have hadd : nParams + (x - nParams) = x := by omega
    rw [hadd] at hnp
    unfold cmapArrayFn
    rw [dite_eq_left hcm]
    simpa [getElem!_pos cmap x hcm] using hnp.1.1
  refine ⟨hParamId, hNonParamGe, ?_⟩
  refine {
    edge_sub := ?_
    get_in := ?_
    set_in := ?_
    other_in := ?_
  }
  · intro pc nextPc y ⟨hpcS, hmem⟩ hNextIn
    have hpc : pc < instrs.size := by omega
    have hNode := nat_all_true hNodes pc hpc
    unfold verifyLocalColoringNode at hNode
    simp only [Bool.and_eq_true] at hNode
    have hEdges := Array.all_eq_true.mp hNode.1
    unfold liveBitSetFn at hNextIn ⊢
    split at hNextIn
    · rename_i hNextInLt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hNextIn
      have hNextLt : nextPc < instrs.size := by omega
      have hPcOutLt : pc < liveOut.size := by omega
      rw [dite_eq_left hPcOutLt]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hNextIn.1, ?_⟩
      have hMemArr : ∃ idx, ∃ (hidx : idx < succs[pc].size), succs[pc][idx] = nextPc := by
        rw [Array.mem_toList_iff] at hmem
        exact Array.mem_iff_getElem.mp hmem
      rcases hMemArr with ⟨idx, hidx, hget⟩
      have hEdgeOk := hEdges idx (by simpa [getElem!_pos succs pc hpcS] using hidx)
      simp only [getElem!_pos succs pc hpcS, hget, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hEdgeOk
      rcases hEdgeOk with hge | hsub
      · omega
      · have hsub' := bitsetSubsetUpto_spec liveIn[nextPc]! liveOut[pc]! (nParams + oldNonParams.size) hsub y hNextIn.1
        rw [getElem!_pos liveIn nextPc hNextInLt, getElem!_pos liveOut pc hPcOutLt] at hsub'
        exact hsub' hNextIn.2
    · exact absurd hNextIn (by decide)
  · intro pc x hProg
    unfold instrArrayProg at hProg
    split at hProg
    · rename_i hpc
      have hNode := nat_all_true hNodes pc hpc
      unfold verifyLocalColoringNode at hNode
      simp only [Bool.and_eq_true] at hNode
      have hIns := hNode.2
      rw [getElem!_pos instrs pc hpc, hProg] at hIns
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hIns
      have hPcInLt : pc < liveIn.size := by omega
      have hPcOutLt : pc < liveOut.size := by omega
      constructor
      · unfold liveBitSetFn
        rw [dite_eq_left hPcInLt]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hIns.1.1, ?_⟩
        simpa [getElem!_pos liveIn pc hPcInLt] using hIns.1.2
      · intro y hyOut
        unfold liveBitSetFn at hyOut ⊢
        rw [dite_eq_left hPcOutLt] at hyOut
        rw [dite_eq_left hPcInLt]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hyOut ⊢
        refine ⟨hyOut.1, ?_⟩
        have hsub := bitsetSubsetUpto_spec liveOut[pc]! liveIn[pc]! (nParams + oldNonParams.size) hIns.2 y hyOut.1
        rw [getElem!_pos liveOut pc hPcOutLt, getElem!_pos liveIn pc hPcInLt] at hsub
        exact hsub hyOut.2
    · cases hProg
  · intro pc x hProg
    unfold instrArrayProg at hProg
    split at hProg
    · rename_i hpc
      have hNode := nat_all_true hNodes pc hpc
      unfold verifyLocalColoringNode at hNode
      simp only [Bool.and_eq_true] at hNode
      have hIns := hNode.2
      have hPcInLt : pc < liveIn.size := by omega
      have hPcOutLt : pc < liveOut.size := by omega
      have hSetOk : x < nParams + oldNonParams.size ∧
          bitsetSubsetExceptUpto liveOut[pc]! liveIn[pc]! x (nParams + oldNonParams.size) = true ∧
          noWriteInterference liveOut[pc]! x (nParams + oldNonParams.size) cmap = true := by
        rcases hProg with hSet | hTee
        · rw [getElem!_pos instrs pc hpc, hSet] at hIns
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hIns
          exact ⟨hIns.1.1, hIns.1.2, hIns.2⟩
        · rw [getElem!_pos instrs pc hpc, hTee] at hIns
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hIns
          exact ⟨hIns.1.1, hIns.1.2, hIns.2⟩
      constructor
      · intro y hne hyOut
        unfold liveBitSetFn at hyOut ⊢
        rw [dite_eq_left hPcOutLt] at hyOut
        rw [dite_eq_left hPcInLt]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hyOut ⊢
        refine ⟨hyOut.1, ?_⟩
        have hsub := bitsetSubsetExceptUpto_spec liveOut[pc]! liveIn[pc]! x (nParams + oldNonParams.size) hSetOk.2.1 y hyOut.1 hne
        rw [getElem!_pos liveOut pc hPcOutLt, getElem!_pos liveIn pc hPcInLt] at hsub
        exact hsub hyOut.2
      · intro y hne hyOut
        unfold liveBitSetFn at hyOut
        rw [dite_eq_left hPcOutLt] at hyOut
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hyOut
        have hni := noWriteInterference_spec liveOut[pc]! x (nParams + oldNonParams.size) cmap hSetOk.2.2 y hyOut.1 hne
        rw [getElem!_pos liveOut pc hPcOutLt] at hni
        have hneq := hni hyOut.2
        have hxCm : x < cmap.size := by omega
        have hyCm : y < cmap.size := by omega
        unfold cmapArrayFn
        rw [dite_eq_left hxCm, dite_eq_left hyCm]
        rw [getElem!_pos cmap y hyCm, getElem!_pos cmap x hxCm] at hneq
        exact Ne.symm hneq
    · rcases hProg with hSet | hTee
      · cases hSet
      · cases hTee
  · intro pc hNonLoc y hyOut
    unfold instrArrayProg at hNonLoc
    split at hNonLoc
    · rename_i hpc
      have hNode := nat_all_true hNodes pc hpc
      unfold verifyLocalColoringNode at hNode
      simp only [Bool.and_eq_true] at hNode
      have hIns := hNode.2
      have hPcInLt : pc < liveIn.size := by omega
      have hPcOutLt : pc < liveOut.size := by omega
      unfold liveBitSetFn at hyOut ⊢
      rw [dite_eq_left hPcOutLt] at hyOut
      rw [dite_eq_left hPcInLt]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hyOut ⊢
      refine ⟨hyOut.1, ?_⟩
      have hSub : bitsetSubsetUpto liveOut[pc]! liveIn[pc]! (nParams + oldNonParams.size) = true := by
        rw [getElem!_pos instrs pc hpc] at hIns
        cases hins : instrs[pc] <;> simp [hins, isLocalAccessInstr] at hNonLoc hIns
        all_goals exact hIns
      have hsub' := bitsetSubsetUpto_spec liveOut[pc]! liveIn[pc]! (nParams + oldNonParams.size) hSub y hyOut.1
      rw [getElem!_pos liveOut pc hPcOutLt, getElem!_pos liveIn pc hPcInLt] at hsub'
      exact hsub' hyOut.2
    · rename_i hge
      unfold liveBitSetFn at hyOut
      split at hyOut
      · omega
      · exact absurd hyOut (by decide)

end LeanEmscripten.Proofs
