import LeanEmscripten.Wasm.Optimize
import LeanEmscripten.Wasm.ElasticStack
import LeanEmscripten.SystemLibs
import LeanEmscripten.Driver.Emcc

/-!
# Formal Proofs for Generic Tier-1 Linker, Optimizer, Elastic Intrinsics & Allocator Features

Direct production theorems (zero `sorry`, zero `native_decide`, zero `bv_decide`, standard
Lean kernel axioms only) covering:
1. `-sERROR_ON_SIGNATURE_MISMATCH=1` (`Wasm.filterSignatureMismatchNames` soundness & zero false positives)
2. `-sWASM_NO_INLINE_FUNCS=...` (`Wasm.matchesFuncNamePattern` empty-rejection & reflexivity)
3. Elastic Stack introspection intrinsics (`Wasm.rewriteElasticIntrinsicBody` exact getter semantics & non-interference)
4. `-sMIMALLOC_NEW_THROWS=1` (`patchMimallocAllocOverride` idempotence & fail-visible warning behavior)
-/

namespace LeanEmscripten.Proofs

open LeanEmscripten
open LeanEmscripten.Wasm

/-- **Theorem T1-1 (`filterSignatureMismatchNames` Membership Characterization)**:
A symbol name appears in `Wasm.filterSignatureMismatchNames names` if and only if it is in
`names` and starts with LLVM `wasm-ld`'s `"signature_mismatch:"` stub prefix. -/
theorem filterSignatureMismatchNames_mem (names : List String) (s : String) :
    s ∈ filterSignatureMismatchNames names ↔ s ∈ names ∧ isSignatureMismatchName s = true := by
  unfold filterSignatureMismatchNames
  exact List.mem_filter

/-- **Theorem T1-2 (`filterSignatureMismatchNames` Zero False Positives)**:
When no symbol in `names` starts with `"signature_mismatch:"`, the detector returns `[]`. -/
theorem filterSignatureMismatchNames_nil_of_clean (names : List String)
    (hClean : ∀ s ∈ names, isSignatureMismatchName s = false) :
    filterSignatureMismatchNames names = [] := by
  unfold filterSignatureMismatchNames
  apply List.filter_eq_nil_iff.mpr
  intro s hs
  simp [hClean s hs]

/-- **Theorem T1-3 (`matchesFuncNamePattern` Never Matches Empty Pattern)**: -/
theorem matchesFuncNamePattern_empty_false (name : String) :
    matchesFuncNamePattern "" name = false := by
  simp [matchesFuncNamePattern]

/-- **Theorem T1-3b (`matchesFuncNamePattern` Never Matches Lone Underscore `"_"`)**:
Guarding `!(stripSingleLeadingUnderscore pat).isEmpty` ensures `pat = "_"` can never
match an empty symbol name `""` (or any other symbol). -/
theorem matchesFuncNamePattern_underscore_false (name : String) :
    matchesFuncNamePattern "_" name = false := by
  unfold matchesFuncNamePattern stripSingleLeadingUnderscore
  simp

/-- **Theorem T1-4 (`matchesFuncNamePattern` Exact Reflexivity)**:
Every non-empty, non-`"_"` function name matches itself under `-sWASM_NO_INLINE_FUNCS`. -/
theorem matchesFuncNamePattern_refl (name : String) (hne : name ≠ "") (hnu : name ≠ "_") :
    matchesFuncNamePattern name name = true := by
  unfold matchesFuncNamePattern
  have hne' : name.isEmpty = false := by
    cases h : name.isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp h) hne
  have hStripNe : (stripSingleLeadingUnderscore name).isEmpty = false := by
    unfold stripSingleLeadingUnderscore
    cases hl : name.toList with
    | nil =>
      exfalso
      exact hne (String.toList_eq_nil_iff.mp hl)
    | cons c rest =>
      by_cases hc : c = '_'
      · subst hc
        cases rest with
        | nil =>
          exfalso
          have : name = String.ofList ['_'] := by
            rw [← hl, String.ofList_toList]
          exact hnu this
        | cons _ _ =>
          simp [← String.toList_eq_nil_iff]
      · simp [hc, hne']
  dsimp only
  simp [hne', hStripNe]

/-- **Theorem T1-5 (`u32ToSignedI32` Canonical Signed 32-Bit Range Bound)**:
For EVERY `u : Nat` (including `maxBytes ≥ 2 GiB`), `Wasm.u32ToSignedI32 u` lies strictly inside
the valid signed 32-bit WebAssembly `i32.const` SLEB128 range `[-2147483648, 2147483647]`. -/
theorem u32ToSignedI32_in_bounds (u : Nat) :
    (-2147483648 : Int) ≤ u32ToSignedI32 u ∧ u32ToSignedI32 u ≤ 2147483647 := by
  unfold u32ToSignedI32
  dsimp only
  have hlt : u % 0x100000000 < 0x100000000 := Nat.mod_lt u (by decide)
  split <;> simp only [Int.ofNat_eq_natCast] <;> omega

/-- **Theorem T1-6 (`rewriteElasticIntrinsicBody` Exact Parametric Getter Specification)**:
For EVERY `(gSp, gDepth, argBufSize, maxBytes)`, each of the three Elastic Stack introspection
intrinsics rewrites to an exact zero-local getter subtracting the actual `argBufSize` (not a
hardcoded constant) and emitting canonical signed-`i32` immediates via `u32ToSignedI32`. -/
theorem rewriteElasticIntrinsicBody_spec (gSp gDepth argBufSize maxBytes : Nat) :
    rewriteElasticIntrinsicBody "__lean_emscripten_elastic_stack_bytes" gSp gDepth argBufSize maxBytes =
      some { locals := #[], instrs := #[.globalGet gSp, .i32Const (u32ToSignedI32 argBufSize), .simple 0x6b, .simple 0x0b] } ∧
    rewriteElasticIntrinsicBody "__lean_emscripten_elastic_stack_limit" gSp gDepth argBufSize maxBytes =
      some { locals := #[], instrs := #[.i32Const (u32ToSignedI32 maxBytes), .simple 0x0b] } ∧
    rewriteElasticIntrinsicBody "__lean_emscripten_elastic_stack_depth" gSp gDepth argBufSize maxBytes =
      some { locals := #[], instrs := #[.globalGet gDepth, .simple 0x0b] } := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- **Theorem T1-7 (`rewriteElasticIntrinsicBody` Non-Interference)**:
Any function whose name is not one of the three Elastic Stack introspection intrinsics
is left completely untouched (`none`). -/
theorem rewriteElasticIntrinsicBody_none_of_other (nm : String) (gSp gDepth argBufSize maxBytes : Nat)
    (h1 : nm ≠ "__lean_emscripten_elastic_stack_bytes")
    (h2 : nm ≠ "__lean_emscripten_elastic_stack_limit")
    (h3 : nm ≠ "__lean_emscripten_elastic_stack_depth") :
    rewriteElasticIntrinsicBody nm gSp gDepth argBufSize maxBytes = none := by
  unfold rewriteElasticIntrinsicBody
  simp [h1, h2, h3]

/-- **Theorem T1-8 (`rewriteAcyclicElasticLimitBody` Exact Acyclic Limit Specification)**:
On acyclic modules (no cyclic SCCs), `__lean_emscripten_elastic_stack_limit` is still rewritten to
the configured signed-`i32` ceiling while all other functions remain untouched (`none`). -/
theorem rewriteAcyclicElasticLimitBody_spec (maxBytes : Nat) (other : String)
    (hOther : other ≠ "__lean_emscripten_elastic_stack_limit") :
    rewriteAcyclicElasticLimitBody "__lean_emscripten_elastic_stack_limit" maxBytes =
      some { locals := #[], instrs := #[.i32Const (u32ToSignedI32 maxBytes), .simple 0x0b] } ∧
    rewriteAcyclicElasticLimitBody other maxBytes = none := by
  unfold rewriteAcyclicElasticLimitBody
  simp [hOther]

/-- **Theorem T1-9 (`patchMimallocAllocOverride` Exact No-Op When Already Marked)**:
Once `alloc-override.c` contains the `/* MIMALLOC_NEW_THROWS:` marker, `patchMimallocAllocOverride`
succeeds with `.ok rawTxt` verbatim (idempotence). -/
theorem patchMimallocAllocOverride_marked_noop (rawTxt : String)
    (hMarked : strContainsSubstr rawTxt "/* MIMALLOC_NEW_THROWS:" = true) :
    patchMimallocAllocOverride rawTxt = .ok rawTxt := by
  unfold patchMimallocAllocOverride
  simp [hMarked]

/-- **Theorem T1-10 (`patchMimallocAllocOverride` Fail-Closed Error Without Anchor)**:
If neither the marker nor the expected upstream `alloc-override.c` anchor is present,
`patchMimallocAllocOverride` fails closed with `.error` (preventing cache poisoning with an
unpatched aborting `libmimalloc*-newthrows.a`). -/
theorem patchMimallocAllocOverride_fails_closed_without_anchor (rawTxt : String)
    (hNoMarker : strContainsSubstr rawTxt "/* MIMALLOC_NEW_THROWS:" = false)
    (hNoAnchor : strContainsSubstr rawTxt
      "#elif (defined(__GNUC__) || defined(__clang__))\n  // ------------------------------------------------------\n  // Override by defining the mangled C++ names of the operators (as" = false) :
    ∃ msg, patchMimallocAllocOverride rawTxt = .error msg := by
  unfold patchMimallocAllocOverride
  simp [hNoMarker, hNoAnchor]

/-- **Theorem T1-11 (Positional & Ignored `wasm-ld` Flag Partition Soundness)**:
GNU `ld` archive-grouping flags (`--start-group`, `--end-group`, `-(`, `-)`) are always ignored,
positional archive-scoping flags (`--whole-archive`, `--no-whole-archive`) are always preserved
inline in input order, and the two sets are strictly disjoint for EVERY string flag. -/
theorem wasmLdFlagClassifiers_sound (flag : String) :
    Driver.isIgnoredWasmLdFlag "--start-group" = true ∧
    Driver.isIgnoredWasmLdFlag "--end-group" = true ∧
    Driver.isPositionalWasmLdFlag "--whole-archive" = true ∧
    Driver.isPositionalWasmLdFlag "--no-whole-archive" = true ∧
    !(Driver.isIgnoredWasmLdFlag flag && Driver.isPositionalWasmLdFlag flag) = true := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold Driver.isIgnoredWasmLdFlag Driver.isPositionalWasmLdFlag
  by_cases h1 : flag = "--start-group"
  · subst h1; rfl
  · by_cases h2 : flag = "--end-group"
    · subst h2; rfl
    · by_cases h3 : flag = "-("
      · subst h3; rfl
      · by_cases h4 : flag = "-)"
        · subst h4; rfl
        · simp [h1, h2, h3, h4]

end LeanEmscripten.Proofs
