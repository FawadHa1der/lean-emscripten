import LeanEmscripten.Wasm.Optimize
import LeanEmscripten.Wasm.ElasticStack
import LeanEmscripten.SystemLibs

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

/-- **Theorem T1-4 (`matchesFuncNamePattern` Exact Reflexivity)**:
Every non-empty function name matches itself under `-sWASM_NO_INLINE_FUNCS`. -/
theorem matchesFuncNamePattern_refl (name : String) (hne : name ≠ "") :
    matchesFuncNamePattern name name = true := by
  unfold matchesFuncNamePattern
  have hne' : name.isEmpty = false := by
    cases h : name.isEmpty with
    | false => rfl
    | true =>
      exfalso
      exact hne (String.isEmpty_iff.mp h)
  simp [hne']

/-- **Theorem T1-5 (`rewriteElasticIntrinsicBody` Exact Getter Specification)**:
Each of the three Elastic Stack introspection intrinsics rewrites to an exact 1-instruction
zero-local getter reading only private thread-local Elastic Stack state (never Memory 0). -/
theorem rewriteElasticIntrinsicBody_spec (gSp gDepth maxBytes : Nat) :
    rewriteElasticIntrinsicBody "__lean_emscripten_elastic_stack_bytes" gSp gDepth maxBytes =
      some { locals := #[], instrs := #[.globalGet gSp, .i32Const 256, .simple 0x6b, .simple 0x0b] } ∧
    rewriteElasticIntrinsicBody "__lean_emscripten_elastic_stack_limit" gSp gDepth maxBytes =
      some { locals := #[], instrs := #[.i32Const (Int.ofNat maxBytes), .simple 0x0b] } ∧
    rewriteElasticIntrinsicBody "__lean_emscripten_elastic_stack_depth" gSp gDepth maxBytes =
      some { locals := #[], instrs := #[.globalGet gDepth, .simple 0x0b] } := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- **Theorem T1-6 (`rewriteElasticIntrinsicBody` Non-Interference)**:
Any function whose name is not one of the three Elastic Stack introspection intrinsics
is left completely untouched (`none`). -/
theorem rewriteElasticIntrinsicBody_none_of_other (nm : String) (gSp gDepth maxBytes : Nat)
    (h1 : nm ≠ "__lean_emscripten_elastic_stack_bytes")
    (h2 : nm ≠ "__lean_emscripten_elastic_stack_limit")
    (h3 : nm ≠ "__lean_emscripten_elastic_stack_depth") :
    rewriteElasticIntrinsicBody nm gSp gDepth maxBytes = none := by
  unfold rewriteElasticIntrinsicBody
  simp [h1, h2, h3]

/-- **Theorem T1-7 (`patchMimallocAllocOverride` Exact No-Op & Zero Warnings When Marked)**:
Once `alloc-override.c` contains the `/* MIMALLOC_NEW_THROWS:` marker, `patchMimallocAllocOverride`
returns the source verbatim with zero warnings (idempotence). -/
theorem patchMimallocAllocOverride_marked_noop (rawTxt : String)
    (hMarked : strContainsSubstr rawTxt "/* MIMALLOC_NEW_THROWS:" = true) :
    patchMimallocAllocOverride rawTxt = (rawTxt, #[]) := by
  unfold patchMimallocAllocOverride
  simp [hMarked]

/-- **Theorem T1-8 (`patchMimallocAllocOverride` Fail-Visible Warning Without Anchor)**:
If neither the marker nor the expected upstream `alloc-override.c` anchor is present,
`patchMimallocAllocOverride` leaves the source untouched and emits an explicit warning. -/
theorem patchMimallocAllocOverride_warns_without_anchor (rawTxt : String)
    (hNoMarker : strContainsSubstr rawTxt "/* MIMALLOC_NEW_THROWS:" = false)
    (hNoAnchor : strContainsSubstr rawTxt
      "#elif (defined(__GNUC__) || defined(__clang__))\n  // ------------------------------------------------------\n  // Override by defining the mangled C++ names of the operators (as" = false) :
    (patchMimallocAllocOverride rawTxt).1 = rawTxt ∧
    (patchMimallocAllocOverride rawTxt).2.size = 1 := by
  unfold patchMimallocAllocOverride
  simp [hNoMarker, hNoAnchor]

end LeanEmscripten.Proofs
