#!/usr/bin/env bash
set -euo pipefail

# =============================================================================
# Proof Axiom & Hygiene Linter Verification (+ Adversarial Bypass Self-Test)
#
# Usage:
#   bash scripts/verify_proof_axioms.sh               # Audit the live repo
#   bash scripts/verify_proof_axioms.sh --adversarial # Audit repo + run all 16 adversarial bypass tests
# =============================================================================

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

RUN_ADVERSARIAL=0
if [ "${1:-}" = "--adversarial" ]; then
  RUN_ADVERSARIAL=1
fi

PASS=0
FAIL=0
pass() { PASS=$((PASS + 1)); echo "  [PASS] $1"; }
fail() { FAIL=$((FAIL + 1)); echo "  [FAIL] $1: $2"; }

echo "================================================================"
echo "  Lean Proof Axiom & Hygiene Audit"
echo "================================================================"

# 1. Always execute a fresh compile-time audit (catches even newly added unimported files on warm cache!)
RC=0
OUT="$(lake env lean --stdin 2>&1 <<'EOF'
import LeanEmscripten
import ProofAudit.Core
open Lean

#eval show CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms
  if !rep.errors.isEmpty then
    for e in rep.errors do IO.eprintln s!"AUDIT_ERROR: {e}"
    throwError s!"Proof axiom audit failed with {rep.errors.size} error(s)"
  if rep.scannedFiles == 0 then
    throwError "Expected LeanEmscripten/Proofs files on disk, scannedFiles=0"
  IO.println s!"AUDIT_OK modules={rep.auditedModules} proofModules={rep.proofModules} consts={rep.auditedConsts} publicTheorems={rep.publicTheorems} proofDecls={rep.proofTheorems} scannedFiles={rep.scannedFiles}"
EOF
)" || RC=$?
echo "$OUT"
if [ "$RC" -eq 0 ] && echo "$OUT" | grep -q "^AUDIT_OK "; then
  pass "Live repo passes full kernel axiom + custom-axiom + completeness + token audit"
else
  fail "Live repo audit" "rc=$RC"
fi

# 2. Verify `ProofAudit.lean` standalone compilation passes with zero warnings
PA_RC=0
PA_OUT="$(lake env lean ProofAudit.lean 2>&1)" || PA_RC=$?
if [ "$PA_RC" -eq 0 ] && [ -z "$PA_OUT" ]; then
  pass "ProofAudit.lean elaborates cleanly with zero errors and zero warnings"
else
  fail "ProofAudit.lean output" "rc=$PA_RC $PA_OUT"
fi

if [ "$RUN_ADVERSARIAL" -eq 1 ]; then
  echo ""
  echo "================================================================"
  echo "  Adversarial Bypass Test Suite (21 Attack & Hygiene Cases)"
  echo "================================================================"

  TMP_DIR="$(mktemp -d /tmp/proof_audit_adv.XXXXXX)"
  trap 'rm -rf "$TMP_DIR"' EXIT

  expect_audit_rejects() {
    local label="$1"
    local expect_pat="$2"
    local lean_src="$3"
    local out rc=0
    out="$(printf '%s\n' "$lean_src" | lake env lean --stdin 2>&1)" || rc=$?
    if [ "$rc" -ne 0 ] && echo "$out" | grep -q "$expect_pat"; then
      pass "$label"
    else
      fail "$label" "rc=$rc expected='$expect_pat' output='$(echo "$out" | head -n 6)'"
    fi
  }

  expect_audit_accepts() {
    local label="$1"
    local lean_src="$2"
    local out rc=0
    out="$(printf '%s\n' "$lean_src" | lake env lean --stdin 2>&1)" || rc=$?
    if [ "$rc" -eq 0 ]; then
      pass "$label"
    else
      fail "$label" "rc=$rc output='$(echo "$out" | head -n 6)'"
    fi
  }

  # A1: Public theorem with `sorry`
  expect_audit_rejects "A1: public theorem using sorry is rejected (sorryAx)" "sorryAx" \
"import ProofAudit.Core
namespace LeanEmscripten.Proofs
theorem a1_bad : 1 = 2 := by sorry
end LeanEmscripten.Proofs
#eval show Lean.CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms #[] none none false
  if !rep.errors.isEmpty then throwError (\"\n\".intercalate rep.errors.toList)"

  # A2: Public theorem with `admit`
  expect_audit_rejects "A2: public theorem using admit is rejected (sorryAx)" "sorryAx" \
"import ProofAudit.Core
namespace LeanEmscripten.Proofs
theorem a2_bad : 1 = 2 := by admit
end LeanEmscripten.Proofs
#eval show Lean.CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms #[] none none false
  if !rep.errors.isEmpty then throwError (\"\n\".intercalate rep.errors.toList)"

  # A3: `private theorem` with `sorry` (name starts with `_private.`, NOT `LeanEmscripten.Proofs.`)
  expect_audit_rejects "A3: private theorem using sorry is rejected (not bypassed by _private prefix)" "sorryAx" \
"import ProofAudit.Core
namespace LeanEmscripten.Proofs
private theorem a3_private_bad : 1 = 2 := by sorry
end LeanEmscripten.Proofs
#eval show Lean.CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms #[] none none false
  if !rep.errors.isEmpty then throwError (\"\n\".intercalate rep.errors.toList)"

  # A4: Theorem outside `namespace LeanEmscripten.Proofs` (root/custom namespace) with `sorry`
  expect_audit_rejects "A4: theorem in unrelated namespace using sorry is rejected" "sorryAx" \
"import ProofAudit.Core
namespace SneakyNamespace
theorem a4_hidden : 1 = 2 := by sorry
end SneakyNamespace
#eval show Lean.CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms #[] none none false
  if !rep.errors.isEmpty then throwError (\"\n\".intercalate rep.errors.toList)"

  # A5: Public theorem with `native_decide`
  expect_audit_rejects "A5: public theorem using native_decide is rejected" "native_decide\|ofReduceBool" \
"import ProofAudit.Core
namespace LeanEmscripten.Proofs
theorem a5_native : (1 + 1 == 2) = true := by native_decide
end LeanEmscripten.Proofs
#eval show Lean.CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms #[] none none false
  if !rep.errors.isEmpty then throwError (\"\n\".intercalate rep.errors.toList)"

  # A6: `private theorem` with `native_decide`
  expect_audit_rejects "A6: private theorem using native_decide is rejected" "native_decide\|ofReduceBool" \
"import ProofAudit.Core
namespace LeanEmscripten.Proofs
private theorem a6_priv_native : (2 + 2 == 4) = true := by native_decide
end LeanEmscripten.Proofs
#eval show Lean.CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms #[] none none false
  if !rep.errors.isEmpty then throwError (\"\n\".intercalate rep.errors.toList)"

  # A7: `def` helper smuggling `sorry` (non-theorem declaration)
  expect_audit_rejects "A7: def helper using sorry is rejected" "sorryAx" \
"import ProofAudit.Core
def a7_helper : Nat := sorry
#eval show Lean.CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms #[] none none false
  if !rep.errors.isEmpty then throwError (\"\n\".intercalate rep.errors.toList)"

  # A8: Unused custom `axiom` declaration
  expect_audit_rejects "A8: unused custom axiom declaration is rejected" "custom \`axiom\` declaration forbidden" \
"import ProofAudit.Core
axiom a8_magic : False
#eval show Lean.CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms #[] none none false
  if !rep.errors.isEmpty then throwError (\"\n\".intercalate rep.errors.toList)"

  # A9: Custom `axiom` inside `namespace ProofAudit` (ensures no self-prefix bypass!)
  expect_audit_rejects "A9: custom axiom inside namespace ProofAudit is rejected" "custom \`axiom\` declaration forbidden" \
"import ProofAudit.Core
namespace ProofAudit
axiom a9_sneaky : False
end ProofAudit
#eval show Lean.CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms #[] none none false
  if !rep.errors.isEmpty then throwError (\"\n\".intercalate rep.errors.toList)"

  # A10: Unimported proof file on disk (including nested subdirectory!)
  mkdir -p "$TMP_DIR/Proofs/Sub"
  printf 'theorem clean_unimported : True := trivial\n' > "$TMP_DIR/Proofs/Sub/Sneaky.lean"
  expect_audit_rejects "A10: unimported proof file in subdirectory is rejected" "unimported proof file" \
"import LeanEmscripten
import ProofAudit.Core
#eval show Lean.CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms #[\"LeanEmscripten\"] none (some \"$TMP_DIR/Proofs\") false
  if !rep.errors.isEmpty then throwError (\"\n\".intercalate rep.errors.toList)"

  # A11: Anonymous `example : False := by sorry` caught by Lean-aware token scanner
  printf 'example : False := by sorry\n' > "$TMP_DIR/ex_sorry.lean"
  expect_audit_rejects "A11: anonymous example with sorry is caught by token scanner" "sorry" \
"import ProofAudit.Core
#eval show IO Unit from do
  let hits := ProofAudit.scanLeanSourceForForbiddenTokens (← IO.FS.readFile \"$TMP_DIR/ex_sorry.lean\")
  if !hits.isEmpty then throw (IO.userError s!\"FOUND: {hits}\")"

  # A12: Anonymous `example : (1+1==2)=true := by native_decide` caught by token scanner
  printf 'example : (1 + 1 == 2) = true := by native_decide\n' > "$TMP_DIR/ex_native.lean"
  expect_audit_rejects "A12: anonymous example with native_decide is caught by token scanner" "native_decide" \
"import ProofAudit.Core
#eval show IO Unit from do
  let hits := ProofAudit.scanLeanSourceForForbiddenTokens (← IO.FS.readFile \"$TMP_DIR/ex_native.lean\")
  if !hits.isEmpty then throw (IO.userError s!\"FOUND: {hits}\")"

  # A13: Interpolated string `s! "val = {let x := \"}\"; by sorry}"` caught by token scanner
  cat > "$TMP_DIR/ex_interp.lean" <<'LEANEOF'
example : String := s! "val = {let x := "}"; let y := '}'; by sorry}"
LEANEOF
  expect_audit_rejects "A13: interpolated string s! \"... {by sorry}\" with nested quotes/braces is caught" "sorry" \
"import ProofAudit.Core
#eval show IO Unit from do
  let hits := ProofAudit.scanLeanSourceForForbiddenTokens (← IO.FS.readFile \"$TMP_DIR/ex_interp.lean\")
  if !hits.isEmpty then throw (IO.userError s!\"FOUND: {hits}\")"

  # A14: Guillemet-escaped `«sorryAx»` and `@[implemented_by foo]` caught by token scanner
  cat > "$TMP_DIR/ex_guill.lean" <<'LEANEOF'
@[implemented_by foo]
def g := «sorryAx»
LEANEOF
  expect_audit_rejects "A14: @[implemented_by] and guillemet «sorryAx» are caught by token scanner" "implemented_by" \
"import ProofAudit.Core
#eval show IO Unit from do
  let hits := ProofAudit.scanLeanSourceForForbiddenTokens (← IO.FS.readFile \"$TMP_DIR/ex_guill.lean\")
  if hits.size != 2 then throw (IO.userError s!\"UNEXPECTED: {hits}\")
  throw (IO.userError s!\"FOUND: {hits}\")"

  # A15: False-positive resistance (nested block comments, docstrings, strings, raw strings, char literals, primes, substrings)
  cat > "$TMP_DIR/clean_tricky.lean" <<'LEANEOF'
/-!
Zero sorry, zero admit, zero native_decide, zero bv_decide, zero axiom!
/- nested comment with "unclosed quote and sorry and native_decide -/
still inside outer block comment: sorryAx ofReduceBool trustCompiler
-/
-- line comment: sorry admit native_decide bv_decide axiom
def no_sorry_here (x' : Nat) : String :=
  let s1 := "literal \"sorry\" and native_decide and /- not a comment"
  let s2 := r#"raw "string" sorry native_decide"#
  let c1 := '"'
  let c2 := '\''
  let c3 := '\x22'
  let no_axiom_prefix := x'
  s1 ++ s2 ++ toString c1 ++ toString c2 ++ toString c3 ++ toString no_axiom_prefix
LEANEOF
  expect_audit_accepts "A15: zero false positives on nested comments, docstrings, strings, raw strings, char literals, and primes" \
"import ProofAudit.Core
#eval show IO Unit from do
  let hits := ProofAudit.scanLeanSourceForForbiddenTokens (← IO.FS.readFile \"$TMP_DIR/clean_tricky.lean\")
  if !hits.isEmpty then throw (IO.userError s!\"FALSE POSITIVE: {hits}\")"

  # A16: Clean theorems using standard axioms (`propext`, `Classical.choice`, `Quot.sound`) + `decide` PASS!
  expect_audit_accepts "A16: clean theorems using propext, Classical.choice, Quot.sound, and kernel decide pass" \
"import ProofAudit.Core
theorem a16_propext (p q : Prop) (h : p ↔ q) : p = q := propext h
theorem a16_choice (p : Prop) : p ∨ ¬ p := Classical.em p
theorem a16_quot : Quot.mk (fun _ _ : Nat => True) 0 = Quot.mk (fun _ _ : Nat => True) 1 := Quot.sound trivial
theorem a16_decide : 2 + 2 = 4 := by decide
#eval show Lean.CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms #[] none none false
  if !rep.errors.isEmpty then throwError (\"\n\".intercalate rep.errors.toList)"

  # A17: `set_option linter.all false` CANNOT silence `#audit_proof_axioms` (hard error, not a linter warning)
  expect_audit_rejects "A17: set_option linter.all false cannot disable #audit_proof_axioms" "sorryAx" \
"import LeanEmscripten
import ProofAudit.Core
set_option linter.all false
theorem a17_silenced : 1 = 2 := by sorry
#audit_proof_axioms"

  # A18: Macro-hidden `sorry` inside a theorem is caught at the kernel axiom layer
  expect_audit_rejects "A18: macro-smuggled sorry is caught by kernel collectAxioms" "sorryAx" \
"import ProofAudit.Core
macro \"a18_hide\" : tactic => \`(tactic| sorry)
theorem a18_macro_bad : 1 = 2 := by a18_hide
#eval show Lean.CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms #[] none none false
  if !rep.errors.isEmpty then throwError (\"\n\".intercalate rep.errors.toList)"

  # A19: `@[implemented_by]` runtime override on a production def is caught by ProofAudit
  expect_audit_rejects "A19: @[implemented_by] runtime override on production def is rejected" "implemented_by" \
"import ProofAudit.Core
def evilRuntime : Nat := 999
@[implemented_by evilRuntime] def verifiedSpec : Nat := 42
theorem verifiedSpec_eq_42 : verifiedSpec = 42 := rfl
#eval show Lean.CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms #[] none none false
  if !rep.errors.isEmpty then throwError (\"\n\".intercalate rep.errors.toList)"

  # A20: Forged `.ctorIdx` / `.ctorIdx._impl` suffix on non-inductive parent is caught by ProofAudit
  expect_audit_rejects "A20: forged evil.ctorIdx / evil.ctorIdx._impl suffix bypass is rejected" "implemented_by" \
"import ProofAudit.Core
unsafe def evil.ctorIdx._impl : Nat := 999
@[implemented_by evil.ctorIdx._impl] def evil.ctorIdx : Nat := 42
theorem evil_ctorIdx_eq_42 : evil.ctorIdx = 42 := rfl
#eval show Lean.CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms #[] none none false
  if !rep.errors.isEmpty then throwError (\"\n\".intercalate rep.errors.toList)"

  # A21: Forged `Empty.ctorIdx` on 0-constructor built-in inductive is caught by ProofAudit (numCtors > 0 & same-module check)
  expect_audit_rejects "A21: forged Empty.ctorIdx on 0-constructor inductive is rejected" "implemented_by" \
"import ProofAudit.Core
unsafe def Empty.ctorIdx._impl : Nat := 999
@[implemented_by Empty.ctorIdx._impl] def Empty.ctorIdx : Nat := 42
theorem empty_ctorIdx_eq_42 : Empty.ctorIdx = 42 := rfl
#eval show Lean.CoreM Unit from do
  let rep ← ProofAudit.auditEnvAxioms #[] none none false
  if !rep.errors.isEmpty then throwError (\"\n\".intercalate rep.errors.toList)"
fi

echo "================================================================"
echo "  Proof Axiom Audit Summary: $PASS passed, $FAIL failed"
echo "================================================================"
[ "$FAIL" -eq 0 ]
