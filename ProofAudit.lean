import LeanEmscripten
import ProofAudit.Core

/-!
Compile-time proof & axiom enforcement target (included in `lakefile.toml`'s `defaultTargets`,
kept separate from `LeanEmscripten` so the production `lean-emscripten` binary never links `libLean`).
-/
#audit_proof_axioms
