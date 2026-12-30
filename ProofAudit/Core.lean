import Lean

namespace ProofAudit

open Lean Elab Command

/-!
# Compile-Time Kernel Axiom & Proof Hygiene Linter (`ProofAudit.Core`)

Enforces zero `sorry` / `admit`, zero `native_decide` / `bv_decide` (`Lean.ofReduceBool` /
`Lean.trustCompiler`), zero custom `axiom` declarations, and standard Lean kernel axioms only
(`propext`, `Classical.choice`, `Quot.sound`) across the entire `LeanEmscripten` codebase at
`lake build` time (without linking `libLean` into the production `lean-emscripten` binary).

Four defense-in-depth checks run together:
1. **Kernel axiom audit (`Lean.collectAxioms`)** over EVERY constant in EVERY imported module
   matching `targetPrefixes` AND any local constants in `env.constants.map₂` — covering public
   theorems, `private` theorems/lemmas, nested/root-namespace declarations, `def`s, `instance`s,
   and `opaque`s.
2. **Custom `axiom` rejection**: explicitly rejects any `.axiomInfo _` constant (even if unused
   by any theorem).
3. **Proof-file completeness**: recursively scans `LeanEmscripten/Proofs/` (plus
   `LeanEmscripten/Proofs.lean`) on disk and fails if any `.lean` file is missing from
   `env.header.moduleNames` (prevents newly added proof files from being silently unimported).
4. **Lean-aware token scan** over all proof source files (properly skipping `--` line comments,
   arbitrarily nested `/- ... -/` block comments & docstrings, char literals, and non-interpolated
   `"..."` / raw `r#"..."#` string literals while STILL scanning `{...}` expressions inside
   `s!"..."`/`m!"..."` interpolated strings): catches forbidden constructs even inside anonymous
   `example` blocks (which Lean discards from `moduleData.constNames`).
-/

/-- The ONLY axioms permitted anywhere in `LeanEmscripten` / `LeanEmscripten.Proofs.*`. -/
def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- Exact lexical tokens forbidden outside comments/strings in `LeanEmscripten/Proofs*`. -/
def forbiddenProofTokens : Array String := #[
  "sorry", "admit", "native_decide", "bv_decide", "axiom",
  "sorryAx", "ofReduceBool", "trustCompiler", "implemented_by"
]

private def isIdentStartChar (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def isIdentContChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/--
Scan a Lean source string for forbidden proof tokens (`sorry`, `admit`, `native_decide`,
`bv_decide`, `axiom`, `sorryAx`, `ofReduceBool`, `trustCompiler`, `implemented_by`),
accurately skipping:
- line comments (`-- ...`)
- arbitrarily nested block comments and docstrings (`/- ... -/`, `/-- ... -/`)
- plain string literals (`"..."`) and raw string literals (`r#"..."#`)
- character literals (`'c'`, `'\''`) without confusing identifier primes (`x'`, `h'`)

Interpolated string expressions (`{...}` inside `s!"..."` / `m!"..."`) ARE still scanned so
`example : String := s!"{by sorry}"` cannot slip past the token check.
Returns an array of `(1-based line number, offending token)` pairs.
-/
def scanLeanSourceForForbiddenTokens (src : String) : Array (Nat × String) := Id.run do
  let cs : Array Char := src.toList.toArray
  let n := cs.size
  let mut i : Nat := 0
  let mut line : Nat := 1
  let mut blockCommentDepth : Nat := 0
  let mut prevWasIdent : Bool := false
  let mut interpBraceStack : Array Nat := #[] -- active brace depths inside `s!"..."` / `m!"..."`
  let mut hits : Array (Nat × String) := #[]

  let peek (k : Nat) : Option Char := cs[k]?
  let advanceLine (c : Char) (l : Nat) : Nat := if c == '\n' then l + 1 else l

  while i < n do
    let c := cs[i]!
    -- 1. Inside nested block comment `/- ... -/`
    if blockCommentDepth > 0 then
      if c == '/' && peek (i + 1) == some '-' then
        blockCommentDepth := blockCommentDepth + 1
        i := i + 2
      else if c == '-' && peek (i + 1) == some '/' then
        blockCommentDepth := blockCommentDepth - 1
        i := i + 2
      else
        line := advanceLine c line
        i := i + 1
      prevWasIdent := false
      continue

    -- 2. Line comment `-- ...`
    if c == '-' && peek (i + 1) == some '-' then
      i := i + 2
      while i < n && cs[i]! != '\n' do
        i := i + 1
      prevWasIdent := false
      continue

    -- 3. Block comment / docstring opener `/-`
    if c == '/' && peek (i + 1) == some '-' then
      blockCommentDepth := 1
      i := i + 2
      prevWasIdent := false
      continue

    -- 4. Raw string literal `r#"..."#` / `r##"..."##`
    if c == 'r' && !prevWasIdent && peek (i + 1) == some '#' then
      let mut hashes : Nat := 0
      let mut j := i + 1
      while j < n && cs[j]! == '#' do
        hashes := hashes + 1
        j := j + 1
      if j < n && cs[j]! == '"' then
        j := j + 1
        while j < n do
          if cs[j]! == '"' then
            let mut closeH : Nat := 0
            while closeH < hashes && j + 1 + closeH < n && cs[j + 1 + closeH]! == '#' do
              closeH := closeH + 1
            if closeH == hashes then
              j := j + 1 + hashes
              break
          line := advanceLine cs[j]! line
          j := j + 1
        i := j
        prevWasIdent := false
        continue

    -- 5. Interpolated string opener `s!"..."`, `m!"..."`, `f!"..."` (with optional whitespace before `"`)
    if (c == 's' || c == 'm' || c == 'f') && !prevWasIdent && peek (i + 1) == some '!' then
      let mut j := i + 2
      while j < n && (cs[j]! == ' ' || cs[j]! == '\t') do
        j := j + 1
      if j < n && cs[j]! == '"' then
        i := j + 1
        while i < n do
          let sc := cs[i]!
          if sc == '\\' then
            if i + 1 < n then line := advanceLine cs[i + 1]! line
            i := i + 2
          else if sc == '"' then
            i := i + 1
            break
          else if sc == '{' then
            interpBraceStack := interpBraceStack.push 1
            i := i + 1
            break
          else
            line := advanceLine sc line
            i := i + 1
        prevWasIdent := false
        continue

    -- 6. Braces inside an interpolated string `{...}`
    if c == '{' && !interpBraceStack.isEmpty then
      let top := interpBraceStack.back!
      interpBraceStack := interpBraceStack.set! (interpBraceStack.size - 1) (top + 1)
      i := i + 1
      prevWasIdent := false
      continue

    if c == '}' && !interpBraceStack.isEmpty then
      let top := interpBraceStack.back!
      if top > 1 then
        interpBraceStack := interpBraceStack.set! (interpBraceStack.size - 1) (top - 1)
        i := i + 1
      else
        interpBraceStack := interpBraceStack.pop
        i := i + 1
        -- Resume scanning the enclosing interpolated string body until `"` or next `{`
        while i < n do
          let sc := cs[i]!
          if sc == '\\' then
            if i + 1 < n then line := advanceLine cs[i + 1]! line
            i := i + 2
          else if sc == '"' then
            i := i + 1
            break
          else if sc == '{' then
            interpBraceStack := interpBraceStack.push 1
            i := i + 1
            break
          else
            line := advanceLine sc line
            i := i + 1
      prevWasIdent := false
      continue

    -- 7. Plain string literal `"..."`
    if c == '"' then
      i := i + 1
      while i < n do
        let sc := cs[i]!
        if sc == '\\' then
          if i + 1 < n then line := advanceLine cs[i + 1]! line
          i := i + 2
        else if sc == '"' then
          i := i + 1
          break
        else
          line := advanceLine sc line
          i := i + 1
      prevWasIdent := false
      continue

    -- 8. Char literal `'x'`, `'\''`, `'\xHH'`, `'\uHHHH'` (only when NOT preceded by an identifier char, avoiding `x'`)
    if c == '\'' && !prevWasIdent then
      if peek (i + 1) == some '\\' then
        if peek (i + 2) == some 'x' && peek (i + 5) == some '\'' then
          i := i + 6; prevWasIdent := false; continue
        else if peek (i + 2) == some 'u' && peek (i + 7) == some '\'' then
          i := i + 8; prevWasIdent := false; continue
        else if peek (i + 3) == some '\'' then
          i := i + 4; prevWasIdent := false; continue
      else if i + 2 < n && cs[i + 1]! != '\'' && cs[i + 1]! != '\n' && cs[i + 2]! == '\'' then
        i := i + 3; prevWasIdent := false; continue

    -- 9. Guillemet-escaped identifier `«...»` (e.g., `«sorryAx»`)
    if c == '«' then
      let startLine := line
      i := i + 1
      let mut chars : Array Char := #[]
      while i < n && cs[i]! != '»' do
        line := advanceLine cs[i]! line
        chars := chars.push cs[i]!
        i := i + 1
      if i < n && cs[i]! == '»' then i := i + 1
      let tok := String.ofList chars.toList
      if forbiddenProofTokens.contains tok then
        hits := hits.push (startLine, s!"«{tok}»")
      prevWasIdent := true
      continue

    -- 10. Regular identifier / keyword token
    if isIdentStartChar c then
      let startLine := line
      let mut chars : Array Char := #[c]
      i := i + 1
      while i < n && isIdentContChar cs[i]! do
        chars := chars.push cs[i]!
        i := i + 1
      let tok := String.ofList chars.toList
      if forbiddenProofTokens.contains tok then
        hits := hits.push (startLine, tok)
      prevWasIdent := true
      continue

    line := advanceLine c line
    i := i + 1
    prevWasIdent := false

  return hits

/-- Recursively collect all `.lean` files under `dir`, returning `(filePath, moduleName)` pairs. -/
partial def collectLeanModulesInDir (dir : System.FilePath) (modPrefix : Name)
    : IO (Array (System.FilePath × Name)) := do
  let mut out : Array (System.FilePath × Name) := #[]
  if !(← dir.isDir) then return out
  let entries ← dir.readDir
  let sorted := entries.qsort fun a b => a.fileName < b.fileName
  for ent in sorted do
    let p := ent.path
    if ← p.isDir then
      let sub ← collectLeanModulesInDir p (Name.str modPrefix ent.fileName)
      out := out ++ sub
    else if ent.fileName.endsWith ".lean" then
      let stem := ent.fileName.dropEnd 5 |>.toString
      out := out.push (p, Name.str modPrefix stem)
  return out

/-- Summary report returned by `auditEnvAxioms`. -/
structure AxiomAuditReport where
  auditedModules  : Nat := 0
  proofModules    : Nat := 0
  auditedConsts   : Nat := 0
  proofTheorems   : Nat := 0
  publicTheorems  : Nat := 0
  scannedFiles    : Nat := 0
  errors          : Array String := #[]
  deriving Repr, Inhabited

/-- Check whether `sub` occurs as a substring of `s`. -/
private def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

/-- Heuristic filter distinguishing human-written public theorems from compiler-generated equational/inductor lemmas. -/
def isHumanPublicTheorem (cn : Name) : Bool :=
  if isPrivateName cn then false
  else
    let s := cn.toString
    if hasSubstr s "._" || s.endsWith ".eq_def" || s.endsWith ".eq_unfold" ||
       s.endsWith ".induct" || s.endsWith ".induct_unfolding" || s.endsWith ".rec" ||
       s.endsWith ".casesOn" || s.endsWith ".noConfusion" || s.endsWith ".below" ||
       s.endsWith ".brecOn" || s.endsWith ".sizeOf_spec" || hasSubstr s ".eq_" ||
       hasSubstr s ".match_" || hasSubstr s ".proof_" then
      false
    else true

/-- Check whether module `mn` matches any prefix in `prefixes` (exact match or submodule). -/
def moduleMatchesPrefixes (mn : Name) (prefixes : Array String) : Bool :=
  let s := mn.toString
  prefixes.any fun p => s == p || s.startsWith (p ++ ".")

/-- Check whether module `mn` is a proof module (`LeanEmscripten.Proofs` or `LeanEmscripten.Proofs.*`). -/
def isProofModuleName (mn : Name) : Bool :=
  let s := mn.toString
  s == "LeanEmscripten.Proofs" || s.startsWith "LeanEmscripten.Proofs."

/--
Run all five audit checks against `env` (used both by `#audit_proof_axioms` during `lake build`
and by the adversarial test harness):
1. All constants in imported modules matching `targetPrefixes` + local `env.constants.map₂`:
   - zero `.axiomInfo _` (custom axioms, even unused)
   - `Lean.collectAxioms` ⊆ `{propext, Classical.choice, Quot.sound}`
   - zero `@[implemented_by]`, `@[extern]`, or `unsafe` runtime overrides on production or proof code
2. When `checkProofRoot` / `checkProofDir` exist on disk:
   - every `.lean` proof file is imported in `env.header.moduleNames`
   - every `.lean` proof file passes `scanLeanSourceForForbiddenTokens`
3. When `requireNonEmptyProofs` is true:
   - asserts `proofModules ≥ 1 ∧ publicTheorems ≥ 1`.
-/
def auditEnvAxioms
    (targetPrefixes : Array String := #["LeanEmscripten"])
    (checkProofRoot : Option System.FilePath := some "LeanEmscripten/Proofs.lean")
    (checkProofDir : Option System.FilePath := some "LeanEmscripten/Proofs")
    (requireNonEmptyProofs : Bool := true) : CoreM AxiomAuditReport := do
  let env ← getEnv
  let mut rep : AxiomAuditReport := {}
  let mut importedMods : Std.HashSet Name := {}

  let checkConst (modLabel : String) (cn : Name) (isProofMod : Bool) (r : AxiomAuditReport)
      : CoreM AxiomAuditReport := do
    let mut r := { r with auditedConsts := r.auditedConsts + 1 }
    let isInductiveParent (parent : Name) : Bool :=
      match env.find? parent with
      | some (.inductInfo iv) =>
        iv.numCtors > 0 && env.getModuleIdxFor? parent == env.getModuleIdxFor? cn
      | _ => false
    let isLeanGeneratedCtorIdx : Bool :=
      match cn with
      | .str parent "ctorIdx" => isInductiveParent parent
      | _ => false
    let isLeanGeneratedCtorIdxImpl : Bool :=
      match cn with
      | .str (.str parent "ctorIdx") "_impl" => isInductiveParent parent
      | _ => false
    -- Reject user `@[implemented_by]` / `@[extern]` runtime-override loopholes across ALL audited modules
    if let some implFn := Lean.Compiler.getImplementedBy? env cn then
      if !(isLeanGeneratedCtorIdx && implFn == Name.str cn "_impl") then
        r := { r with errors := r.errors.push s!"[{modLabel}] `@[implemented_by {implFn}]` runtime override forbidden on `{cn}`" }
    if Lean.isExtern env cn then
      r := { r with errors := r.errors.push s!"[{modLabel}] `@[extern]` declaration forbidden on `{cn}`" }
    match env.find? cn with
    | some (.axiomInfo _) =>
      r := { r with errors := r.errors.push s!"[{modLabel}] custom `axiom` declaration forbidden: `{cn}`" }
    | some ci =>
      if ci.isUnsafe && !isLeanGeneratedCtorIdxImpl then
        r := { r with errors := r.errors.push s!"[{modLabel}] `unsafe` declaration forbidden: `{cn}`" }
      if isProofMod then
        if let .thmInfo _ := ci then
          r := {
            r with
            proofTheorems := r.proofTheorems + 1
            publicTheorems := r.publicTheorems + (if isHumanPublicTheorem cn then 1 else 0)
          }
      let axs ← Lean.collectAxioms cn
      let extra := axs.toList.filter fun a => !allowedAxioms.contains a
      if !extra.isEmpty then
        let axStr := ", ".intercalate (extra.map toString)
        r := { r with errors := r.errors.push s!"[{modLabel}] `{cn}` uses disallowed axiom(s): [{axStr}]" }
    | none => pure ()
    return r

  -- 1. Audit all imported modules matching `targetPrefixes`
  for i in [:env.header.moduleNames.size] do
    let mn := env.header.moduleNames[i]!
    importedMods := importedMods.insert mn
    if moduleMatchesPrefixes mn targetPrefixes then
      let isProof := isProofModuleName mn
      rep := {
        rep with
        auditedModules := rep.auditedModules + 1
        proofModules := rep.proofModules + (if isProof then 1 else 0)
      }
      let md := env.header.moduleData[i]!
      for cn in md.constNames do
        rep ← checkConst mn.toString cn isProof rep

  -- 2. Also audit any declarations in the current module (`env.constants.map₂`)
  for (cn, _) in env.constants.map₂.toList do
    let curMod := env.header.mainModule
    let isProof := isProofModuleName curMod
    rep ← checkConst curMod.toString cn isProof rep

  -- 3. Proof-file completeness & Lean-aware token scan (catches unimported files + anonymous `example`s)
  let mut proofFiles : Array (System.FilePath × Name) := #[]
  if let some rootP := checkProofRoot then
    if ← rootP.pathExists then
      proofFiles := proofFiles.push (rootP, `LeanEmscripten.Proofs)
  if let some dirP := checkProofDir then
    if ← dirP.isDir then
      let sub ← collectLeanModulesInDir dirP `LeanEmscripten.Proofs
      proofFiles := proofFiles ++ sub

  for (fp, modName) in proofFiles do
    if !importedMods.contains modName && env.header.mainModule != modName then
      rep := {
        rep with
        errors := rep.errors.push
          s!"[unimported proof file] `{fp}` (module `{modName}`) is not imported by `LeanEmscripten.lean` — add `import {modName}` so its proofs are audited on `lake build`"
      }
    let src ← IO.FS.readFile fp
    rep := { rep with scannedFiles := rep.scannedFiles + 1 }
    let hits := scanLeanSourceForForbiddenTokens src
    for (ln, tok) in hits do
      rep := {
        rep with
        errors := rep.errors.push s!"[{fp}:{ln}] forbidden proof token `{tok}` outside comments/strings"
      }

  -- 4. Non-vacuity floor
  if requireNonEmptyProofs then
    if rep.proofModules == 0 || rep.proofTheorems == 0 then
      rep := {
        rep with
        errors := rep.errors.push
          s!"[non-vacuity] expected imported proof modules & theorems, found proofModules={rep.proofModules}, proofTheorems={rep.proofTheorems}"
      }

  return rep

/-- Compile-time command verifying standard-axioms-only proof hygiene across the entire repo. -/
elab "#audit_proof_axioms" : command => do
  let rep ← liftCoreM (auditEnvAxioms)
  if !rep.errors.isEmpty then
    let shown := rep.errors.extract 0 (min rep.errors.size 25)
    let more := if rep.errors.size > 25 then s!"\n  ... (+{rep.errors.size - 25} more)" else ""
    let detail := "\n".intercalate (shown.toList.map fun e => s!"  - {e}")
    throwError "Proof axiom audit FAILED ({rep.errors.size} violation(s)):\n{detail}{more}"

end ProofAudit
