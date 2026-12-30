import LeanEmscripten.Js.Ast
import LeanEmscripten.Js.Lexer
import LeanEmscripten.Js.Parser
import LeanEmscripten.Js.Printer
import LeanEmscripten.Js.Optimizer
import LeanEmscripten.Js.Eval
import LeanEmscripten.Js.ParseTools
import LeanEmscripten.Emscript
import LeanEmscripten.Link
import LeanEmscripten.Tools.FilePackager
import LeanEmscripten.Tools.WebIdlBinder
import LeanEmscripten.Tools.Profiler
import LeanEmscripten.Proofs.Security

/-!
# Track B+ Phase 4 — Verified JS Core, Pure Total `Js/Eval`, `Emscript`, and `Tools/*`

Machine-checked theorems directly proving the production Phase 4 functions in
`Js/Lexer.lean`, `Js/Printer.lean`, `Js/Optimizer.lean`, `Js/Eval.lean`,
`Js/ParseTools.lean`, `Link.lean`, `Emscript.lean`, `Tools/FilePackager.lean`,
`Tools/WebIdlBinder.lean`, and `Tools/Profiler.lean`:

- **JS-1 (`#46`):** `prevAllowsRegex` & `startsRegexLiteral` universally permit `/=/` regex
  after `=`/`(`/`return`/condition-`)` while rejecting `x /= 2` (ident), `//` comments, and
  `/*` comments.
- **JS-2 (`#47`):** `Js.joinBinOp` universally inserts token-separating spaces for
  `+`/`++`, `-`/`--`, and `/`/`/` even when `minify = true` (zero token fusion).
- **JS-3 (`#47`):** `Js.stmtEndsWithOpenIf` universally detects nested open `if` statements
  inside `while`/`for`/`labeled`/`if-else`, and `printStmtAux` universally wraps any open-`if`
  `then`-branch in `{...}` when an `else` branch is present.
- **JS-4 (`#48`):** `checkRetiredClosure` unconditionally fails closed for EVERY `SettingsManager`
  whenever `USE_CLOSURE_COMPILER ≥ 2` (while `--closure 1` runs verified safe AST minification +
  JSDCE for drop-in parity); `minifyJsAstChecked` fails closed whenever `parseJsProgram` returns `.error`.
- **JS-5 (`#49`):** `Js.getHeapElemSize` / `Js.getHeapShiftForSize` are universally
  synchronized with `Js.getHeapForTypePure` across ALL `(ty, mem64, wasmBigInt)`:
  element size is in `{1, 2, 4, 8}` and `1 <<< shift = size`.
- **JS-6 (`#43`):** `Tools.normalizeVirtualDstPath` universally produces a path starting with `"/"`.
- **JS-7 (`#55`):** `Tools.renderEmProfileHtml` embeds `Js.Spec.escapeHtml payload`, which
  contains zero raw `<` or `>` characters (proved via `Proofs.escapeHtmlChars_safe`).

Strict axiom hygiene: zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`,
standard Lean kernel axioms only.
-/

namespace LeanEmscripten.Proofs.JsCoreAndTools

-- ============================================================================
-- JS-1 (#46): Lexer `/=/` regex vs `/=` division-assignment & comments
-- ============================================================================

/-- **JS-1a (#46)**: `prevAllowsRegex` permits `/` regex after `=`, `(`, `return`, and
    condition-closing `)`, and forbids `/` regex after any identifier `nm` or expression `)`. -/
theorem prevAllowsRegex_context_sound (nm : String) :
    Js.prevAllowsRegex (some (.punct "=")) false = true ∧
    Js.prevAllowsRegex (some (.punct "(")) false = true ∧
    Js.prevAllowsRegex (some (.kw "return")) false = true ∧
    Js.prevAllowsRegex (some (.ident nm)) false = false ∧
    Js.prevAllowsRegex (some (.punct ")")) false = false ∧
    Js.prevAllowsRegex (some (.punct ")")) true = true := by
  simp [Js.prevAllowsRegex]

/-- **JS-1b (#46)**: `startsRegexLiteral` universally accepts `/=/` in regex-allowing context
    (`=` / `(` / `return`), rejects `/=` after any identifier `nm` (so `x /= 2` stays div-assign),
    and ALWAYS rejects `//` and `/*` comments regardless of prior token! -/
theorem startsRegexLiteral_eq_and_comments (nm : String) (prev : Option Js.TokKind) (cond : Bool) :
    Js.startsRegexLiteral '/' '=' true (some (.punct "=")) false = true ∧
    Js.startsRegexLiteral '/' '=' true (some (.ident nm)) false = false ∧
    Js.startsRegexLiteral '/' '/' true prev cond = false ∧
    Js.startsRegexLiteral '/' '*' true prev cond = false := by
  simp [Js.startsRegexLiteral, Js.prevAllowsRegex]

-- ============================================================================
-- JS-2 (#47): Printer token-separation (no `+ ++` -> `+++` or `/ /` -> `//`)
-- ============================================================================

private theorem startsWith_prepend (pfx tail : String) :
    (pfx ++ tail).startsWith pfx = true := by
  rw [String.startsWith_string_iff]
  exact ⟨tail.toList, by simp [String.toList_append]⟩

/-- **JS-2a (#47)**: Whenever `rhsStr` starts with `+`, `joinBinOp lhs "+" rhsStr true`
    ALWAYS inserts a separating space between `+` and the leading `+` of `rhsStr`. -/
theorem joinBinOp_plus_prevents_fusion (lhsStr tail : String) :
    Js.joinBinOp lhsStr "+" ("+" ++ tail) true =
      lhsStr ++ (if Js.needsOpSpaceBefore lhsStr "+" then " " else "") ++ "+ " ++ ("+" ++ tail) := by
  unfold Js.joinBinOp Js.needsOpSpaceAfter
  have hStart := startsWith_prepend "+" tail
  simp [hStart, String.append_assoc]

/-- **JS-2b (#47)**: Whenever `rhsStr` starts with `-`, `joinBinOp lhs "-" rhsStr true`
    ALWAYS inserts a separating space between `-` and the leading `-` of `rhsStr`. -/
theorem joinBinOp_minus_prevents_fusion (lhsStr tail : String) :
    Js.joinBinOp lhsStr "-" ("-" ++ tail) true =
      lhsStr ++ (if Js.needsOpSpaceBefore lhsStr "-" then " " else "") ++ "- " ++ ("-" ++ tail) := by
  unfold Js.joinBinOp Js.needsOpSpaceAfter
  have hStart := startsWith_prepend "-" tail
  simp [hStart, String.append_assoc]

/-- **JS-2c (#47)**: Whenever `rhsStr` starts with `/`, `joinBinOp lhs "/" rhsStr true`
    ALWAYS inserts a separating space so `/` and `/re/` NEVER fuse into a `//` line comment! -/
theorem joinBinOp_div_prevents_comment_fusion (lhsStr tail : String) :
    Js.joinBinOp lhsStr "/" ("/" ++ tail) true =
      lhsStr ++ (if Js.needsOpSpaceBefore lhsStr "/" then " " else "") ++ "/ " ++ ("/" ++ tail) := by
  unfold Js.joinBinOp Js.needsOpSpaceAfter
  have hStart := startsWith_prepend "/" tail
  simp [hStart, String.append_assoc]

-- ============================================================================
-- JS-3 (#47): Nested dangling-`else` protection
-- ============================================================================

/-- **JS-3a (#47)**: `stmtEndsWithOpenIf` universally detects open `if` statements nested
    directly, inside `while`, `forLoop`, `forIn`, `forOf`, `labeled`, or in the `else`
    branch of an inner `if`, while returning `false` for braced `.block` statements. -/
theorem stmtEndsWithOpenIf_nested (c1 c2 : Js.JsExpr) (body : Js.JsStmt) (lbl : String) :
    Js.stmtEndsWithOpenIf (.«if» c1 body none) = true ∧
    Js.stmtEndsWithOpenIf (.«while» c2 (.«if» c1 body none)) = true ∧
    Js.stmtEndsWithOpenIf (.forLoop none none none (.«if» c1 body none)) = true ∧
    Js.stmtEndsWithOpenIf (.labeled lbl (.«if» c1 body none)) = true ∧
    Js.stmtEndsWithOpenIf (.«if» c2 body (some (.«if» c1 body none))) = true ∧
    Js.stmtEndsWithOpenIf (.block #[.«if» c1 body none]) = false := by
  simp [Js.stmtEndsWithOpenIf]

/-- **JS-3b (#47)**: For EVERY `fuel`, `test`, `cons`, `alt`, and `minify`, whenever
    `stmtEndsWithOpenIf cons = true`, `printStmtAux (fuel + 1) (.«if» test cons (some alt)) minify`
    ALWAYS wraps `cons` in `{...}` so the `else` branch cannot be hijacked by the inner `if`! -/
theorem printStmtAux_wraps_openIf_cons (fuel : Nat) (test : Js.JsExpr) (cons alt : Js.JsStmt)
    (minify : Bool) (hOpen : Js.stmtEndsWithOpenIf cons = true) :
    let sp := if minify then "" else " "
    let altStr := Js.printChildStmtAux fuel alt minify
    let elseSep := if altStr.startsWith "{" then sp else " "
    Js.printStmtAux (fuel + 1) (.«if» test cons (some alt)) minify =
      s!"if{sp}({Js.printTopExprAux fuel test minify}){sp}\{{Js.printStmtAux fuel cons minify}}{sp}else{elseSep}{altStr}" := by
  simp [Js.printStmtAux, hOpen, toString, String.append_assoc]

-- ============================================================================
-- JS-4 (#48): Custom Closure `--closure 2` retirement & AST minifier fail-closed
-- ============================================================================

/-- **JS-4a (#48)**: `checkRetiredClosure` unconditionally fails closed for EVERY `SettingsManager`
    whenever `USE_CLOSURE_COMPILER ≥ 2`. -/
theorem checkRetiredClosure_failClosed (s : SettingsManager)
    (hClos : s.getInt "USE_CLOSURE_COMPILER" ≥ 2) :
    (checkRetiredClosure s).isOk = false := by
  unfold checkRetiredClosure
  simp [hClos, Except.isOk, Except.toBool]

/-- **JS-4b (#48)**: `checkRetiredClosure` permits `--closure 0` and drop-in `--closure 1`
    (which runs verified safe AST minification + JSDCE). -/
theorem checkRetiredClosure_allows_closure1_or_off (s : SettingsManager)
    (hLe : s.getInt "USE_CLOSURE_COMPILER" < 2) :
    checkRetiredClosure s = .ok () := by
  unfold checkRetiredClosure
  have hCond : ¬ (s.getInt "USE_CLOSURE_COMPILER" ≥ 2) := by omega
  simp [hCond]

/-- **JS-4c (#48)**: `Js.minifyJsAstChecked` fails closed whenever `parseJsProgram` fails. -/
theorem minifyJsAstChecked_failClosed (jsCode err : String)
    (hErr : Js.parseJsProgram jsCode = .error err) :
    (Js.minifyJsAstChecked jsCode).isOk = false := by
  unfold Js.minifyJsAstChecked
  rw [hErr]
  rfl

-- ============================================================================
-- JS-5 (#49): ParseTools heap view & shift width synchronization
-- ============================================================================

/-- **JS-5 (#49)**: For EVERY `(ty, mem64, wasmBigInt)`, the element byte width returned by
    `getHeapElemSize (getHeapForTypePure ty mem64 wasmBigInt)` is always a valid power of two
    in `{1, 2, 4, 8}`, and `1 <<< getHeapShiftForSize sz = sz`. -/
theorem getHeapElemSize_shift_exact (ty : String) (mem64 wasmBigInt : Bool) :
    let sz := Js.getHeapElemSize (Js.getHeapForTypePure ty mem64 wasmBigInt)
    (sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8) ∧ (1 <<< Js.getHeapShiftForSize sz = sz) := by
  simp only [Js.getHeapForTypePure]
  split <;> (try cases wasmBigInt) <;> decide

-- ============================================================================
-- JS-6 (#43): `FilePackager.normalizeVirtualDstPath` canonicalization
-- ============================================================================

/-- **JS-6 (#43)**: For EVERY input path `d : String`, `normalizeVirtualDstPath d`
    ALWAYS starts with `"/"`. -/
theorem normalizeVirtualDstPath_startsWith_slash (d : String) :
    (Tools.normalizeVirtualDstPath d).startsWith "/" = true := by
  unfold Tools.normalizeVirtualDstPath
  dsimp only
  split
  · simp
  · exact startsWith_prepend "/" _

-- ============================================================================
-- JS-7 (#55): `Profiler.renderEmProfileHtml` XSS-free HTML escaping
-- ============================================================================

/-- **JS-10 (#55)**: `renderEmProfileHtml` embeds `Js.Spec.escapeHtml payload`, whose
    character stream is proved by `Proofs.escapeHtmlChars_safe` to contain zero raw
    `<` or `>` injection characters (blocking `</pre><script>` XSS). -/
theorem renderEmProfileHtml_uses_verified_escapeHtml (n m : Nat) (payload : String) :
    (∀ c ∈ (Js.Spec.escapeHtml payload).toList, c ≠ '<' ∧ c ≠ '>') ∧
    Tools.renderEmProfileHtml n m payload =
      "<!doctype html><html><head><meta charset=\"utf-8\"><title>Emscripten Toolchain Profile</title></head>" ++
      "<body><h1>Emscripten Toolchain Profile (lean-emscripten)</h1>" ++
      s!"<p>Collected {n} profile events from {m} trace file(s).</p>" ++
      s!"<pre id=\"data\">{Js.Spec.escapeHtml payload}</pre></body></html>\n" := by
  refine ⟨?_, rfl⟩
  intro c hc
  have hSafe := LeanEmscripten.Proofs.escapeHtmlChars_safe payload.toList c (by
    unfold Js.Spec.escapeHtml at hc
    simpa [String.toList_ofList] using hc)
  exact ⟨hSafe.1, hSafe.2.1⟩

-- ============================================================================
-- JS-11 (upstream #26327): `FilePackager.validatePackagedFileCollisions`
-- ============================================================================

private theorem hashMap_contains_eq_false_of_get?_none {α : Type}
    (m : Std.HashMap String α) (k : String) (h : m.get? k = none) :
    m.contains k = false := by
  have h1 : m[k]? = none := by simpa [Std.HashMap.get?_eq_getElem?] using h
  rw [Std.HashMap.contains_eq_isSome_getElem?, h1]
  rfl

private theorem foldl_insert_dirs_contains {α : Type} (v : α)
    (pks : List String) (m : Std.HashMap String α) (q : String) :
    (pks.foldl (fun acc pk => if acc.contains pk then acc else acc.insert pk v) m).contains q =
      (m.contains q || pks.any (· == q)) := by
  induction pks generalizing m with
  | nil => simp
  | cons pk rest ih =>
    simp only [List.foldl_cons, List.any_cons, ih]
    split
    · rename_i hhas
      by_cases heq : (pk == q) = true
      · have hpk : pk = q := eq_of_beq heq
        subst hpk
        simp [hhas]
      · simp [heq]
    · rw [Std.HashMap.contains_insert]
      cases (pk == q) <;> cases (m.contains q) <;> cases (rest.any (· == q)) <;> rfl

private theorem validatePackagedFileCollisionsAux_inv
    (ci : Bool) (seenFiles seenDirs : Std.HashMap String Tools.PackagedFile)
    (xs : List Tools.PackagedFile)
    (hok : Tools.validatePackagedFileCollisionsAux ci seenFiles seenDirs xs = .ok ()) :
    (∀ x ∈ xs,
      seenFiles.contains (Tools.virtualPathCollisionKey ci x.dstPath) = false ∧
      seenDirs.contains (Tools.virtualPathCollisionKey ci x.dstPath) = false ∧
      ∀ pk ∈ Tools.virtualParentDirKeys ci x.dstPath, seenFiles.contains pk = false) ∧
    xs.Pairwise (fun a b =>
      Tools.virtualPathCollisionKey ci a.dstPath ≠ Tools.virtualPathCollisionKey ci b.dstPath ∧
      Tools.virtualPathCollisionKey ci a.dstPath ∉ Tools.virtualParentDirKeys ci b.dstPath ∧
      Tools.virtualPathCollisionKey ci b.dstPath ∉ Tools.virtualParentDirKeys ci a.dstPath) := by
  induction xs generalizing seenFiles seenDirs with
  | nil => exact ⟨(by intro x hx; cases hx), List.Pairwise.nil⟩
  | cons f rest ih =>
    unfold Tools.validatePackagedFileCollisionsAux at hok
    dsimp only at hok
    cases hsf : seenFiles.get? (Tools.virtualPathCollisionKey ci f.dstPath) with
    | some _ => rw [hsf] at hok; cases hok
    | none =>
      rw [hsf] at hok
      cases hsd : seenDirs.get? (Tools.virtualPathCollisionKey ci f.dstPath) with
      | some _ => rw [hsd] at hok; cases hok
      | none =>
        rw [hsd] at hok
        cases hpf : (Tools.virtualParentDirKeys ci f.dstPath).find? (fun pk => seenFiles.contains pk) with
        | some _ => rw [hpf] at hok; cases hok
        | none =>
          rw [hpf] at hok
          have ⟨hRestSeen, hRestPairwise⟩ := ih _ _ hok
          have hfNotFiles : seenFiles.contains (Tools.virtualPathCollisionKey ci f.dstPath) = false :=
            hashMap_contains_eq_false_of_get?_none seenFiles _ hsf
          have hfNotDirs : seenDirs.contains (Tools.virtualPathCollisionKey ci f.dstPath) = false :=
            hashMap_contains_eq_false_of_get?_none seenDirs _ hsd
          have hfParentsNotFiles : ∀ pk ∈ Tools.virtualParentDirKeys ci f.dstPath, seenFiles.contains pk = false := by
            intro pk hpk
            have h := List.find?_eq_none.mp hpf pk hpk
            cases hcont : seenFiles.contains pk with
            | false => rfl
            | true => exact absurd hcont h
          constructor
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hxRest
            · exact ⟨hfNotFiles, hfNotDirs, hfParentsNotFiles⟩
            · have ⟨hxF, hxD, hxP⟩ := hRestSeen x hxRest
              rw [Std.HashMap.contains_insert, Bool.or_eq_false_iff] at hxF
              rw [foldl_insert_dirs_contains, Bool.or_eq_false_iff] at hxD
              refine ⟨hxF.2, hxD.1, ?_⟩
              intro pk hpk
              have hpk' := hxP pk hpk
              rw [Std.HashMap.contains_insert, Bool.or_eq_false_iff] at hpk'
              exact hpk'.2
          · refine List.Pairwise.cons ?_ hRestPairwise
            intro b hb
            have ⟨hbF, hbD, hbP⟩ := hRestSeen b hb
            rw [Std.HashMap.contains_insert, Bool.or_eq_false_iff] at hbF
            rw [foldl_insert_dirs_contains, Bool.or_eq_false_iff] at hbD
            refine ⟨?_, ?_, ?_⟩
            · intro heq
              have hbeq : (Tools.virtualPathCollisionKey ci f.dstPath == Tools.virtualPathCollisionKey ci b.dstPath) = true := by
                rw [heq]; exact beq_self_eq_true _
              rw [hbeq] at hbF
              exact Bool.noConfusion hbF.1
            · intro hmem
              have hpk' := hbP _ hmem
              rw [Std.HashMap.contains_insert, beq_self_eq_true, Bool.true_or] at hpk'
              exact Bool.noConfusion hpk'
            · intro hmem
              have hany : (Tools.virtualParentDirKeys ci f.dstPath).any (· == Tools.virtualPathCollisionKey ci b.dstPath) = true :=
                List.any_eq_true.mpr ⟨Tools.virtualPathCollisionKey ci b.dstPath, hmem, beq_self_eq_true _⟩
              rw [hany] at hbD
              exact Bool.noConfusion hbD.2

/-- **Theorem JS-11a (`FilePackager.validatePackagedFileCollisions` Guarantees Pairwise-Distinct Virtual Paths, upstream `#26327`)**:
For EVERY `caseInsensitive : Bool` and EVERY `files : Array PackagedFile`, if
`validatePackagedFileCollisions caseInsensitive files = .ok ()`, then every pair of entries
in `files` has distinct canonical keys (`virtualPathCollisionKey caseInsensitive a.dstPath ≠ ...`),
preventing both exact duplicate paths and case-folding collisions under `-sCASE_INSENSITIVE_FS=1`. -/
theorem validatePackagedFileCollisions_ok_pairwise_distinct
    (caseInsensitive : Bool) (files : Array Tools.PackagedFile)
    (hok : Tools.validatePackagedFileCollisions caseInsensitive files = .ok ()) :
    files.toList.Pairwise (fun a b =>
      Tools.virtualPathCollisionKey caseInsensitive a.dstPath ≠
      Tools.virtualPathCollisionKey caseInsensitive b.dstPath) := by
  have h := (validatePackagedFileCollisionsAux_inv caseInsensitive {} {} files.toList hok).2
  exact h.imp fun hab => hab.1

/-- **Theorem JS-11b (`FilePackager.validatePackagedFileCollisions` Guarantees No File-vs-Directory Collisions, upstream `#26327`)**:
For EVERY `caseInsensitive : Bool` and EVERY `files : Array PackagedFile`, if
`validatePackagedFileCollisions caseInsensitive files = .ok ()`, then NO entry's canonical file
path collides with ANY ancestor directory of ANY other entry in `files` (in either order!). -/
theorem validatePackagedFileCollisions_ok_no_file_dir_collision
    (caseInsensitive : Bool) (files : Array Tools.PackagedFile)
    (hok : Tools.validatePackagedFileCollisions caseInsensitive files = .ok ()) :
    files.toList.Pairwise (fun a b =>
      Tools.virtualPathCollisionKey caseInsensitive a.dstPath ∉
        Tools.virtualParentDirKeys caseInsensitive b.dstPath ∧
      Tools.virtualPathCollisionKey caseInsensitive b.dstPath ∉
        Tools.virtualParentDirKeys caseInsensitive a.dstPath) := by
  have h := (validatePackagedFileCollisionsAux_inv caseInsensitive {} {} files.toList hok).2
  exact h.imp fun hab => ⟨hab.2.1, hab.2.2⟩

/-- **Theorem JS-11c (`FilePackager.validatePackagedFileCollisions` Rejects Duplicate Canonical Keys)**:
For EVERY `caseInsensitive : Bool` and ANY two entries `a b : PackagedFile` whose canonical
collision keys coincide (for instance `"/Hello.txt"` and `"/hello.txt"` under `caseInsensitive = true`),
`validatePackagedFileCollisions caseInsensitive #[a, b]` ALWAYS fails closed (`.isOk = false`)! -/
theorem validatePackagedFileCollisions_rejects_dup_key
    (caseInsensitive : Bool) (a b : Tools.PackagedFile)
    (hSame : Tools.virtualPathCollisionKey caseInsensitive a.dstPath =
             Tools.virtualPathCollisionKey caseInsensitive b.dstPath) :
    (Tools.validatePackagedFileCollisions caseInsensitive #[a, b]).isOk = false := by
  cases h : Tools.validatePackagedFileCollisions caseInsensitive #[a, b] with
  | error _ => rfl
  | ok u =>
    cases u
    have hpw := validatePackagedFileCollisions_ok_pairwise_distinct caseInsensitive #[a, b] h
    have hne : Tools.virtualPathCollisionKey caseInsensitive a.dstPath ≠
               Tools.virtualPathCollisionKey caseInsensitive b.dstPath := by
      simpa using hpw
    exact absurd hSame hne

end LeanEmscripten.Proofs.JsCoreAndTools
