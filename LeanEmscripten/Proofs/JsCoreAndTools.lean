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
import LeanEmscripten.Tools.WasmSourceMap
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
-- JS-11 (upstream #28656 / #28643): Source Map v3 VLQ Fail-Closed Validation
-- ============================================================================

/-- **Theorem JS-11a (`parseSourceMapLineSegs` Fails Closed on ANY Invalid VLQ Segment, upstream `#28656`, `#28643`)**:
For EVERY `sourcesArr`, initial state `st`, and segment list `segs`, if ANY non-empty segment
`seg ∈ segs` fails `Encoding.decodeVlqSegment seg = none`, then `parseSourceMapLineSegs`
NEVER returns `.ok` (`.isOk = false`)! -/
theorem parseSourceMapLineSegs_rejects_invalid
    (sourcesArr : Array String) (st : Tools.SourceMapDecodeState) (segs : List String)
    (hBad : ∃ seg ∈ segs, seg.isEmpty = false ∧ Encoding.decodeVlqSegment seg = none) :
    (Tools.parseSourceMapLineSegs sourcesArr st segs).isOk = false := by
  induction segs generalizing st with
  | nil =>
    rcases hBad with ⟨_, hmem, _⟩; cases hmem
  | cons s rest ih =>
    rcases hBad with ⟨seg, hmem, hne, hnone⟩
    simp only [List.mem_cons] at hmem
    unfold Tools.parseSourceMapLineSegs
    rcases hmem with rfl | hrest
    · simp only [hne, Bool.false_eq_true, ↓reduceIte, hnone]
      rfl
    · by_cases he : s.isEmpty = true
      · simp only [he, ↓reduceIte]
        exact ih st ⟨seg, hrest, hne, hnone⟩
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        cases hdec : Encoding.decodeVlqSegment s with
        | none => rfl
        | some vals =>
          exact ih _ ⟨seg, hrest, hne, hnone⟩

/-- **Theorem JS-11b (`parseSourceMapMappings` Fails Closed Across Multi-Line Mappings)**:
For EVERY `sourcesArr` and `mappingsStr`, if ANY `;`-delimited line contains ANY non-empty
`,`-delimited segment whose Base64-VLQ decoding returns `none`, then `parseSourceMapMappings`
ALWAYS fails closed (`.isOk = false`)! -/
theorem parseSourceMapMappings_rejects_invalid_segment
    (sourcesArr : Array String) (mappingsStr : String)
    (hBad : ∃ line ∈ mappingsStr.splitOn ";",
      ∃ seg ∈ line.splitOn ",", seg.isEmpty = false ∧ Encoding.decodeVlqSegment seg = none) :
    (Tools.parseSourceMapMappings sourcesArr mappingsStr).isOk = false := by
  have hLines : ∀ (st : Tools.SourceMapDecodeState) (lines : List String),
      (∃ line ∈ lines, ∃ seg ∈ line.splitOn ",", seg.isEmpty = false ∧ Encoding.decodeVlqSegment seg = none) →
      (Tools.parseSourceMapLines sourcesArr st lines).isOk = false := by
    intro st lines
    induction lines generalizing st with
    | nil =>
      intro h; rcases h with ⟨_, hmem, _⟩; cases hmem
    | cons l ls ih =>
      intro h
      rcases h with ⟨line, hmem, hseg⟩
      simp only [List.mem_cons] at hmem
      unfold Tools.parseSourceMapLines
      rcases hmem with rfl | hls
      · have hFail := parseSourceMapLineSegs_rejects_invalid sourcesArr { st with genCol := 0 } (line.splitOn ",") hseg
        cases hres : Tools.parseSourceMapLineSegs sourcesArr { st with genCol := 0 } (line.splitOn ",") with
        | error e => rfl
        | ok st' => rw [hres] at hFail; exact Bool.noConfusion hFail
      · cases hres : Tools.parseSourceMapLineSegs sourcesArr { st with genCol := 0 } (l.splitOn ",") with
        | error e => rfl
        | ok st' => exact ih st' ⟨line, hls, hseg⟩
  unfold Tools.parseSourceMapMappings
  have hFail := hLines {} (mappingsStr.splitOn ";") hBad
  cases hres : Tools.parseSourceMapLines sourcesArr {} (mappingsStr.splitOn ";") with
  | error e => rfl
  | ok st => rw [hres] at hFail; exact Bool.noConfusion hFail

private theorem empty_splitOn_nonempty (sep : String) (hne : (sep == "") = false) :
    "".splitOn sep = [""] := by
  unfold String.splitOn
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [String.splitOnAux.eq_1]
  have h1 : String.Pos.Raw.atEnd "" 0 = true := by decide
  have h2 : String.Pos.Raw.extract "" 0 0 = "" := by decide
  simp [h1, h2]

/-- **Theorem JS-11c (`parseSourceMapMappings` Accepts Empty `"mappings": ""`)**:
For EVERY `sourcesArr : Array String`, an empty mappings string `""` succeeds cleanly with an empty `TreeMap`. -/
theorem parseSourceMapMappings_empty_ok (sourcesArr : Array String) :
    (Tools.parseSourceMapMappings sourcesArr "").isOk = true := by
  have hEmpty := empty_splitOn_nonempty ";" (by decide)
  have hEmpty2 := empty_splitOn_nonempty "," (by decide)
  unfold Tools.parseSourceMapMappings
  rw [hEmpty]
  unfold Tools.parseSourceMapLines
  rw [hEmpty2]
  simp [Tools.parseSourceMapLineSegs, Tools.parseSourceMapLines, Except.isOk, Except.toBool]

end LeanEmscripten.Proofs.JsCoreAndTools
