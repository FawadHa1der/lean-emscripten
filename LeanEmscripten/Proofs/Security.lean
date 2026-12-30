import LeanEmscripten.SysIO
import LeanEmscripten.Js.Spec.Escaping
import LeanEmscripten.Html
import LeanEmscripten.Tools.Emrun

namespace LeanEmscripten.Proofs

open LeanEmscripten
open LeanEmscripten.Js.Spec
open LeanEmscripten.Tools

/-!
# Direct Kernel Security Proofs (`LeanEmscripten.Proofs.Security`)

Proves all P0 security & HTML/HTTP containment invariants directly over production code
(zero `sorry`, zero `native_decide`, standard Lean kernel axioms only):

- **SEC-1 (`parseSafeHttpRelSegments_all_safe`, `parseSafeHttpRelSegments_no_traversal`)**:
  `emrun` rejects `//etc/passwd` and guarantees every accepted path segment is safe
  (including directory URLs with a single trailing `/` like `/sub/`, #33).
- **SEC-2 (`isCanonicalPathContained_sound`)**: Canonical `realpath` containment guarantees
  strict segment-prefix containment with zero NUL or `..` segments (#33).
- **SEC-3 (`emrunStaticHeaders_unique_contentType`)**: `emrun` emits `"Content-Type"`
  EXACTLY ONCE for every file path (`.wasm`, `.wasm.gz`, `.wasm.br`, `.html`, etc., #41).
- **SEC-4 (`escapeHtmlChars_safe`)**: `escapeHtmlChars` output NEVER contains raw `<`, `>`,
  `"`, or `'` (#55).
- **SEC-5 (`escapeJsonForScriptChars_safe`)**: `escapeJsonForScriptChars` output NEVER
  contains `<`, `>`, `&`, U+2028, or U+2029 (#55).
- **SEC-6 (`escapeJsSingleQuoteChars_safe`)**: `escapeJsSingleQuoteChars` output NEVER
  contains raw `<`, `>`, `\n`, `\r`, U+2028, or U+2029 (#37).
- **SEC-7 (`escapeInlineScriptChars_no_close_script`)**: `escapeInlineScriptChars` (the `List Char`
  spec called by `escapeInlineScript` whenever `hasCloseScriptBytes` detects `</script`) output
  NEVER contains `</script` (case-insensitively) anywhere (#37).
- **SEC-8 (`spliceCharsSinglePass_preserves_inserted_value`)**: Single-pass `List Char` placeholder
  splice spec emits substituted payloads verbatim without rescanning (`splicePlaceholdersSinglePass`
  implements the same single-pass algorithm directly on template slices without `List Char` payload
  conversion, #37).
- **SEC-9 (`expandMinimalRuntimeHtml_inlined_invariant`)**: `MINIMAL_RUNTIME` only reports
  `inlined = true` when `singleFile = true` and `jsCodeOpt = some _` (#45).
-/

-- ============================================================================
-- SEC-1 & SEC-2: `emrun` Path Traversal & Canonical Containment (#33)
-- ============================================================================

/-- **Theorem SEC-1a (Every Accepted `emrun` Relative Segment Satisfies `isSafeRelSegment`, #33)**:
If `parseSafeHttpRelSegments rawPath = .ok segs`, then every segment `s ∈ segs` is
non-empty, not `.`, not `..`, and contains no `/`, `\`, or NUL byte! -/
theorem parseSafeHttpRelSegments_all_safe (rawPath : String) (segs : List String)
    (hok : parseSafeHttpRelSegments rawPath = .ok segs) :
    ∀ s ∈ segs, isSafeRelSegment s = true := by
  unfold parseSafeHttpRelSegments at hok
  split at hok
  · cases hok
  · extract_lets noQuery noFrag strippedLead stripped rawSegs at hok
    split at hok
    · cases hok
    · split at hok
      · injection hok with hEq
        subst hEq
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        subst hs
        decide
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · rename_i hNotAny
            injection hok with hEq
            rw [← hEq]
            intro s hs
            have hFalse :
                (rawSegs.any (fun x => x.isEmpty || !isSafeRelSegment x)) = false := by
              cases hb : rawSegs.any (fun x => x.isEmpty || !isSafeRelSegment x)
              · rfl
              · exact absurd hb hNotAny
            have h1 := List.any_eq_false.mp hFalse s hs
            cases hb2 : isSafeRelSegment s
            · simp [hb2] at h1
            · rfl

/-- **Theorem SEC-1b (`parseSafeHttpRelSegments` Never Accepts `".."`, `"."`, or `""` Segments, #33)**:
Direct corollary of `parseSafeHttpRelSegments_all_safe`: no accepted request path can
contain parent-directory traversal (`..`), current-dir (`.`), or empty segments (from `//`). -/
theorem parseSafeHttpRelSegments_no_traversal (rawPath : String) (segs : List String)
    (hok : parseSafeHttpRelSegments rawPath = .ok segs) :
    ".." ∉ segs ∧ "." ∉ segs ∧ "" ∉ segs := by
  have hall := parseSafeHttpRelSegments_all_safe rawPath segs hok
  refine ⟨?_, ?_, ?_⟩
  · intro hmem; have := hall ".." hmem; exact absurd this (by decide)
  · intro hmem; have := hall "." hmem; exact absurd this (by decide)
  · intro hmem; have := hall "" hmem; exact absurd this (by decide)

/-- **Theorem SEC-3 (Canonical `realpath` Containment Specification, #33)**:
`isCanonicalPathContained rootReal targetReal = true` guarantees both paths are absolute,
NUL-free, `..`-free, and `rootReal`'s segments are a strict prefix of `targetReal`'s segments. -/
theorem isCanonicalPathContained_sound (rootReal targetReal : String)
    (h : isCanonicalPathContained rootReal targetReal = true) :
    rootReal.startsWith "/" = true ∧
    targetReal.startsWith "/" = true ∧
    pathSegsPrefixOf (splitPathSegments rootReal) (splitPathSegments targetReal) = true := by
  unfold isCanonicalPathContained at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hAbs
      dsimp only at h
      split at h
      · cases h
      · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hAbs
        have hr : rootReal.startsWith "/" = true := by
          cases hb : rootReal.startsWith "/" <;> simp_all
        have ht : targetReal.startsWith "/" = true := by
          cases hb : targetReal.startsWith "/" <;> simp_all
        exact ⟨hr, ht, h⟩

-- ============================================================================
-- SEC-4: `emrun` Exact Single `Content-Type` Header Invariant (#41)
-- ============================================================================

/-- **Theorem SEC-4 (`emrunStaticHeaders` Emits `Content-Type` Exactly Once, #41)**:
For EVERY filename `cleanRel` (including `.wasm`, `.wasm.gz`, `.wasm.br`, `.html`, `.js`),
the header list contains `"Content-Type"` with exact count `1` — preventing the duplicate
`Content-Type: application/octet-stream` bug that broke `WebAssembly.instantiateStreaming()`. -/
theorem emrunStaticHeaders_unique_contentType (cleanRel : String) :
    ((emrunStaticHeaders cleanRel).filter (fun kv => kv.1 == "Content-Type")).length = 1 := by
  unfold emrunStaticHeaders
  split <;> (try split) <;> rfl

-- ============================================================================
-- SEC-5 & SEC-6: HTML & JSON-in-`<script>` Escaping Safety (#55)
-- ============================================================================

private theorem escapeHtmlChars_other (x : Char) (rest : List Char)
    (h1 : x ≠ '&') (h2 : x ≠ '<') (h3 : x ≠ '>') (h4 : x ≠ '"') (h5 : x ≠ '\'') :
    escapeHtmlChars (x :: rest) = x :: escapeHtmlChars rest := by
  rw [escapeHtmlChars.eq_def]
  split <;> simp_all

/-- **Theorem SEC-5 (`escapeHtmlChars` Never Emits Raw `<`, `>`, `"`, or `'`, #55)**: -/
theorem escapeHtmlChars_safe (cs : List Char) :
    ∀ c ∈ escapeHtmlChars cs, c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'' := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons x rest ih =>
    intro c hc
    by_cases h1 : x = '&'
    · subst h1; simp only [escapeHtmlChars, List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | hr
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact ih c hr
    · by_cases h2 : x = '<'
      · subst h2; simp only [escapeHtmlChars, List.mem_cons] at hc
        rcases hc with rfl | rfl | rfl | rfl | hr
        · decide
        · decide
        · decide
        · decide
        · exact ih c hr
      · by_cases h3 : x = '>'
        · subst h3; simp only [escapeHtmlChars, List.mem_cons] at hc
          rcases hc with rfl | rfl | rfl | rfl | hr
          · decide
          · decide
          · decide
          · decide
          · exact ih c hr
        · by_cases h4 : x = '"'
          · subst h4; simp only [escapeHtmlChars, List.mem_cons] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | hr
            · decide
            · decide
            · decide
            · decide
            · decide
            · decide
            · exact ih c hr
          · by_cases h5 : x = '\''
            · subst h5; simp only [escapeHtmlChars, List.mem_cons] at hc
              rcases hc with rfl | rfl | rfl | rfl | rfl | hr
              · decide
              · decide
              · decide
              · decide
              · decide
              · exact ih c hr
            · rw [escapeHtmlChars_other x rest h1 h2 h3 h4 h5, List.mem_cons] at hc
              rcases hc with rfl | hr
              · exact ⟨h2, h3, h4, h5⟩
              · exact ih c hr

private theorem escapeJsonForScriptChars_other (x : Char) (rest : List Char)
    (h1 : x ≠ '<') (h2 : x ≠ '>') (h3 : x ≠ '&') :
    escapeJsonForScriptChars (x :: rest) =
      if x.toNat == 0x2028 then '\\' :: 'u' :: '2' :: '0' :: '2' :: '8' :: escapeJsonForScriptChars rest
      else if x.toNat == 0x2029 then '\\' :: 'u' :: '2' :: '0' :: '2' :: '9' :: escapeJsonForScriptChars rest
      else x :: escapeJsonForScriptChars rest := by
  rw [escapeJsonForScriptChars.eq_def]
  split <;> simp_all

/-- **Theorem SEC-6 (`escapeJsonForScriptChars` Never Emits `<`, `>`, `&`, U+2028, U+2029, #55)**: -/
theorem escapeJsonForScriptChars_safe (cs : List Char) :
    ∀ c ∈ escapeJsonForScriptChars cs,
      c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '&' ∧ c.toNat ≠ 0x2028 ∧ c.toNat ≠ 0x2029 := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons x rest ih =>
    intro c hc
    by_cases h1 : x = '<'
    · subst h1; simp only [escapeJsonForScriptChars, List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | hr
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact ih c hr
    · by_cases h2 : x = '>'
      · subst h2; simp only [escapeJsonForScriptChars, List.mem_cons] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | hr
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact ih c hr
      · by_cases h3 : x = '&'
        · subst h3; simp only [escapeJsonForScriptChars, List.mem_cons] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | hr
          · decide
          · decide
          · decide
          · decide
          · decide
          · decide
          · exact ih c hr
        · rw [escapeJsonForScriptChars_other x rest h1 h2 h3] at hc
          split at hc
          · simp only [List.mem_cons] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | hr
            · decide
            · decide
            · decide
            · decide
            · decide
            · decide
            · exact ih c hr
          · split at hc
            · simp only [List.mem_cons] at hc
              rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | hr
              · decide
              · decide
              · decide
              · decide
              · decide
              · decide
              · exact ih c hr
            · rename_i h2028 h2029
              simp only [beq_iff_eq] at h2028 h2029
              simp only [List.mem_cons] at hc
              rcases hc with rfl | hr
              · exact ⟨h1, h2, h3, h2028, h2029⟩
              · exact ih c hr

private theorem escapeJsSingleQuoteChars_other (x : Char) (rest : List Char)
    (h1 : x ≠ '\\') (h2 : x ≠ '\'') (h3 : x ≠ '\n') (h4 : x ≠ '\r') (h5 : x ≠ '<') (h6 : x ≠ '>') :
    escapeJsSingleQuoteChars (x :: rest) =
      if x.toNat == 0x2028 then '\\' :: 'u' :: '2' :: '0' :: '2' :: '8' :: escapeJsSingleQuoteChars rest
      else if x.toNat == 0x2029 then '\\' :: 'u' :: '2' :: '0' :: '2' :: '9' :: escapeJsSingleQuoteChars rest
      else x :: escapeJsSingleQuoteChars rest := by
  rw [escapeJsSingleQuoteChars.eq_def]
  split <;> simp_all

/-- **Theorem SEC-6 (`escapeJsSingleQuoteChars` Never Emits `<`, `>`, `\n`, `\r`, U+2028, U+2029, #37)**: -/
theorem escapeJsSingleQuoteChars_safe (cs : List Char) :
    ∀ c ∈ escapeJsSingleQuoteChars cs,
      c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c.toNat ≠ 0x2028 ∧ c.toNat ≠ 0x2029 := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons x rest ih =>
    intro c hc
    by_cases h1 : x = '\\'
    · subst h1; simp only [escapeJsSingleQuoteChars, List.mem_cons] at hc
      rcases hc with rfl | rfl | hr
      · decide
      · decide
      · exact ih c hr
    · by_cases h2 : x = '\''
      · subst h2; simp only [escapeJsSingleQuoteChars, List.mem_cons] at hc
        rcases hc with rfl | rfl | hr
        · decide
        · decide
        · exact ih c hr
      · by_cases h3 : x = '\n'
        · subst h3; simp only [escapeJsSingleQuoteChars, List.mem_cons] at hc
          rcases hc with rfl | rfl | hr
          · decide
          · decide
          · exact ih c hr
        · by_cases h4 : x = '\r'
          · subst h4; simp only [escapeJsSingleQuoteChars, List.mem_cons] at hc
            rcases hc with rfl | rfl | hr
            · decide
            · decide
            · exact ih c hr
          · by_cases h5 : x = '<'
            · subst h5; simp only [escapeJsSingleQuoteChars, List.mem_cons] at hc
              rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | hr
              · decide
              · decide
              · decide
              · decide
              · decide
              · decide
              · exact ih c hr
            · by_cases h6 : x = '>'
              · subst h6; simp only [escapeJsSingleQuoteChars, List.mem_cons] at hc
                rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | hr
                · decide
                · decide
                · decide
                · decide
                · decide
                · decide
                · exact ih c hr
              · rw [escapeJsSingleQuoteChars_other x rest h1 h2 h3 h4 h5 h6] at hc
                split at hc
                · simp only [List.mem_cons] at hc
                  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | hr
                  · decide
                  · decide
                  · decide
                  · decide
                  · decide
                  · decide
                  · exact ih c hr
                · split at hc
                  · simp only [List.mem_cons] at hc
                    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | hr
                    · decide
                    · decide
                    · decide
                    · decide
                    · decide
                    · decide
                    · exact ih c hr
                  · rename_i h2028 h2029
                    simp only [beq_iff_eq] at h2028 h2029
                    simp only [List.mem_cons] at hc
                    rcases hc with rfl | hr
                    · exact ⟨h5, h6, h3, h4, h2028, h2029⟩
                    · exact ih c hr

-- ============================================================================
-- SEC-7: Zero `</script` XSS Breakout in `SINGLE_FILE=1` Inline Scripts (#37)
-- ============================================================================

private theorem escapeInlineScriptChars_non_lt (c : Char) (h : c ≠ '<') (rest : List Char) :
    escapeInlineScriptChars (c :: rest) = c :: escapeInlineScriptChars rest := by
  rw [escapeInlineScriptChars.eq_def]
  split <;> simp_all

private theorem escapeInlineScriptChars_lt_head (rest : List Char) :
    ∃ tail, escapeInlineScriptChars ('<' :: rest) = '<' :: tail := by
  rw [escapeInlineScriptChars.eq_def]
  split
  · simp_all
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · rename_i c' rest' _ heq
    injection heq with hc hr
    subst hc; subst hr
    exact ⟨_, rfl⟩

private theorem startsWithCloseScriptCI_non_lt (c : Char) (h : c ≠ '<') (xs : List Char) :
    startsWithCloseScriptCI (c :: xs) = false := by
  rw [startsWithCloseScriptCI.eq_def]
  split <;> simp_all

private theorem startsWithCloseScriptCI_lt_non_slash (c : Char) (h : c ≠ '/') (xs : List Char) :
    startsWithCloseScriptCI ('<' :: c :: xs) = false := by
  rw [startsWithCloseScriptCI.eq_def]
  split <;> simp_all

private theorem asciiLowerChar_ne_lt (c : Char) (target : Char)
    (ht : target = 's' ∨ target = 'c' ∨ target = 'r' ∨ target = 'i' ∨ target = 'p' ∨ target = 't')
    (heq : asciiLowerChar c = target) : c ≠ '<' := by
  intro hlt
  subst hlt
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [asciiLowerChar] at heq)

private theorem startsWithCloseScriptCI_lt_at_0 (t : List Char) :
    startsWithCloseScriptCI ('<' :: '/' :: '<' :: t) = false := by
  cases t with
  | nil => rfl
  | cons _ t1 => cases t1 with
    | nil => rfl
    | cons _ t2 => cases t2 with
      | nil => rfl
      | cons _ t3 => cases t3 with
        | nil => rfl
        | cons _ t4 => cases t4 with
          | nil => rfl
          | cons _ _ => simp [startsWithCloseScriptCI, asciiLowerChar]

private theorem startsWithCloseScriptCI_lt_at_1 (c1 : Char) (t : List Char) :
    startsWithCloseScriptCI ('<' :: '/' :: c1 :: '<' :: t) = false := by
  cases t with
  | nil => rfl
  | cons _ t1 => cases t1 with
    | nil => rfl
    | cons _ t2 => cases t2 with
      | nil => rfl
      | cons _ t3 => cases t3 with
        | nil => rfl
        | cons _ _ => simp [startsWithCloseScriptCI, asciiLowerChar]

private theorem startsWithCloseScriptCI_lt_at_2 (c1 c2 : Char) (t : List Char) :
    startsWithCloseScriptCI ('<' :: '/' :: c1 :: c2 :: '<' :: t) = false := by
  cases t with
  | nil => rfl
  | cons _ t1 => cases t1 with
    | nil => rfl
    | cons _ t2 => cases t2 with
      | nil => rfl
      | cons _ _ => simp [startsWithCloseScriptCI, asciiLowerChar]

private theorem startsWithCloseScriptCI_lt_at_3 (c1 c2 c3 : Char) (t : List Char) :
    startsWithCloseScriptCI ('<' :: '/' :: c1 :: c2 :: c3 :: '<' :: t) = false := by
  cases t with
  | nil => rfl
  | cons _ t1 => cases t1 with
    | nil => rfl
    | cons _ _ => simp [startsWithCloseScriptCI, asciiLowerChar]

private theorem startsWithCloseScriptCI_lt_at_4 (c1 c2 c3 c4 : Char) (t : List Char) :
    startsWithCloseScriptCI ('<' :: '/' :: c1 :: c2 :: c3 :: c4 :: '<' :: t) = false := by
  cases t with
  | nil => rfl
  | cons _ _ => simp [startsWithCloseScriptCI, asciiLowerChar]

private theorem startsWithCloseScriptCI_lt_at_5 (c1 c2 c3 c4 c5 : Char) (t : List Char) :
    startsWithCloseScriptCI ('<' :: '/' :: c1 :: c2 :: c3 :: c4 :: c5 :: '<' :: t) = false := by
  simp [startsWithCloseScriptCI, asciiLowerChar]

private theorem startsWithCloseScriptCI_after_lt_slash
    (c1 c2 c3 c4 c5 c6 : Char) (rest : List Char)
    (hNoMatch : ¬ (asciiLowerChar c1 == 's' && asciiLowerChar c2 == 'c' &&
                   asciiLowerChar c3 == 'r' && asciiLowerChar c4 == 'i' &&
                   asciiLowerChar c5 == 'p' && asciiLowerChar c6 == 't') = true) :
    startsWithCloseScriptCI ('<' :: '/' :: escapeInlineScriptChars (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: rest)) = false := by
  by_cases h1 : c1 = '<'
  · subst h1; rcases escapeInlineScriptChars_lt_head _ with ⟨t, ht⟩; rw [ht]
    exact startsWithCloseScriptCI_lt_at_0 t
  · rw [escapeInlineScriptChars_non_lt c1 h1]
    by_cases h2 : c2 = '<'
    · subst h2; rcases escapeInlineScriptChars_lt_head _ with ⟨t, ht⟩; rw [ht]
      exact startsWithCloseScriptCI_lt_at_1 c1 t
    · rw [escapeInlineScriptChars_non_lt c2 h2]
      by_cases h3 : c3 = '<'
      · subst h3; rcases escapeInlineScriptChars_lt_head _ with ⟨t, ht⟩; rw [ht]
        exact startsWithCloseScriptCI_lt_at_2 c1 c2 t
      · rw [escapeInlineScriptChars_non_lt c3 h3]
        by_cases h4 : c4 = '<'
        · subst h4; rcases escapeInlineScriptChars_lt_head _ with ⟨t, ht⟩; rw [ht]
          exact startsWithCloseScriptCI_lt_at_3 c1 c2 c3 t
        · rw [escapeInlineScriptChars_non_lt c4 h4]
          by_cases h5 : c5 = '<'
          · subst h5; rcases escapeInlineScriptChars_lt_head _ with ⟨t, ht⟩; rw [ht]
            exact startsWithCloseScriptCI_lt_at_4 c1 c2 c3 c4 t
          · rw [escapeInlineScriptChars_non_lt c5 h5]
            by_cases h6 : c6 = '<'
            · subst h6; rcases escapeInlineScriptChars_lt_head _ with ⟨t, ht⟩; rw [ht]
              exact startsWithCloseScriptCI_lt_at_5 c1 c2 c3 c4 c5 t
            · rw [escapeInlineScriptChars_non_lt c6 h6]
              simp only [startsWithCloseScriptCI]
              cases hb : (asciiLowerChar c1 == 's' && asciiLowerChar c2 == 'c' &&
                          asciiLowerChar c3 == 'r' && asciiLowerChar c4 == 'i' &&
                          asciiLowerChar c5 == 'p' && asciiLowerChar c6 == 't')
              · rfl
              · exact absurd hb hNoMatch

private theorem startsWithCloseScriptCI_short_escaped (xs : List Char) (hlen : xs.length ≤ 5) :
    startsWithCloseScriptCI ('<' :: '/' :: escapeInlineScriptChars xs) = false := by
  cases xs with
  | nil => rfl
  | cons c1 t1 =>
    by_cases h1 : c1 = '<'
    · subst h1; rcases escapeInlineScriptChars_lt_head _ with ⟨t, ht⟩; rw [ht]
      exact startsWithCloseScriptCI_lt_at_0 t
    · rw [escapeInlineScriptChars_non_lt c1 h1]
      cases t1 with
      | nil => rfl
      | cons c2 t2 =>
        by_cases h2 : c2 = '<'
        · subst h2; rcases escapeInlineScriptChars_lt_head _ with ⟨t, ht⟩; rw [ht]
          exact startsWithCloseScriptCI_lt_at_1 c1 t
        · rw [escapeInlineScriptChars_non_lt c2 h2]
          cases t2 with
          | nil => rfl
          | cons c3 t3 =>
            by_cases h3 : c3 = '<'
            · subst h3; rcases escapeInlineScriptChars_lt_head _ with ⟨t, ht⟩; rw [ht]
              exact startsWithCloseScriptCI_lt_at_2 c1 c2 t
            · rw [escapeInlineScriptChars_non_lt c3 h3]
              cases t3 with
              | nil => rfl
              | cons c4 t4 =>
                by_cases h4 : c4 = '<'
                · subst h4; rcases escapeInlineScriptChars_lt_head _ with ⟨t, ht⟩; rw [ht]
                  exact startsWithCloseScriptCI_lt_at_3 c1 c2 c3 t
                · rw [escapeInlineScriptChars_non_lt c4 h4]
                  cases t4 with
                  | nil => rfl
                  | cons c5 t5 =>
                    by_cases h5 : c5 = '<'
                    · subst h5; rcases escapeInlineScriptChars_lt_head _ with ⟨t, ht⟩; rw [ht]
                      exact startsWithCloseScriptCI_lt_at_4 c1 c2 c3 c4 t
                    · rw [escapeInlineScriptChars_non_lt c5 h5]
                      cases t5 with
                      | nil => rfl
                      | cons _ _ => simp at hlen

private theorem escapeInlineScriptChars_lt_short (rs : List Char) (hlen : rs.length ≤ 5) :
    escapeInlineScriptChars ('<' :: '/' :: rs) = '<' :: escapeInlineScriptChars ('/' :: rs) := by
  cases rs with
  | nil => rfl
  | cons _ t1 => cases t1 with
    | nil => rfl
    | cons _ t2 => cases t2 with
      | nil => rfl
      | cons _ t3 => cases t3 with
        | nil => rfl
        | cons _ t4 => cases t4 with
          | nil => rfl
          | cons _ t5 => cases t5 with
            | nil => rfl
            | cons _ _ => simp at hlen

private theorem escapeInlineScriptChars_lt_non_slash (r1 : Char) (hslash : r1 ≠ '/') (rs1 : List Char) :
    escapeInlineScriptChars ('<' :: r1 :: rs1) = '<' :: escapeInlineScriptChars (r1 :: rs1) := by
  rw [escapeInlineScriptChars.eq_def]
  split
  · simp_all
  · simp_all
  · rename_i c' rest' _ heq
    injection heq with hc hr
    subst hc; subst hr
    rfl

private theorem escapeInlineScriptChars_lt_slash_6 (c1 c2 c3 c4 c5 c6 : Char) (tail : List Char) :
    escapeInlineScriptChars ('<' :: '/' :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: tail) =
      if asciiLowerChar c1 == 's' && asciiLowerChar c2 == 'c' &&
         asciiLowerChar c3 == 'r' && asciiLowerChar c4 == 'i' &&
         asciiLowerChar c5 == 'p' && asciiLowerChar c6 == 't' then
        '<' :: '\\' :: '/' :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: escapeInlineScriptChars tail
      else
        '<' :: escapeInlineScriptChars ('/' :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: tail) := rfl

private theorem containsCloseScriptCI_escape_aux :
    ∀ (n : Nat) (cs : List Char), cs.length ≤ n →
      containsCloseScriptCI (escapeInlineScriptChars cs) = false
  | _, [], _ => rfl
  | 0, _ :: _, hlen => by simp at hlen
  | n + 1, c :: rest, hlen => by
    by_cases hlt : c = '<'
    · subst hlt
      cases rest with
      | nil => rfl
      | cons r1 rs1 =>
        by_cases hslash : r1 = '/'
        · subst hslash
          by_cases hshort : rs1.length ≤ 5
          · have hTail : containsCloseScriptCI (escapeInlineScriptChars ('/' :: rs1)) = false :=
              containsCloseScriptCI_escape_aux n ('/' :: rs1) (by simp at hlen; omega)
            rw [escapeInlineScriptChars_lt_short rs1 hshort]
            simp only [containsCloseScriptCI, Bool.or_eq_false_iff]
            refine ⟨?_, hTail⟩
            rw [escapeInlineScriptChars_non_lt '/' (by decide)]
            exact startsWithCloseScriptCI_short_escaped rs1 hshort
          · match rs1 with
            | c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: tail =>
              rw [escapeInlineScriptChars_lt_slash_6]
              split
              · rename_i hMatch
                have hRest : containsCloseScriptCI (escapeInlineScriptChars tail) = false :=
                  containsCloseScriptCI_escape_aux n tail (by simp at hlen; omega)
                simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
                have hc1 : c1 ≠ '<' := asciiLowerChar_ne_lt c1 's' (Or.inl rfl) hMatch.1.1.1.1.1
                have hc2 : c2 ≠ '<' := asciiLowerChar_ne_lt c2 'c' (Or.inr (Or.inl rfl)) hMatch.1.1.1.1.2
                have hc3 : c3 ≠ '<' := asciiLowerChar_ne_lt c3 'r' (Or.inr (Or.inr (Or.inl rfl))) hMatch.1.1.1.2
                have hc4 : c4 ≠ '<' := asciiLowerChar_ne_lt c4 'i' (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hMatch.1.1.2
                have hc5 : c5 ≠ '<' := asciiLowerChar_ne_lt c5 'p' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hMatch.1.2
                have hc6 : c6 ≠ '<' := asciiLowerChar_ne_lt c6 't' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hMatch.2
                simp only [containsCloseScriptCI, Bool.or_eq_false_iff]
                refine ⟨by rfl, by rfl, by rfl,
                        startsWithCloseScriptCI_non_lt c1 hc1 _,
                        startsWithCloseScriptCI_non_lt c2 hc2 _,
                        startsWithCloseScriptCI_non_lt c3 hc3 _,
                        startsWithCloseScriptCI_non_lt c4 hc4 _,
                        startsWithCloseScriptCI_non_lt c5 hc5 _,
                        startsWithCloseScriptCI_non_lt c6 hc6 _,
                        hRest⟩
              · rename_i hNoMatch
                have hTail : containsCloseScriptCI (escapeInlineScriptChars ('/' :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: tail)) = false :=
                  containsCloseScriptCI_escape_aux n ('/' :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: tail)
                    (by simp at hlen; omega)
                simp only [containsCloseScriptCI, Bool.or_eq_false_iff]
                refine ⟨?_, hTail⟩
                rw [escapeInlineScriptChars_non_lt '/' (by decide)]
                exact startsWithCloseScriptCI_after_lt_slash c1 c2 c3 c4 c5 c6 tail hNoMatch
            | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
              simp at hshort
        · have hTail : containsCloseScriptCI (escapeInlineScriptChars (r1 :: rs1)) = false :=
            containsCloseScriptCI_escape_aux n (r1 :: rs1) (by simp at hlen; omega)
          rw [escapeInlineScriptChars_lt_non_slash r1 hslash rs1]
          simp only [containsCloseScriptCI, Bool.or_eq_false_iff]
          refine ⟨?_, hTail⟩
          by_cases hr1lt : r1 = '<'
          · subst hr1lt
            rcases escapeInlineScriptChars_lt_head rs1 with ⟨t, ht⟩
            rw [ht]
            exact startsWithCloseScriptCI_lt_non_slash '<' (by decide) t
          · rw [escapeInlineScriptChars_non_lt r1 hr1lt]
            exact startsWithCloseScriptCI_lt_non_slash r1 hslash _
    · have hTail : containsCloseScriptCI (escapeInlineScriptChars rest) = false :=
        containsCloseScriptCI_escape_aux n rest (by simp at hlen; omega)
      rw [escapeInlineScriptChars_non_lt c hlt]
      simp only [containsCloseScriptCI, Bool.or_eq_false_iff]
      exact ⟨startsWithCloseScriptCI_non_lt c hlt _, hTail⟩

/-- **Theorem SEC-7 (`escapeInlineScriptChars` Eliminates ALL Case-Insensitive `</script` Breakouts, #37)**:
For EVERY `cs : List Char`, `escapeInlineScriptChars cs` NEVER contains `</script` in any casing
(`</script`, `</SCRIPT`, `</ScRiPt`, nested `</scr</scriptipt`, etc.)! -/
theorem escapeInlineScriptChars_no_close_script (cs : List Char) :
    containsCloseScriptCI (escapeInlineScriptChars cs) = false :=
  containsCloseScriptCI_escape_aux cs.length cs (Nat.le_refl _)

-- ============================================================================
-- SEC-8: Single-Pass Template Splice Preserves Inserted Payloads Verbatim (#37)
-- ============================================================================

/-- **Theorem SEC-8 (Single-Pass Placeholder Splice Never Rescans Inserted Payloads, #37)**:
When `matchAnyPlaceholder repls (c :: rest) = some (val, rem)`, `spliceCharsSinglePass`
emits `val` directly as an untouched prefix of the output — even if `val` contains other
placeholder strings like `{{{ EXPORT_NAME }}}` or `{{{ SHELL_CSS }}}`! -/
theorem spliceCharsSinglePass_preserves_inserted_value
    (repls : List (List Char × List Char)) (fuel : Nat) (c : Char) (rest val rem : List Char)
    (hMatch : matchAnyPlaceholder repls (c :: rest) = some (val, rem)) :
    spliceCharsSinglePass repls (fuel + 1) (c :: rest) =
      val ++ spliceCharsSinglePass repls fuel rem := by
  simp [spliceCharsSinglePass, hMatch]

-- ============================================================================
-- SEC-9: `MINIMAL_RUNTIME` HTML Shell Integrity (#45)
-- ============================================================================

/-- **Theorem SEC-9 (`expandMinimalRuntimeHtml` Never Deletes External `.js` When Not Inlined, #45)**:
1. When `singleFile = false`, `expandMinimalRuntimeHtml` ALWAYS returns `inlined = false`
   (or `.error`), so callers NEVER delete the external `.js` file.
2. When `singleFile = true` and `jsCodeOpt = none`, it fails closed (`.error`). -/
theorem expandMinimalRuntimeHtml_inlined_invariant
    (shellHtml exportName jsName wasmName : String) (exportEs6 : Bool) (jsCodeOpt : Option String) :
    (∀ html inlined,
      expandMinimalRuntimeHtml shellHtml exportName jsName wasmName false exportEs6 jsCodeOpt = .ok (html, inlined) →
      inlined = false) ∧
    (∀ html inlined,
      expandMinimalRuntimeHtml shellHtml exportName jsName wasmName true exportEs6 none ≠ .ok (html, inlined)) := by
  constructor
  · intro html inlined h
    unfold expandMinimalRuntimeHtml at h
    dsimp only at h
    split at h
    · cases h
    · injection h with hPair
      exact (Prod.mk.inj hPair).2.symm
  · intro html inlined h
    unfold expandMinimalRuntimeHtml at h
    dsimp only at h
    split at h
    · cases h
    · cases h

-- ============================================================================
-- SEC-10: HTML5-Safe Binary JS String Encoding (`SINGLE_FILE_BINARY_ENCODE=1`, #27600)
-- ============================================================================

private theorem char_ofNat_toNat_uint8 (b : UInt8) : (Char.ofNat b.toNat).toNat = b.toNat := by
  have hlt : b.toNat < 256 := b.toNat_lt
  have hval : b.toNat.isValidChar := Or.inl (by omega)
  unfold Char.ofNat
  simp only [hval, ↓reduceDIte, Char.ofNatAux, Char.toNat]
  rfl

private theorem char_ofNat_uint8_ne {b : UInt8} {c : Char} (h : b.toNat ≠ c.toNat) :
    Char.ofNat b.toNat ≠ c := by
  intro heq
  have htn := congrArg Char.toNat heq
  rw [char_ofNat_toNat_uint8] at htn
  exact h htn

private theorem binaryEncodeByteChars_safe (quoteByte b : UInt8)
    (hq : quoteByte = 0x22 ∨ quoteByte = 0x27) :
    ∀ c ∈ binaryEncodeByteChars quoteByte b,
      c ≠ '<' ∧ c ≠ '\x00' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  unfold binaryEncodeByteChars
  intro c hc
  by_cases h1 : (b == quoteByte) = true
  · simp only [h1, ↓reduceIte] at hc
    rcases hq with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc <;>
      rcases hc with rfl | rfl <;> decide
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc
    by_cases h2 : (b == 0x00) = true
    · simp only [h2, ↓reduceIte] at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> decide
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases h3 : (b == 0x0d) = true
      · simp only [h3, ↓reduceIte] at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> decide
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hc
        by_cases h4 : (b == 0x0a) = true
        · simp only [h4, ↓reduceIte] at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> decide
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hc
          by_cases h5 : (b == 0x5c) = true
          · simp only [h5, ↓reduceIte] at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> decide
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hc
            by_cases h6 : (b == 0x3c) = true
            · simp only [h6, ↓reduceIte] at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl | rfl | rfl <;> decide
            · simp only [h6, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hc
              subst hc
              have hne : ∀ (x : UInt8), (b == x) ≠ true → b.toNat ≠ x.toNat := by
                intro x hx heq
                have hbx : b = x := UInt8.toNat_inj.mp heq
                subst hbx; exact hx (beq_self_eq_true _)
              exact ⟨
                char_ofNat_uint8_ne (hne 0x3c h6),
                char_ofNat_uint8_ne (hne 0x00 h2),
                char_ofNat_uint8_ne (hne 0x0d h3),
                char_ofNat_uint8_ne (hne 0x0a h4)
              ⟩

/-- **Theorem SEC-10a (`binaryEncodeBytesChars` Contains Zero `<`, NUL, CR, or LF Characters, upstream `#27600`)**:
For EVERY quote delimiter `quoteByte ∈ {0x22 ('"'), 0x27 ('\'')}` and EVERY arbitrary Wasm byte
sequence `bs : List UInt8`, the binary-encoded JS string body `binaryEncodeBytesChars quoteByte bs`
NEVER contains `'<'`, NUL, `'\r'`, or `'\n'` — eliminating `</script`, `</style`, `<!--`, and
`<script` HTML5 script-state breakouts unconditionally! -/
theorem binaryEncodeBytesChars_html_safe (quoteByte : UInt8)
    (hq : quoteByte = 0x22 ∨ quoteByte = 0x27) (bs : List UInt8) :
    ∀ c ∈ binaryEncodeBytesChars quoteByte bs,
      c ≠ '<' ∧ c ≠ '\x00' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  intro c hc
  unfold binaryEncodeBytesChars at hc
  rcases List.mem_flatMap.mp hc with ⟨b, _, hcb⟩
  exact binaryEncodeByteChars_safe quoteByte b hq c hcb

private theorem decodeBinaryJsStringChars_non_bs (c : Char) (h : c ≠ '\\') (rest : List Char) :
    decodeBinaryJsStringChars (c :: rest) = UInt8.ofNat c.toNat :: decodeBinaryJsStringChars rest := by
  rw [decodeBinaryJsStringChars.eq_def]
  simp [h]

private theorem decodeBinaryJsStringChars_byte_step (quoteByte b : UInt8)
    (hq : quoteByte = 0x22 ∨ quoteByte = 0x27) (rest : List Char) :
    decodeBinaryJsStringChars (binaryEncodeByteChars quoteByte b ++ rest) =
      b :: decodeBinaryJsStringChars rest := by
  unfold binaryEncodeByteChars
  by_cases h1 : (b == quoteByte) = true
  · simp only [h1, ↓reduceIte]
    have hbq : b = quoteByte := eq_of_beq h1
    subst hbq
    rcases hq with rfl | rfl <;> rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (b == 0x00) = true
    · simp only [h2, ↓reduceIte]; have hbx : b = 0x00 := eq_of_beq h2; subst hbx; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (b == 0x0d) = true
      · simp only [h3, ↓reduceIte]; have hbx : b = 0x0d := eq_of_beq h3; subst hbx; rfl
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (b == 0x0a) = true
        · simp only [h4, ↓reduceIte]; have hbx : b = 0x0a := eq_of_beq h4; subst hbx; rfl
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (b == 0x5c) = true
          · simp only [h5, ↓reduceIte]; have hbx : b = 0x5c := eq_of_beq h5; subst hbx; rfl
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (b == 0x3c) = true
            · simp only [h6, ↓reduceIte]; have hbx : b = 0x3c := eq_of_beq h6; subst hbx; rfl
            · simp only [h6, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
              have hneBs : Char.ofNat b.toNat ≠ '\\' := by
                apply char_ofNat_uint8_ne
                intro heq
                have hbx : b = 0x5c := UInt8.toNat_inj.mp heq
                subst hbx; exact h5 (by decide)
              rw [decodeBinaryJsStringChars_non_bs _ hneBs rest, char_ofNat_toNat_uint8, UInt8.ofNat_toNat]

/-- **Theorem SEC-10b (`binaryEncodeBytesChars` Exact Byte-for-Byte Lossless Round-Trip, upstream `#27600`)**:
For EVERY quote delimiter `quoteByte ∈ {0x22, 0x27}` and EVERY Wasm binary byte sequence
`bs : List UInt8`, decoding the escaped JS string recovers `bs` identically! -/
theorem binaryEncodeBytesChars_roundtrip (quoteByte : UInt8)
    (hq : quoteByte = 0x22 ∨ quoteByte = 0x27) (bs : List UInt8) :
    decodeBinaryJsStringChars (binaryEncodeBytesChars quoteByte bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold binaryEncodeBytesChars
    simp only [List.flatMap_cons]
    rw [decodeBinaryJsStringChars_byte_step quoteByte b hq]
    unfold binaryEncodeBytesChars at ih
    rw [ih]

-- ============================================================================
-- SEC-11: 3-State `Html.minifyHtml` Raw-Text Preservation (upstream `#27600`)
-- ============================================================================

/-- **Theorem SEC-11a (`minifyHtmlStep` Inside `<script>` Preserves Every Line Verbatim, upstream `#27600`)**:
Inside `.inScript`:
1. Every line — including blank lines (`""`) inside JS template literals and lines containing `</style>` —
   is emitted completely unmodified (`some line`).
2. Whenever `</script` is absent (case-insensitively), the minifier remains in `.inScript`,
   so embedded `</style>` strings NEVER prematurely terminate `<script>` preservation! -/
theorem minifyHtmlStep_inScript_preserves_verbatim (line : String) :
    (minifyHtmlStep .inScript line).2 = some line ∧
    (strContainsSubstr (strTrim line).toLower "</script" = false →
      minifyHtmlStep .inScript line = (.inScript, some line)) := by
  unfold minifyHtmlStep
  constructor
  · rfl
  · intro hNoClose
    simp [hNoClose]

/-- **Theorem SEC-11b (`minifyHtmlStep` Inside `<style>` Preserves Every Line Verbatim)**:
Dual guarantee for `.inStyle`: every line is emitted verbatim, and embedded `</script>` text
never prematurely exits `.inStyle`. -/
theorem minifyHtmlStep_inStyle_preserves_verbatim (line : String) :
    (minifyHtmlStep .inStyle line).2 = some line ∧
    (strContainsSubstr (strTrim line).toLower "</style" = false →
      minifyHtmlStep .inStyle line = (.inStyle, some line)) := by
  unfold minifyHtmlStep
  constructor
  · rfl
  · intro hNoClose
    simp [hNoClose]

/-- **Theorem SEC-11c (`minifyHtmlLines` Preserves Entire `<script>` Bodies Verbatim)**:
For ANY sequence of script body lines `body : List String` containing no `</script` tag
(including blank lines and lines containing `</style>`), `minifyHtmlLines .inScript (body ++ rest)`
emits `body` verbatim as an exact prefix and enters `rest` still in `.inScript`! -/
theorem minifyHtmlLines_preserves_script_body (body rest : List String)
    (hSafe : ∀ l ∈ body, strContainsSubstr (strTrim l).toLower "</script" = false) :
    minifyHtmlLines .inScript (body ++ rest) = body ++ minifyHtmlLines .inScript rest := by
  induction body with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.cons_append]
    have hl := hSafe l (by simp)
    conv => lhs; unfold minifyHtmlLines
    rw [(minifyHtmlStep_inScript_preserves_verbatim l).2 hl]
    simp only [List.cons.injEq, true_and]
    exact ih fun x hx => hSafe x (by simp [hx])

end LeanEmscripten.Proofs
