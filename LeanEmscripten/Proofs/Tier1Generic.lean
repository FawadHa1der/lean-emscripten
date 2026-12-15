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

/-- **Theorem T1-11 (3-Way `wasm-ld` Flag Partition Soundness)**:
GNU archive-grouping flags (`--start-group`, `--end-group`, `-(`, `-)`), positional scoping flags
(`--whole-archive`, `--no-whole-archive`, `--start-lib`, `--end-lib`, ...), and 2-argument value
flags (`-u`, `--undefined`, `--export`, `-z`, `-mllvm`, ...) are pairwise strictly disjoint for
EVERY string `flag`. -/
theorem wasmLdFlagClassifiers_sound (flag : String) :
    Driver.isIgnoredWasmLdFlag "--start-group" = true ∧
    Driver.isIgnoredWasmLdFlag "--end-group" = true ∧
    Driver.isPositionalWasmLdFlag "--whole-archive" = true ∧
    Driver.isPositionalWasmLdFlag "--no-whole-archive" = true ∧
    Driver.isPositionalWasmLdFlag "--start-lib" = true ∧
    Driver.isPositionalWasmLdFlag "--end-lib" = true ∧
    Driver.isWasmLdValueFlag "-u" = true ∧
    Driver.isWasmLdValueFlag "--export" = true ∧
    !(Driver.isIgnoredWasmLdFlag flag && Driver.isPositionalWasmLdFlag flag) = true ∧
    !(Driver.isIgnoredWasmLdFlag flag && Driver.isWasmLdValueFlag flag) = true ∧
    !(Driver.isPositionalWasmLdFlag flag && Driver.isWasmLdValueFlag flag) = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · unfold Driver.isIgnoredWasmLdFlag Driver.isPositionalWasmLdFlag
    by_cases h1 : flag = "--start-group"
    · subst h1; rfl
    · by_cases h2 : flag = "--end-group"
      · subst h2; rfl
      · by_cases h3 : flag = "-("
        · subst h3; rfl
        · by_cases h4 : flag = "-)"
          · subst h4; rfl
          · simp [h1, h2, h3, h4]
  · unfold Driver.isIgnoredWasmLdFlag Driver.isWasmLdValueFlag
    by_cases h1 : flag = "--start-group"
    · subst h1; rfl
    · by_cases h2 : flag = "--end-group"
      · subst h2; rfl
      · by_cases h3 : flag = "-("
        · subst h3; rfl
        · by_cases h4 : flag = "-)"
          · subst h4; rfl
          · simp [h1, h2, h3, h4]
  · unfold Driver.isPositionalWasmLdFlag Driver.isWasmLdValueFlag
    by_cases h1 : flag = "--whole-archive"; · subst h1; rfl
    by_cases h2 : flag = "--no-whole-archive"; · subst h2; rfl
    by_cases h3 : flag = "--start-lib"; · subst h3; rfl
    by_cases h4 : flag = "--end-lib"; · subst h4; rfl
    by_cases h5 : flag = "-Bstatic"; · subst h5; rfl
    by_cases h6 : flag = "--Bstatic"; · subst h6; rfl
    by_cases h7 : flag = "-Bdynamic"; · subst h7; rfl
    by_cases h8 : flag = "--Bdynamic"; · subst h8; rfl
    by_cases h9 : flag = "-dn"; · subst h9; rfl
    by_cases h10 : flag = "--dn"; · subst h10; rfl
    by_cases h11 : flag = "-dy"; · subst h11; rfl
    by_cases h12 : flag = "--dy"; · subst h12; rfl
    by_cases h13 : flag = "-call_shared"; · subst h13; rfl
    by_cases h14 : flag = "--call_shared"; · subst h14; rfl
    by_cases h15 : flag = "-non_shared"; · subst h15; rfl
    by_cases h16 : flag = "--non_shared"; · subst h16; rfl
    by_cases h17 : flag = "-static"; · subst h17; rfl
    by_cases h18 : flag = "--static"; · subst h18; rfl
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

/-- **Theorem T1-12 (Direct Production `routeWasmLdTokens` Universal Whole-Archive Scoping & 2-Arg Pairing)**:
Proves directly over `Driver.routeWasmLdTokens` for **arbitrary** search directory `dir`, archive
path `arch` (non-empty, not starting with `"-"`), non-ignored user library `lib`, and symbol `sym`
that:
1. Comma-separated / `-Xlinker` `--whole-archive, arch, --no-whole-archive` preserves exact
   positional scoping in `linkerInputs` with `hasRealInput = true`;
2. `-L, dir, --whole-archive, -l, lib, --no-whole-archive` preserves exact positional scoping in
   `linkerInputs` with `hasRealInput = true`;
3. Interleaved 2-argument value flags (`-u, sym`, `-mllvm, -wasm-enable-sjlj`, `--export, sym`)
   stay paired in `extraLinkerFlags` without leaking into `linkerInputs` or setting `hasRealInput`;
4. Flag-only invocations (`--whole-archive`, `--start-group, -L, dir, --end-group`) leave
   `hasRealInput = false`. -/
theorem routeWasmLdTokens_wholeArchive_and_valueFlag_sound
    (dir arch lib sym : String)
    (hDir : dir.isEmpty = false)
    (hArchNe : arch.isEmpty = false)
    (hArchNotFlag : arch.startsWith "-" = false)
    (hLibNe : lib.isEmpty = false)
    (hLibNotEmbind : lib ≠ "embind")
    (hLibNotJs : lib.endsWith ".js" = false)
    (hLibNotSys : Driver.ignoredSysLibs.contains lib = false)
    (hSymNe : sym.isEmpty = false) :
    (let r := Driver.routeWasmLdTokens {} #["--whole-archive", arch, "--no-whole-archive"]
     r.linkerInputs = #["--whole-archive", arch, "--no-whole-archive"] ∧
     r.extraLinkerFlags = #[] ∧ r.hasRealInput = true) ∧
    (let r := Driver.routeWasmLdTokens {} #["-L", dir, "--whole-archive", "-l", lib, "--no-whole-archive"]
     r.linkerInputs = #["-L" ++ dir, "--whole-archive", "-l" ++ lib, "--no-whole-archive"] ∧
     r.extraLinkerFlags = #[] ∧ r.hasRealInput = true) ∧
    (let r := Driver.routeWasmLdTokens {} #["--whole-archive", "-u", sym, arch, "--no-whole-archive"]
     r.linkerInputs = #["--whole-archive", arch, "--no-whole-archive"] ∧
     r.extraLinkerFlags = #["-u", sym] ∧ r.hasRealInput = true) ∧
    (let r := Driver.routeWasmLdTokens {} #["-u", sym, "-mllvm", "-wasm-enable-sjlj", "--export", sym]
     r.linkerInputs = #[] ∧
     r.extraLinkerFlags = #["-u", sym, "-mllvm", "-wasm-enable-sjlj", "--export", sym] ∧
     r.hasRealInput = false) ∧
    (Driver.routeWasmLdTokens {} #["--whole-archive"]).hasRealInput = false ∧
    (Driver.routeWasmLdTokens {} #["--start-group", "-L", dir, "--end-group"]).hasRealInput = false := by
  have hArchNoDash : ∀ p : String, p.startsWith "-" = true → arch ≠ p := by
    intro p hp heq; subst heq; simp [hp] at hArchNotFlag
  have hArchNoPrefix : ∀ p : String, p.startsWith "-" = true → arch.startsWith p = false := by
    intro p hp
    rw [String.startsWith_string_eq_false_iff]
    intro hpa
    have hpp := String.startsWith_string_iff.mp hp
    have hda := List.IsPrefix.trans hpp hpa
    have := String.startsWith_string_iff.mpr hda
    simp [this] at hArchNotFlag
  have hArchNotIgn : Driver.isIgnoredWasmLdFlag arch = false := by
    unfold Driver.isIgnoredWasmLdFlag
    simp [hArchNoDash "--start-group" (by simp), hArchNoDash "--end-group" (by simp),
          hArchNoDash "-(" (by simp), hArchNoDash "-)" (by simp)]
  have hArchNotPos : Driver.isPositionalWasmLdFlag arch = false := by
    unfold Driver.isPositionalWasmLdFlag
    simp [hArchNoDash "--whole-archive" (by simp), hArchNoDash "--no-whole-archive" (by simp),
          hArchNoDash "--start-lib" (by simp), hArchNoDash "--end-lib" (by simp),
          hArchNoDash "-Bstatic" (by simp), hArchNoDash "--Bstatic" (by simp),
          hArchNoDash "-Bdynamic" (by simp), hArchNoDash "--Bdynamic" (by simp),
          hArchNoDash "-dn" (by simp), hArchNoDash "--dn" (by simp),
          hArchNoDash "-dy" (by simp), hArchNoDash "--dy" (by simp),
          hArchNoDash "-call_shared" (by simp), hArchNoDash "--call_shared" (by simp),
          hArchNoDash "-non_shared" (by simp), hArchNoDash "--non_shared" (by simp),
          hArchNoDash "-static" (by simp), hArchNoDash "--static" (by simp)]
  have hArchNotVal : Driver.isWasmLdValueFlag arch = false := by
    unfold Driver.isWasmLdValueFlag
    simp [hArchNoDash "-u" (by simp), hArchNoDash "--undefined" (by simp),
          hArchNoDash "-e" (by simp), hArchNoDash "--entry" (by simp),
          hArchNoDash "-o" (by simp), hArchNoDash "--output" (by simp),
          hArchNoDash "-z" (by simp), hArchNoDash "-y" (by simp),
          hArchNoDash "--trace-symbol" (by simp), hArchNoDash "-m" (by simp),
          hArchNoDash "-mllvm" (by simp), hArchNoDash "--mllvm" (by simp),
          hArchNoDash "-Map" (by simp), hArchNoDash "--Map" (by simp),
          hArchNoDash "-h" (by simp), hArchNoDash "--soname" (by simp),
          hArchNoDash "-R" (by simp), hArchNoDash "-rpath" (by simp),
          hArchNoDash "--rpath" (by simp), hArchNoDash "-O" (by simp),
          hArchNoDash "--export" (by simp), hArchNoDash "--export-if-defined" (by simp),
          hArchNoDash "--allow-undefined-file" (by simp), hArchNoDash "--keep-section" (by simp),
          hArchNoDash "--wrap" (by simp), hArchNoDash "--why-extract" (by simp),
          hArchNoDash "--error-limit" (by simp), hArchNoDash "--initial-heap" (by simp),
          hArchNoDash "--initial-memory" (by simp), hArchNoDash "--max-memory" (by simp),
          hArchNoDash "--global-base" (by simp), hArchNoDash "--table-base" (by simp),
          hArchNoDash "--page-size" (by simp), hArchNoDash "--features" (by simp),
          hArchNoDash "--extra-features" (by simp), hArchNoDash "--lto-partitions" (by simp),
          hArchNoDash "--thinlto-cache-dir" (by simp), hArchNoDash "--thinlto-cache-policy" (by simp),
          hArchNoDash "--thinlto-jobs" (by simp), hArchNoDash "--threads" (by simp),
          hArchNoDash "--unresolved-symbols" (by simp), hArchNoDash "--reproduce" (by simp),
          hArchNoDash "--rsp-quoting" (by simp)]
  have hStepArch : ∀ st : Driver.WasmLdRouteState, st.pending = .none →
      Driver.routeWasmLdToken st arch =
      { st with linkerInputs := st.linkerInputs.push arch, hasRealInput := true } := by
    intro st hp
    unfold Driver.routeWasmLdToken
    simp only [hArchNe, Bool.false_eq_true, ↓reduceIte, hp,
               hArchNotIgn, hArchNotPos, hArchNotVal, hArchNotFlag,
               hArchNoDash "-L" (by simp), hArchNoDash "--library-path" (by simp),
               hArchNoPrefix "-L" (by simp), hArchNoPrefix "--library-path=" (by simp),
               hArchNoDash "-l" (by simp), hArchNoDash "--library" (by simp),
               hArchNoPrefix "-l" (by simp), hArchNoPrefix "--library=" (by simp),
               beq_iff_eq, Bool.or_eq_true, or_self]
  have hStepLib : ∀ st : Driver.WasmLdRouteState, st.pending = .libName →
      Driver.routeWasmLdToken st lib =
      { st with linkerInputs := st.linkerInputs.push ("-l" ++ lib), hasRealInput := true, pending := .none } := by
    intro st hp
    unfold Driver.routeWasmLdToken Driver.routeLibName
    simp only [hLibNe, Bool.false_eq_true, ↓reduceIte, hp,
               beq_iff_eq, hLibNotEmbind, hLibNotJs, hLibNotSys]
  have hStepDir : ∀ st : Driver.WasmLdRouteState, st.pending = .libDir →
      Driver.routeWasmLdToken st dir =
      { st with linkerInputs := st.linkerInputs.push ("-L" ++ dir), pending := .none } := by
    intro st hp
    unfold Driver.routeWasmLdToken
    simp only [hDir, Bool.false_eq_true, ↓reduceIte, hp]
  have hStepSym : ∀ st : Driver.WasmLdRouteState, st.pending = .extraVal →
      Driver.routeWasmLdToken st sym =
      { st with extraLinkerFlags := st.extraLinkerFlags.push sym, pending := .none } := by
    intro st hp
    unfold Driver.routeWasmLdToken
    simp only [hSymNe, Bool.false_eq_true, ↓reduceIte, hp]
  have hStepWA : ∀ st : Driver.WasmLdRouteState, st.pending = .none →
      Driver.routeWasmLdToken st "--whole-archive" =
      { st with linkerInputs := st.linkerInputs.push "--whole-archive" } := by
    intro st hp; unfold Driver.routeWasmLdToken
    simp [hp, Driver.isIgnoredWasmLdFlag, Driver.isPositionalWasmLdFlag]
  have hStepNoWA : ∀ st : Driver.WasmLdRouteState, st.pending = .none →
      Driver.routeWasmLdToken st "--no-whole-archive" =
      { st with linkerInputs := st.linkerInputs.push "--no-whole-archive" } := by
    intro st hp; unfold Driver.routeWasmLdToken
    simp [hp, Driver.isIgnoredWasmLdFlag, Driver.isPositionalWasmLdFlag]
  have hStepDashL : ∀ st : Driver.WasmLdRouteState, st.pending = .none →
      Driver.routeWasmLdToken st "-L" = { st with pending := .libDir } := by
    intro st hp; unfold Driver.routeWasmLdToken
    simp [hp, Driver.isIgnoredWasmLdFlag, Driver.isPositionalWasmLdFlag]
  have hStepDashl : ∀ st : Driver.WasmLdRouteState, st.pending = .none →
      Driver.routeWasmLdToken st "-l" = { st with pending := .libName } := by
    intro st hp; unfold Driver.routeWasmLdToken
    simp [hp, Driver.isIgnoredWasmLdFlag, Driver.isPositionalWasmLdFlag]
  have hStepU : ∀ st : Driver.WasmLdRouteState, st.pending = .none →
      Driver.routeWasmLdToken st "-u" =
      { st with extraLinkerFlags := st.extraLinkerFlags.push "-u", pending := .extraVal } := by
    intro st hp; unfold Driver.routeWasmLdToken
    simp [hp, Driver.isIgnoredWasmLdFlag, Driver.isPositionalWasmLdFlag, Driver.isWasmLdValueFlag]
  have hStepMllvm : ∀ st : Driver.WasmLdRouteState, st.pending = .none →
      Driver.routeWasmLdToken st "-mllvm" =
      { st with extraLinkerFlags := st.extraLinkerFlags.push "-mllvm", pending := .extraVal } := by
    intro st hp; unfold Driver.routeWasmLdToken
    simp [hp, Driver.isIgnoredWasmLdFlag, Driver.isPositionalWasmLdFlag, Driver.isWasmLdValueFlag]
  have hStepExport : ∀ st : Driver.WasmLdRouteState, st.pending = .none →
      Driver.routeWasmLdToken st "--export" =
      { st with extraLinkerFlags := st.extraLinkerFlags.push "--export", pending := .extraVal } := by
    intro st hp; unfold Driver.routeWasmLdToken
    simp [hp, Driver.isIgnoredWasmLdFlag, Driver.isPositionalWasmLdFlag, Driver.isWasmLdValueFlag]
  have hStepStartG : ∀ st : Driver.WasmLdRouteState, st.pending = .none →
      Driver.routeWasmLdToken st "--start-group" = st := by
    intro st hp; unfold Driver.routeWasmLdToken
    simp [hp, Driver.isIgnoredWasmLdFlag]
  have hStepEndG : ∀ st : Driver.WasmLdRouteState, st.pending = .none →
      Driver.routeWasmLdToken st "--end-group" = st := by
    intro st hp; unfold Driver.routeWasmLdToken
    simp [hp, Driver.isIgnoredWasmLdFlag]
  have hStepSjlj : ∀ st : Driver.WasmLdRouteState, st.pending = .extraVal →
      Driver.routeWasmLdToken st "-wasm-enable-sjlj" =
      { st with extraLinkerFlags := st.extraLinkerFlags.push "-wasm-enable-sjlj", pending := .none } := by
    intro st hp; unfold Driver.routeWasmLdToken; simp [hp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Driver.routeWasmLdTokens, hStepWA, hStepArch, hStepNoWA]
  · simp [Driver.routeWasmLdTokens, hStepDashL, hStepDir, hStepWA, hStepDashl, hStepLib, hStepNoWA]
  · simp [Driver.routeWasmLdTokens, hStepWA, hStepU, hStepSym, hStepArch, hStepNoWA]
  · simp [Driver.routeWasmLdTokens, hStepU, hStepSym, hStepMllvm, hStepSjlj, hStepExport]
  · simp [Driver.routeWasmLdTokens, hStepWA]
  · simp [Driver.routeWasmLdTokens, hStepStartG, hStepDashL, hStepDir, hStepEndG]

/-- **Theorem T1-13 (Flags Never Fabricate `hasRealInput`)**:
For EVERY state `st` with `st.pending = .none` and EVERY token `tok : String` classified as an
ignored, positional, or 2-argument value flag, `Driver.routeWasmLdToken st tok` preserves
`st.hasRealInput` identically — guaranteeing flag-only invocations can never bypass `no input files`. -/
theorem routeWasmLdToken_flags_preserve_hasRealInput (st : Driver.WasmLdRouteState) (tok : String)
    (hp : st.pending = .none)
    (hflag : Driver.isIgnoredWasmLdFlag tok = true ∨
             Driver.isPositionalWasmLdFlag tok = true ∨
             Driver.isWasmLdValueFlag tok = true) :
    (Driver.routeWasmLdToken st tok).hasRealInput = st.hasRealInput := by
  unfold Driver.routeWasmLdToken
  by_cases hemp : tok.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, hp]
    rcases hflag with hIgn | hPos | hVal
    · simp [hIgn]
    · have hNotIgn : Driver.isIgnoredWasmLdFlag tok = false := by
        have hdisj := (wasmLdFlagClassifiers_sound tok).2.2.2.2.2.2.2.2.1
        cases hi : Driver.isIgnoredWasmLdFlag tok <;> simp_all
      simp [hNotIgn, hPos]
    · unfold Driver.isWasmLdValueFlag at hVal
      simp only [Bool.or_eq_true, beq_iff_eq] at hVal
      repeat rcases hVal with hVal | rfl
      all_goals
        try subst hVal
        simp [Driver.isIgnoredWasmLdFlag, Driver.isPositionalWasmLdFlag, Driver.isWasmLdValueFlag]

end LeanEmscripten.Proofs
