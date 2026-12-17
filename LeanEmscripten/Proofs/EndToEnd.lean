import LeanEmscripten.Proofs.Security
import LeanEmscripten.Proofs.WasmSpec
import LeanEmscripten.Proofs.DriverAndAbi
import LeanEmscripten.Proofs.WasmPassValidators
import LeanEmscripten.Proofs.JsCoreAndTools

/-!
# Track B+ Phase 5 — Per-Layer Verified Core Contract Summary

Aggregates representative universal contracts across all five verified layers of
`lean-emscripten` Track B+ ("Zero-Node Verified Core") into a single top-level
module-contract summary `leanEmscripten_trackBPlus_verified_core` (a structured
conjunction of independently proved production module invariants — NOT a monolithic
compiler-refinement proof from C AST to Wasm semantics):

1. **Layer 1 — Security & Escaping Boundaries (`Proofs.Security`)**:
   - Traversal-proof `emrun` HTTP path resolution (`parseSafeHttpRelSegments_no_traversal`, `#33`)
   - XSS-free HTML/script escaping (`escapeHtmlChars_safe`, `#37`, `#55`)
2. **Layer 2 — Driver, CLI & ABI Cache Injectivity (`Proofs.DriverAndAbi`)**:
   - Universal system-library & port ABI cache key injectivity (`abiFingerprint_cacheKey_injective`,
     `portAbiKey_cachePath_injective`, `#50`, `#51`)
   - Atomic 2-arg CLI flag classification (`classifyClangOrLinkerFlag_twoArg_atomic`, `#10`, `#52`)
3. **Layer 3 — Wasm 3.0 Spec, Validation & Binary Codec (`Proofs.WasmSpec`)**:
   - Certified Wasm 3.0 32-bit memory limits (`validMemoryLimits_32bit_bound`, `#9`, `#28`)
4. **Layer 4 — Wasm Pass Validators & Fail-Closed Gates (`Proofs.WasmPassValidators`)**:
   - Memory64→32 limit clamping (`lowerMemory64Limits_valid_32bit`, `#28`)
   - Multi-value Asyncify scratch injectivity (`computeAsyncTypePositionIndices_injective`, `#40`)
   - Fail-closed legacy Wasm2Js retirement (`checkRetiredWasm2Js_fails_closed`, `#26`)
5. **Layer 5 — Verified JS Core, ParseTools, Emscript & Tools (`Proofs.JsCoreAndTools`)**:
   - Lexer `/=/` regex vs `/=` div-assign (`startsRegexLiteral_eq_and_comments`, `#46`)
   - Printer token-fusion protection (`joinBinOp_plus_prevents_fusion`, `#47`)
   - Fail-closed custom `--closure 2` retirement (`checkRetiredClosure_failClosed`, `#48`)
   - `ParseTools` `WASM_BIGINT=0` heap/shift synchronization (`getHeapElemSize_shift_exact`, `#49`)
   - `FilePackager` path canonicalization (`normalizeVirtualDstPath_startsWith_slash`, `#43`)
   - `Profiler` XSS-free HTML report (`renderEmProfileHtml_uses_verified_escapeHtml`, `#55`).

## Honest Trust Boundary (What This Contract Summary Does NOT Claim)
- External LLVM (`clang`, `wasm-ld`, `llvm-ar`), host OS syscalls, V8/Node.js runtime execution,
  full semantic preservation of every Wasm/JS optimization pass, and ES2022 denotational
  equivalence of `Js/Eval.lean` over upstream `src/lib/*.js` are outside the Lean kernel TCB
  and are validated empirically by the unit, E2E, Elastic Stack, Tier-1, Emscripten 7.0.3
  upstream core, and Node differential JS-eval suites.

Strict axiom hygiene: zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`,
standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

namespace LeanEmscripten.Proofs.EndToEnd

/-- **Layer 1+2 Pipeline Safety Contract**: Security boundaries + Driver/ABI cache injectivity. -/
theorem layer1_layer2_security_and_driver_sound :
    (∀ (rawPath : String) (segs : List String),
      parseSafeHttpRelSegments rawPath = .ok segs → ".." ∉ segs ∧ "." ∉ segs ∧ "" ∉ segs) ∧
    (∀ (cs : List Char) (c : Char), c ∈ Js.Spec.escapeHtmlChars cs → c ≠ '<' ∧ c ≠ '>') ∧
    (∀ (a b : AbiFingerprint), a.toCacheKey = b.toCacheKey → a = b) ∧
    (∀ (a b : PortAbiKey),
      a.toLibDirRelative = b.toLibDirRelative → a.toArchiveSuffix = b.toArchiveSuffix → a = b) ∧
    (∀ (flag : String), flag ∈ clangTwoArgFlags → ∀ (val : String),
      (Driver.classifyClangOrLinkerFlag flag (some val)).1 = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact LeanEmscripten.Proofs.parseSafeHttpRelSegments_no_traversal
  · intro cs c hc
    have h := LeanEmscripten.Proofs.escapeHtmlChars_safe cs c hc
    exact ⟨h.1, h.2.1⟩
  · exact LeanEmscripten.Proofs.abiFingerprint_cacheKey_injective
  · exact LeanEmscripten.Proofs.portAbiKey_cachePath_injective
  · exact LeanEmscripten.Proofs.classifyClangOrLinkerFlag_twoArg_atomic

/-- **Layer 3+4 Wasm Soundness Contract**: Wasm 3.0 validator + Memory64/Asyncify/Wasm2Js gates. -/
theorem layer3_layer4_wasm_core_sound :
    (∀ (lim : Wasm.Limits), lim.is64 = false → Wasm.Spec.validMemoryLimits lim = true →
      lim.initial ≤ 65536) ∧
    (∀ (lim : Wasm.Limits), Wasm.Spec.validMemoryLimits lim = true →
      Wasm.Spec.validMemoryLimits (Wasm.lowerMemory64Limits lim) = true) ∧
    (∀ (ts : Array Wasm.ValType) {i j : Nat} (hi : i < ts.size) (hj : j < ts.size),
      i < j → ts[i] = ts[j] →
      (Wasm.computeAsyncTypePositionIndices ts)[i]'(by simp [Wasm.computeAsyncTypePositionIndices]; exact hi) <
      (Wasm.computeAsyncTypePositionIndices ts)[j]'(by simp [Wasm.computeAsyncTypePositionIndices]; exact hj)) ∧
    (∀ (s : SettingsManager),
      (s.getBool "WASM" = false ∨ s.getBool "WASM2JS" = true) →
      s.getBool "ALLOW_UNVERIFIED_WASM2JS" = false →
      ∃ msg, checkRetiredWasm2Js s = .error msg) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lim h32 hv
    exact (LeanEmscripten.Proofs.validMemoryLimits_32bit_bound lim h32 hv).1
  · intro lim hv
    exact (LeanEmscripten.Proofs.lowerMemory64Limits_valid_32bit lim hv).2.2
  · intro ts i j hi hj hlt heq
    exact LeanEmscripten.Proofs.computeAsyncTypePositionIndices_injective ts hi hj hlt heq
  · exact LeanEmscripten.Proofs.checkRetiredWasm2Js_fails_closed

/-- **Layer 5 JS Core & Tools Contract**: Lexer/Printer/Closure/ParseTools/FilePackager/Profiler invariants. -/
theorem layer5_js_core_and_tools_sound :
    (∀ (nm : String) (prev : Option Js.TokKind) (cond : Bool),
      Js.startsRegexLiteral '/' '=' true (some (.punct "=")) false = true ∧
      Js.startsRegexLiteral '/' '=' true (some (.ident nm)) false = false ∧
      Js.startsRegexLiteral '/' '/' true prev cond = false ∧
      Js.startsRegexLiteral '/' '*' true prev cond = false) ∧
    (∀ (lhsStr tail : String),
      Js.joinBinOp lhsStr "+" ("+" ++ tail) true =
        lhsStr ++ (if Js.needsOpSpaceBefore lhsStr "+" then " " else "") ++ "+ " ++ ("+" ++ tail)) ∧
    (∀ (s : SettingsManager),
      s.getInt "USE_CLOSURE_COMPILER" ≥ 2 →
      s.getBool "ALLOW_UNVERIFIED_CLOSURE" = false →
      (checkRetiredClosure s).isOk = false) ∧
    (∀ (ty : String) (mem64 wasmBigInt : Bool),
      let sz := Js.getHeapElemSize (Js.getHeapForTypePure ty mem64 wasmBigInt)
      (sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8) ∧ (1 <<< Js.getHeapShiftForSize sz = sz)) ∧
    (∀ (d : String), (Tools.normalizeVirtualDstPath d).startsWith "/" = true) ∧
    (∀ (n m : Nat) (payload : String),
      (∀ c ∈ (Js.Spec.escapeHtml payload).toList, c ≠ '<' ∧ c ≠ '>') ∧
      Tools.renderEmProfileHtml n m payload =
        "<!doctype html><html><head><meta charset=\"utf-8\"><title>Emscripten Toolchain Profile</title></head>" ++
        "<body><h1>Emscripten Toolchain Profile (lean-emscripten)</h1>" ++
        s!"<p>Collected {n} profile events from {m} trace file(s).</p>" ++
        s!"<pre id=\"data\">{Js.Spec.escapeHtml payload}</pre></body></html>\n") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact LeanEmscripten.Proofs.JsCoreAndTools.startsRegexLiteral_eq_and_comments
  · exact LeanEmscripten.Proofs.JsCoreAndTools.joinBinOp_plus_prevents_fusion
  · exact LeanEmscripten.Proofs.JsCoreAndTools.checkRetiredClosure_failClosed
  · exact LeanEmscripten.Proofs.JsCoreAndTools.getHeapElemSize_shift_exact
  · exact LeanEmscripten.Proofs.JsCoreAndTools.normalizeVirtualDstPath_startsWith_slash
  · exact LeanEmscripten.Proofs.JsCoreAndTools.renderEmProfileHtml_uses_verified_escapeHtml

/--
**Top-Level Track B+ Verified Core Module-Contract Summary (`leanEmscripten_trackBPlus_verified_core`)**:
Simultaneously summarizes representative universal module contracts across Layers 1–5 of the
production `lean-emscripten` codebase with zero `sorry`, zero `native_decide`, and standard
Lean kernel axioms only.
-/
theorem leanEmscripten_trackBPlus_verified_core :
    -- Layer 1 & 2: Security boundaries & ABI/CLI soundness
    ((∀ (rawPath : String) (segs : List String),
        parseSafeHttpRelSegments rawPath = .ok segs → ".." ∉ segs ∧ "." ∉ segs ∧ "" ∉ segs) ∧
     (∀ (a b : AbiFingerprint), a.toCacheKey = b.toCacheKey → a = b) ∧
     (∀ (a b : PortAbiKey),
        a.toLibDirRelative = b.toLibDirRelative → a.toArchiveSuffix = b.toArchiveSuffix → a = b)) ∧
    -- Layer 3 & 4: Certified Wasm 3.0 limits & fail-closed Wasm2Js retirement
    ((∀ (lim : Wasm.Limits), Wasm.Spec.validMemoryLimits lim = true →
        Wasm.Spec.validMemoryLimits (Wasm.lowerMemory64Limits lim) = true) ∧
     (∀ (s : SettingsManager),
        (s.getBool "WASM" = false ∨ s.getBool "WASM2JS" = true) →
        s.getBool "ALLOW_UNVERIFIED_WASM2JS" = false →
        ∃ msg, checkRetiredWasm2Js s = .error msg)) ∧
    -- Layer 5: Verified JS core, fail-closed `--closure 2` retirement, ParseTools shift sync, Tools path/XSS
    ((∀ (s : SettingsManager),
        s.getInt "USE_CLOSURE_COMPILER" ≥ 2 →
        s.getBool "ALLOW_UNVERIFIED_CLOSURE" = false →
        (checkRetiredClosure s).isOk = false) ∧
     (∀ (ty : String) (mem64 wasmBigInt : Bool),
        let sz := Js.getHeapElemSize (Js.getHeapForTypePure ty mem64 wasmBigInt)
        1 <<< Js.getHeapShiftForSize sz = sz) ∧
     (∀ (d : String), (Tools.normalizeVirtualDstPath d).startsWith "/" = true)) := by
  have h12 := layer1_layer2_security_and_driver_sound
  have h34 := layer3_layer4_wasm_core_sound
  have h5 := layer5_js_core_and_tools_sound
  refine ⟨⟨h12.1, h12.2.2.1, h12.2.2.2.1⟩, ⟨h34.2.1, h34.2.2.2⟩, ⟨h5.2.2.1, ?_, h5.2.2.2.2.1⟩⟩
  intro ty mem64 wasmBigInt
  exact (h5.2.2.2.1 ty mem64 wasmBigInt).2

end LeanEmscripten.Proofs.EndToEnd
