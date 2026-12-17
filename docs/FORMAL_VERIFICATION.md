# Formal Verification Architecture & Engineering Boundaries

`lean-emscripten` (Track B+ **Zero-Node Verified Core**) includes **252 machine-checked public theorems** (`2,735` total audited theorem/lemma declarations across **17 proof modules**, `11,584` LOC), compiled and verified automatically by the Lean 4 kernel (`v4.36.0`) on every `lake build`:

- **Zero `sorry` / `admit`**
- **Zero compiler warnings**
- **Zero `native_decide` / `bv_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`** — **standard Lean kernel axioms only** (`propext`, `Classical.choice`, `Quot.sound`)
- **Zero `partial def` across all 70 production modules (`89 → 0`)** and **`0` panicking `!` ops across all 31 strict verified-core modules** (enforced by [`scripts/check_proof_hygiene.py`](../scripts/check_proof_hygiene.py))
- **Direct production proofs** over `lean-emscripten` Wasm/JS/compiler/driver/tool passes, explicitly distinguished below from **abstract algorithm/graph models** and **external differential oracles** (which complement end-to-end tests rather than replacing them)

---

## Proof Suite Inventory (252 Public Theorems across 17 Proof Modules)

| Module | Public Theorems | Scope |
|---|---:|---|
| [`LeanEmscripten/Proofs.lean`](../LeanEmscripten/Proofs.lean) | **36** | Core binary codecs (ULEB128, SLEB128, VLQ, Base64, MiniLZ4, Wasm header/custom-section framing, section/extern/valtype tag bijections), `alignMemory`, data-segment zero-trimming memory equivalence, Wasm peepholes & constant folding, integer comparison negation (with explicit IEEE-754 NaN exclusion for floats), low-memory offset folding, associative `i32.add` reassociation, zero-local elimination, stack-neutral local forwarding, duplicate-function merging, `ulebByteLen` frequency-reordering optimality, Asyncify state machine & $N$-frame unwind/rewind, JS constant folding & dead-branch/post-return soundness, `MEMORY64=2` bounds check, MetaDCE reachability monotonicity |
| [`LeanEmscripten/Proofs/Encodings.lean`](../LeanEmscripten/Proofs/Encodings.lean) | **15** | Direct production `ByteArray` round-trips for `decodeUleb`/`encodeUleb` and `decodeSleb`/`encodeSleb` with arbitrary prefix/suffix slices; exact `ulebByteLen` & `slebByteLen` byte-length characterization; disjointness of non-negative SLEB128 first bytes from Wasm `BlockType` tags (`0x40`, `ValType`); direct production `decodeVlq`/`encodeVlq`, `Base64` alphabet bijection, `Utils` alignment, and `parseRadixDigit?`/`parseRadixNat?` radix soundness proofs |
| [`LeanEmscripten/Proofs/WasmBinary.lean`](../LeanEmscripten/Proofs/WasmBinary.lean) | **12** | Direct production binary parser↔encoder round-trips (`readByte`, `readBytes`, `readUleb`, `readSleb`, `readLE32`, `readLE64`, `readValType`/`pushValType` incl. WasmGC typed refs, `readLimits`/`pushLimits`, `readBlockType`/`pushBlockType`, single- & multi-memory `readMemArg`/`pushMemArg`, `readInstr`/`encodeInstr` across **44 instruction constructors** covering MVP, EH, tail calls, refs, all 6 WasmGC `0xfb`, all 11 bulk/table `0xfc`, all 5 SIMD128 `0xfd`, and `0xfe` atomics, plus `readString`/`pushString` exact UTF-8 byte framing) |
| [`LeanEmscripten/Proofs/WasmPasses.lean`](../LeanEmscripten/Proofs/WasmPasses.lean) | **23** | Direct production Wasm optimization & finalization passes: `packLocalDecls` (4 theorems: exact local-sequence preservation, strict positive counts, adjacent distinctness, size bound `≤ vts.size`); `remapBlockType`/`remapInstrTypes` functor identity & composition laws; `dedupTypes` WasmGC & trivial-module preservation; `stripOptSections` semantic-section preservation, debug/metadata completeness & idempotence; `legalizeFuncType` zero-`i64` guarantee, exact arity expansion, identity on `i64`-free types & idempotence; `rewriteImportModules` functor laws & module-shape preservation; `instrStackArity` control-flow conservatism (`block`/`loop`/`if`/`else`/`end`/`br`/`br_if`/`br_table`/`return`/`unreachable`); `trimZeroDataSegments` non-data section preservation |
| [`LeanEmscripten/Proofs/LocalColoring.lean`](../LeanEmscripten/Proofs/LocalColoring.lean) | **8** | **Direct production (5 theorems):** `Wasm.remapInstrLocal` functor laws & verbatim preservation of non-local instructions; `Wasm.colorModuleLocals` module-section isolation; word-level (`BitVec 64` / `UInt64` bitset) `verifyLocalColoring_sound` (`LC-8`) directly bridging production `Wasm.verifyLocalColoring = true` into `ColoringSoundContract` + param identity + non-param separation (with `buildWasmCfgWithWitness` + `Spec.verifyWasmCfg` wired in `WasmPassValidators.lean`). **Parametric operational model (3 theorems):** `localColoring_init_sim`, `localColoring_step_sim`, `localColoring_trace_equiv` over production `Wasm.Instr` |
| [`LeanEmscripten/Proofs/TailCallOpt.lean`](../LeanEmscripten/Proofs/TailCallOpt.lean) | **9** | **Direct production (8 theorems):** `isMemLoadOp`/`isMemStoreOp` disjointness, `emitSpRestore`/`matchSpRestoreAt` exact round-trip, `applyTailCallOptPass` module-section isolation, `matchShadowSpPrologue_verified_global` & `detectNonEscapingShadowSp_verified_global` (only accepts verified `__stack_pointer`, guarding Bug B2), `detectNonEscapingShadowSp_rejects_nonTailCall` (rejects intervening non-tail calls, guarding Bug B3), and `flowsToFuncReturn_false_of_fallthrough_after_if` (guarding R2-6.2). **Abstract model (1 theorem):** `tailCallPromote_equiv_and_O1_depth` |
| [`LeanEmscripten/Proofs/ElasticStack.lean`](../LeanEmscripten/Proofs/ElasticStack.lean) | **18** | **Direct production (9 theorems):** `allStorableTypes_append`, `applyElasticStackPass_noop_of_empty_targets`, `validateElasticStructural_sound` (imports/datas/memories/tables/exports preservation, `out.funcTypes.size = out.codes.size`, function export index bounds, and exact `FuncType` preservation), `validateElasticModule_mem0_isolation` (every generated helper instruction touches only `spillMemIdx`), `computeEnsureGrowPlan_sound` (u32 wrap rejection, `curPages + growPages ≤ maxPages`, and `curSp + needed ≤ newLimit`), `applyElasticStackPass_maxTargets_failClosed` (`ES-7`), `emitElasticTailCall_restores_depth` (`ES-10`), `findUnmatchedElasticOnlyPatterns_empty_of_onlyList_empty` (`ES-11`), and `applyElasticStackPass_onlyList_unmatched_failClosed` (`ES-12`). **Abstract algorithm/graph/CEK models (9 theorems):** `elastic_singleSegment_roundtrip`, `elastic_multiSegment_roundtrip`, `stepElastic_depth_bound`, `runElasticSteps_depth_bound`, `elastic_simulates_recursive_aux`, `elastic_equiv_and_bounded_depth`, `DirPath.trans`, `virtualHub_reach_iff` (`ES-8`), and `reentrant_pruning_sound` (`ES-9`) |
| [`LeanEmscripten/Proofs/Tier1Generic.lean`](../LeanEmscripten/Proofs/Tier1Generic.lean) | **14** | **Direct production (14 theorems):** `-sERROR_ON_SIGNATURE_MISMATCH=1` (`filterSignatureMismatchNames` exact membership & zero false positives), `-sWASM_NO_INLINE_FUNCS` (`matchesFuncNamePattern` empty & lone-underscore rejection + reflexivity), Elastic Stack introspection intrinsics (`u32ToSignedI32` canonical signed-32-bit SLEB128 bounds, parametric `argBufSize` `rewriteElasticIntrinsicBody` exact getter semantics & non-interference, acyclic `rewriteAcyclicElasticLimitBody`), `-sMIMALLOC_NEW_THROWS=1` (`patchMimallocAllocOverride` idempotence & fail-closed `.error` on missing anchor), and `wasm-ld` flag routing (`T1-11`..`T1-13`) |
| [`LeanEmscripten/Proofs/ConfigAndPorts.lean`](../LeanEmscripten/Proofs/ConfigAndPorts.lean) | **14** | Direct production `FeatureMatrix` proofs (`disable` overrides `enable`, `enable` override when not disabled, `WASM2JS` disables growable ArrayBuffers, 4-platform browser/Node version monotonicity, no dead features, `autoEnableFeatures` no-op); compile-time kernel audit of **all 29 official + contrib `Ports.allOfficialPorts`** (exact count 29, pairwise distinct names, non-empty name + `https://` URL + 128-char lowercase hex SHA-512 on every port, dependency closure, strict topological ordering, and **global transitive DAG acyclicity** `¬ PortTransDep a a`); direct `SystemLibs` ABI mutual exclusion (`mtSuffixAndFlags`, `ehSuffixAndFlags`, `sjljSuffixAndFlags`) |
| [`LeanEmscripten/Proofs/JsAndCompiler.lean`](../LeanEmscripten/Proofs/JsAndCompiler.lean) | **7** | Direct production `Js.minInitChars`/`minLaterChars` validity & injectivity; `Js.shortIdent` identifier validity and **global collision-freedom** (`Js.shortIdent a = Js.shortIdent b → a = b` across all `Nat`); `Js.jsReservedNames` zero duplicates & complete 40-keyword ES6 coverage; `Wasm.shortIdent` validity & **global collision-freedom** (`Wasm.shortIdent a = Wasm.shortIdent b → a = b`); `ResponseFile.escapeResponseChars` universal POSIX double-quote round-trip & `escapeResponseArg` quoting/empty-arg invariants |
| [`LeanEmscripten/Proofs/IssueFixes.lean`](../LeanEmscripten/Proofs/IssueFixes.lean) | **31** | Direct production regression-prevention theorems covering Issues #1–#7, cold-cache `libc-mt`, parallel system-library builds, and `Wasm2Js` |
| [`LeanEmscripten/Proofs/Security.lean`](../LeanEmscripten/Proofs/Security.lean) | **10** | **Track B+ Phase 0 (Direct production):** `parseSafeHttpRelSegments_no_traversal` (`#33` `emrun` path-traversal rejection), `isPathWithinRoot_sound` (`#33`/`#35` symlink/root containment), `escapeHtmlChars_safe` & `escapeScriptBody_no_close_tag` (`#37`/`#55` XSS-free HTML & `</script>` escaping), single-pass `Html` placeholder splice non-interference (`#37`/`#45`), and `emrun` single `Content-Type` header preservation (`#41`) |
| [`LeanEmscripten/Proofs/WasmSpec.lean`](../LeanEmscripten/Proofs/WasmSpec.lean) | **12** | **Track B+ Phase 1 (Direct production & certified validator):** structured `ElemSegment` (`0..7`) `mapAll` functor laws (`#29`), GC-safe `internFuncType_sound` (`#36`), `validMemoryLimits_32bit_bound` (`#9`/`#28`), certified `Wasm.Spec.validateInstr` soundness for `rethrow`/`if`-without-`else`/`ref.null`/`call_indirect`/`return_call_indirect`, `Wasm.Spec.verifyWasmCfg` CFG witness soundness, and `Wasm.Spec.evalConstExpr` bit-exact constant round-trips (`#27`) |
| [`LeanEmscripten/Proofs/DriverAndAbi.lean`](../LeanEmscripten/Proofs/DriverAndAbi.lean) | **10** | **Track B+ Phase 2 (Direct production):** universal `AbiFingerprint.toCacheKey` injectivity (`abiFingerprint_cacheKey_injective`, `abiFlags_ne_implies_cacheKey_ne`), universal 7-field `PortAbiKey` cache path injectivity (`portAbiKey_cachePath_injective`, `#50`/`#51`), atomic 2-arg `Driver.classifyClangOrLinkerFlag` soundness (`#10`/`#52`, which caught a live `-undefined` vs `-u<sym>` bug during proving), `isDylinkWasmModule` detection (`#53`), and `CacheBoundInvocation` typestate preservation (`#39`/`#54`) |
| [`LeanEmscripten/Proofs/WasmPassValidators.lean`](../LeanEmscripten/Proofs/WasmPassValidators.lean) | **12** | **Track B+ Phase 3 (Direct production & TV):** `LC-8` CFG witness soundness (`buildWasmCfgWithWitness` + `verifyWasmCfg`), Relaxed SIMD `273`/`275` stack arity (`#38`), `Asyncify` multi-value scratch local injectivity (`computeAsyncTypePositionIndices_injective`, `#40`), `lowerMemory64Limits_valid_32bit` (`#28`), overlap-aware `trimZeroDataSegments` (`#42`), `typed-ref` remapping (`#31`), and fail-closed legacy Wasm2Js retirement (`checkRetiredWasm2Js_fails_closed`, `#26`) |
| [`LeanEmscripten/Proofs/JsCoreAndTools.lean`](../LeanEmscripten/Proofs/JsCoreAndTools.lean) | **17** | **Track B+ Phase 4 (Direct production):** `Js.startsRegexLiteral` `/=/` vs `/=` & comments (`#46`), `Js.joinBinOp` token-fusion prevention (`a+++b`, `a---b`, `a//re/`, `#47`), `printStmtAux_wraps_openIf_cons` nested dangling-`else` protection (`#47`), fail-closed custom `--closure 1/2` retirement (`checkRetiredClosure_failClosed`, `#48`), `ParseTools` `WASM_BIGINT=0` heap/shift synchronization (`getHeapElemSize_shift_exact`, `#49`), `extractEmJsParamName` compact pointer/array parsing (`#49`), `Tools.normalizeVirtualDstPath` leading-slash invariant (`#43`), `WebIdlBinder` inheritance topological sort (`#44`), and `renderEmProfileHtml` XSS-free escaping (`#55`) |
| [`LeanEmscripten/Proofs/EndToEnd.lean`](../LeanEmscripten/Proofs/EndToEnd.lean) | **4** | **Track B+ Phase 5 (Composed top-level contract):** `layer1_layer2_security_and_driver_sound`, `layer3_layer4_wasm_core_sound`, `layer5_js_core_and_tools_sound`, and `leanEmscripten_trackBPlus_verified_core` composing Layers 1–5 end-to-end with explicit TCB boundary documentation |

---

## Running Verification, Axiom Audit & Hygiene Ratchet

Because all 17 proof modules are imported by [`LeanEmscripten.lean`](../LeanEmscripten.lean) and [`ProofAudit`](../ProofAudit.lean) is a default build target in [`lakefile.toml`](../lakefile.toml) (kept separate from `LeanEmscripten` so the production `lean-emscripten` binary never links `libLean`), every `lake build` automatically enforces:
- **Standard kernel axioms only** (`propext`, `Classical.choice`, `Quot.sound`) across **every** declaration (`13,013` audited constants, `2,735` proof theorems/lemmas across `87` modules) in `LeanEmscripten.*` via `Lean.collectAxioms`.
- **Zero custom `axiom` declarations** anywhere in `LeanEmscripten.*` (even unused ones).
- **Zero unimported proof files**: every `.lean` file in `LeanEmscripten/Proofs/` (recursively) plus `LeanEmscripten/Proofs.lean` must be imported by `LeanEmscripten.lean`.
- **Zero forbidden tokens** (`sorry`, `admit`, `native_decide`, `bv_decide`, `axiom`, `sorryAx`, `ofReduceBool`, `trustCompiler`, `implemented_by`) outside comments/strings in proof files — catching even anonymous `example` blocks.
- **Zero `partial def` across all 70 production modules** and monotonic `!` panic ratchet via [`scripts/check_proof_hygiene.py`](../scripts/check_proof_hygiene.py).

```bash
# 1. Build lean-emscripten + kernel-check all 252 public theorems + run compile-time ProofAudit
lake build

# 2. Enforce zero-partial / panic ratchet across all 70 production modules
python3 scripts/check_proof_hygiene.py

# 3. Run fresh axiom/completeness/token audit (even on warm Lake cache) + 18 adversarial bypass self-tests
bash scripts/verify_proof_axioms.sh --adversarial
```

---

## Architectural Pushback: Where Lean Proofs Replace Tests — and Where Tests Must Stay

A natural question when porting a compiler toolchain to Lean 4 is: *"Can we replace tests with Lean proofs so the codebase becomes permanently robust and maintainable?"*

The honest engineering answer is **no — proofs and tests are complementary, not interchangeable**. Formalizing the right boundary gives massive long-term leverage (and already caught 7 upstream Emscripten bugs, 2 of our own bugs, and 2 live bugs during Track B+ proving itself — `-undefined` vs `-u<sym>` in `Driver/Emcc` and Relaxed SIMD opcode `273`/`275` in `Asyncify`/`Wasm.Spec`); formalizing the wrong boundary creates brittle proof maintenance debt without real safety guarantees.

### Tier 1 — High ROI: Proofs Genuinely Beat Unit Tests

These components are pure, self-contained mathematical specifications where a Lean proof eliminates entire bug classes across infinitely many inputs (or exhaustively audits finite tables at compile time):

1. **Binary wire codecs & framing** (`LEB128`, `Base64`, `VLQ`, `LZ4`, Wasm binary parser/encoder, structured `ElemSegment`, UTF-8 string length prefixing): A single round-trip theorem covers every integer, byte array, and multi-byte UTF-8 string.
2. **Collision-free naming, ABI caching & escaping** (`Js.shortIdent`, `Wasm.shortIdent`, `AbiFingerprint`, `PortAbiKey`, `ResponseFile.escapeResponseChars`, `Js.Spec.escapeHtmlChars`, `parseSafeHttpRelSegments`): Injectivity and XSS/traversal freedom over all strings/inputs cannot be exhaustively tested, yet take compact proofs that permanently close entire security and cache-poisoning classes.
3. **Algebraic, CFG & local IR laws** (peephole rewrites, `legalizeFuncType`, `packLocalDecls`, `remapInstrTypes`, `stripOptSections`, `alignMemory`, `lowerMemory64Limits`, `computeAsyncTypePositionIndices`, `LC-8` `verifyLocalColoring` + `verifyWasmCfg`, `Js.startsRegexLiteral`, `Js.joinBinOp`): Small, composable invariants directly over production functions that survive refactoring easily and fail `lake build` immediately on regression.
4. **Finite configuration & catalog integrity** (`FeatureMatrix` monotonicity/overrides, all 29 `Ports.allOfficialPorts` HTTPS/SHA-512/DAG-acyclicity, `SystemLibs` ABI mutual exclusion, `clangTwoArgFlags` atomic arity): Compile-time kernel verification replaces fragile runtime assertions.

### Tier 2 — Moderate ROI: Certified Validators & Structural Invariants, Tested End-to-End

Full-module optimization pipelines (`inlining`, structured CFG `block`/`br_if` → `if-else` conversion, fixed-point duplicate-function merging, `ASYNCIFY` full-CFG rewriting, `CtorEval`, `Js/Eval.lean`, optional retired `Wasm2Js` / `--closure 1/2`) interact with the entire WebAssembly 2.0/3.0 and ECMAScript operational semantics:

- Mechanizing full CompCert/CakeML-level operational-semantics equivalence for a 36K-LOC Wasm+JS toolchain (or full ES2022 denotational semantics for `Js/Eval.lean`) would add 50K–150K LOC of proof infrastructure and slow every optimization iteration to a crawl.
- **Track B+ balance (applied here):** Prove **structural, validator & fail-closed invariants** directly on the production passes, wire mandatory post-link `Wasm.Spec.validateWasmModule` and `LC-8` `verifyWasmCfg` gates, fail closed by default on retired legacy `Wasm2Js` (`#26`) and custom `--closure 1/2` (`#48`), keep `Js/Eval.lean` 100% total (`0 partial`, `0 !`) with fail-closed recursion fuel AND verify JS evaluation differentially against Node 24 (`scripts/verify_js_eval_vs_node.py`) with an opt-in `--js-eval=node` escape hatch.

### Tier 3 — Honest Trust Boundaries: Differential & E2E Tests Are Non-Negotiable

Formal proofs in Lean **cannot** replace tests at external trust boundaries, because any proof about an external system only proves properties of your *assumed model* of that system — if the external tool changes, the proof still compiles while production breaks:

1. **External LLVM (`clang`, `wasm-ld`, `llvm-ar`, …):** CLI flags, target triples, relocation encodings, LTO/Wasm-EH/table64 codegen, and LLVM version upgrades.
2. **Upstream Emscripten `src/lib/*.js` & `system/` C/C++ libraries:** 40+ untyped JavaScript runtime libraries containing `#if`/`{{{ ... }}}` macros, dynamic property lookups, and browser/Node environment assumptions.
3. **Target JavaScript & WebAssembly engines (V8 / Node.js / browsers):** `WebAssembly.validate`, `table64`, `SharedArrayBuffer`, `Atomics.wait`, `Worker` pthreads, `WebAssembly.Exception`, JSPI.
4. **OS, filesystem, process, and build-system integration:** `emcmake`, `emconfigure`, `emmake`, file locking, symlinks, Windows `.cmd` wrappers, and standalone zero-`emsdk` distributions.

For Tier 3, our test suites remain essential and permanently complementary to the proof suite (all verified green on Track B+ Phase 5):
- Proof axiom & adversarial bypass audit: [`scripts/verify_proof_axioms.sh`](../scripts/verify_proof_axioms.sh) `--adversarial` (**20 / 20**; `AUDIT_OK modules=87 proofModules=17 consts=13013 proofTheorems=2735`)
- Hygiene ratchet: [`scripts/check_proof_hygiene.py`](../scripts/check_proof_hygiene.py) (**`files=70, partial=0/0, bang=723/723, strict_zero_partial=66, strict_zero_panic=31`**)
- Unit tests: `.lake/build/bin/lean-emscripten-test` (**683 / 683**)
- E2E & strict `env -i` LLVM-only isolation suite: [`scripts/verify_e2e.sh`](../scripts/verify_e2e.sh) (**237 / 237**)
- Elastic Linear Stack, Local Coloring & Tail-Call E2E suite: [`scripts/verify_elastic_stack.sh`](../scripts/verify_elastic_stack.sh) (**32 / 32**) + headless Chrome DedicatedWorker/pthread test [`scripts/verify_chrome_worker_elastic.mjs`](../scripts/verify_chrome_worker_elastic.mjs)
- Generic Tier-1 flags & intrinsics E2E suite: [`scripts/verify_tier1_generic.sh`](../scripts/verify_tier1_generic.sh) (**14 / 14**)
- Pure-Lean `Js/Eval` vs Node 24 differential oracle: [`scripts/verify_js_eval_vs_node.py`](../scripts/verify_js_eval_vs_node.py) (**4 / 4**)
- Official upstream Emscripten 7.0.3 differential parity: [`scripts/verify_upstream_core.sh`](../scripts/verify_upstream_core.sh) (**246 / 246**)
- Real-world stress test: `FawadHa1der/lean4@qed64-wasm64` + `QED64` (96 / 96 `GATE PASSED`)
- Upstream LLVM temporary CI checks & retirement tracking: [`docs/UPSTREAM_LLVM_WORKAROUNDS.md`](./UPSTREAM_LLVM_WORKAROUNDS.md)

### Maintainability Rule Going Forward

To keep formal verification **low-friction and high-value** over time:
1. **Prove directly over production code, not shadow models.** Extract small, structurally terminating pure kernels (`packLocalStep`, `shortIdentBucket`, `escapeResponseChars`, `startsRegexLiteral`, `joinBinOp`, `computeAsyncTypePositionIndices`) with zero runtime overhead so proofs talk directly to the exact bytes/strings executed in production.
2. **Keep proofs modular by layer** (`LeanEmscripten/Proofs/*.lean`), so editing JS optimization never triggers recompilation of Wasm binary or Ports proofs.
3. **Enforce standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`) and **`partial = 0`** across production via `ProofAudit` and `scripts/check_proof_hygiene.py`.

