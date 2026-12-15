# Formal Verification Architecture & Engineering Boundaries

`lean-emscripten` includes **186 machine-checked public theorems** across 11 proof modules, compiled and verified automatically by the Lean 4 kernel (`v4.36.0`) on every `lake build`:

- **Zero `sorry` / `admit`**
- **Zero compiler warnings**
- **Zero `native_decide` / `bv_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`** — **standard Lean kernel axioms only** (`propext`, `Classical.choice`, `Quot.sound`)
- **Direct production proofs** over `lean-emscripten` Wasm/JS/compiler passes, explicitly distinguished below from **abstract algorithm/graph models** (which complement end-to-end differential tests rather than replacing them)

---

## Proof Suite Inventory (186 Public Theorems)

| Module | Public Theorems | Scope |
|---|---|---|
| [`LeanEmscripten/Proofs.lean`](../LeanEmscripten/Proofs.lean) | **36** | Core binary codecs (ULEB128, SLEB128, VLQ, Base64, MiniLZ4, Wasm header/custom-section framing, section/extern/valtype tag bijections), `alignMemory`, data-segment zero-trimming memory equivalence, Wasm peepholes & constant folding, integer comparison negation (with explicit IEEE-754 NaN exclusion for floats), low-memory offset folding, associative `i32.add` reassociation, zero-local elimination, stack-neutral local forwarding, duplicate-function merging, `ulebByteLen` frequency-reordering optimality, Asyncify state machine & $N$-frame unwind/rewind, JS constant folding & dead-branch/post-return soundness, `MEMORY64=2` bounds check, MetaDCE reachability monotonicity |
| [`LeanEmscripten/Proofs/Encodings.lean`](../LeanEmscripten/Proofs/Encodings.lean) | **15** | Direct production `ByteArray` round-trips for `decodeUleb`/`encodeUleb` and `decodeSleb`/`encodeSleb` with arbitrary prefix/suffix slices; exact `ulebByteLen` & `slebByteLen` byte-length characterization; disjointness of non-negative SLEB128 first bytes from Wasm `BlockType` tags (`0x40`, `ValType`); direct production `decodeVlq`/`encodeVlq`, `Base64` alphabet bijection, `Utils` alignment, and `parseRadixDigit?`/`parseRadixNat?` radix soundness proofs |
| [`LeanEmscripten/Proofs/WasmBinary.lean`](../LeanEmscripten/Proofs/WasmBinary.lean) | **12** | Direct production binary parser↔encoder round-trips (`readByte`, `readBytes`, `readUleb`, `readSleb`, `readLE32`, `readLE64`, `readValType`/`pushValType` incl. WasmGC typed refs, `readLimits`/`pushLimits`, `readBlockType`/`pushBlockType`, single- & multi-memory `readMemArg`/`pushMemArg`, `readInstr`/`encodeInstr` across **44 instruction constructors** covering MVP, EH, tail calls, refs, all 6 WasmGC `0xfb`, all 11 bulk/table `0xfc`, all 5 SIMD128 `0xfd`, and `0xfe` atomics, plus `readString`/`pushString` exact UTF-8 byte framing) |
| [`LeanEmscripten/Proofs/WasmPasses.lean`](../LeanEmscripten/Proofs/WasmPasses.lean) | **23** | Direct production Wasm optimization & finalization passes: `packLocalDecls` (4 theorems: exact local-sequence preservation, strict positive counts, adjacent distinctness, size bound `≤ vts.size`); `remapBlockType`/`remapInstrTypes` functor identity & composition laws; `dedupTypes` WasmGC & trivial-module preservation; `stripOptSections` semantic-section preservation, debug/metadata completeness & idempotence; `legalizeFuncType` zero-`i64` guarantee, exact arity expansion, identity on `i64`-free types & idempotence; `rewriteImportModules` functor laws & module-shape preservation; `instrStackArity` control-flow conservatism (`block`/`loop`/`if`/`else`/`end`/`br`/`br_if`/`br_table`/`return`/`unreachable`); `trimZeroDataSegments` non-data section preservation |
| [`LeanEmscripten/Proofs/LocalColoring.lean`](../LeanEmscripten/Proofs/LocalColoring.lean) | **8** | **Direct production (5 theorems):** `Wasm.remapInstrLocal` functor laws & verbatim preservation of non-local instructions; `Wasm.colorModuleLocals` module-section isolation; word-level (`BitVec 64` / `UInt64` bitset) `verifyLocalColoring_sound` (`LC-8`) directly bridging production `Wasm.verifyLocalColoring = true` into `ColoringSoundContract` + param identity + non-param separation. **Parametric operational model (3 theorems, modulo CFG soundness of `buildWasmCfg`):** `localColoring_init_sim`, `localColoring_step_sim`, `localColoring_trace_equiv` over production `Wasm.Instr` |
| [`LeanEmscripten/Proofs/TailCallOpt.lean`](../LeanEmscripten/Proofs/TailCallOpt.lean) | **8** | **Direct production (7 theorems):** `isMemLoadOp`/`isMemStoreOp` disjointness, `emitSpRestore`/`matchSpRestoreAt` exact round-trip, `applyTailCallOptPass` module-section isolation, `matchShadowSpPrologue_verified_global` & `detectNonEscapingShadowSp_verified_global` (only accepts verified `__stack_pointer`, guarding Bug B2), `detectNonEscapingShadowSp_rejects_nonTailCall` (rejects intervening non-tail calls, guarding Bug B3), and `flowsToFuncReturn_false_of_fallthrough_after_if` (guarding R2-6.2). **Abstract model (1 theorem):** `tailCallPromote_equiv_and_O1_depth` |
| [`LeanEmscripten/Proofs/ElasticStack.lean`](../LeanEmscripten/Proofs/ElasticStack.lean) | **18** | **Direct production (9 theorems):** `allStorableTypes_append`, `applyElasticStackPass_noop_of_empty_targets`, `validateElasticStructural_sound` (imports/datas/memories/tables/exports preservation, `out.funcTypes.size = out.codes.size`, function export index bounds, and exact `FuncType` preservation), `validateElasticModule_mem0_isolation` (every generated helper instruction touches only `spillMemIdx`), `computeEnsureGrowPlan_sound` (u32 wrap rejection, `curPages + growPages ≤ maxPages`, and `curSp + needed ≤ newLimit`, guarding Bug B8 without brittle instruction-offset pinning), `applyElasticStackPass_maxTargets_failClosed` (`ES-7`, fail-closed target cap), `emitElasticTailCall_restores_depth` (`ES-10`, exact `gDepth` restore + depth-isolation wrapper / direct `return_call_indirect` selection), `findUnmatchedElasticOnlyPatterns_empty_of_onlyList_empty` (`ES-11`, zero false positives in auto-SCC mode), and `applyElasticStackPass_onlyList_unmatched_failClosed` (`ES-12`, fail-closed glob-drift guard on unmatched `-sELASTIC_STACK_ONLY` patterns). **Abstract algorithm/graph/CEK models (9 theorems):** `elastic_singleSegment_roundtrip`, `elastic_multiSegment_roundtrip`, `stepElastic_depth_bound`, `runElasticSteps_depth_bound`, `elastic_simulates_recursive_aux`, `elastic_equiv_and_bounded_depth`, `DirPath.trans`, `virtualHub_reach_iff` (`ES-8`, bipartite signature-hub reachability equivalence), and `reentrant_pruning_sound` (`ES-9`, exact reverse-BFS reentrancy pruning soundness) |
| [`LeanEmscripten/Proofs/Tier1Generic.lean`](../LeanEmscripten/Proofs/Tier1Generic.lean) | **14** | **Direct production (14 theorems):** `-sERROR_ON_SIGNATURE_MISMATCH=1` (`filterSignatureMismatchNames` exact membership & zero false positives), `-sWASM_NO_INLINE_FUNCS` (`matchesFuncNamePattern` empty & lone-underscore rejection + reflexivity), Elastic Stack introspection intrinsics (`u32ToSignedI32` canonical signed-32-bit SLEB128 bounds, parametric `argBufSize` `rewriteElasticIntrinsicBody` exact getter semantics & non-interference, acyclic `rewriteAcyclicElasticLimitBody`), `-sMIMALLOC_NEW_THROWS=1` (`patchMimallocAllocOverride` idempotence & fail-closed `.error` on missing anchor), and `wasm-ld` flag routing (`wasmLdFlagClassifiers_sound` `T1-11` 3-way pairwise disjointness, `routeWasmLdTokens_wholeArchive_and_valueFlag_sound` `T1-12` universal positional whole-archive scoping & 2-arg value-flag pairing, `routeWasmLdToken_flags_preserve_hasRealInput` `T1-13` flag-only `no input files` preservation) |
| [`LeanEmscripten/Proofs/ConfigAndPorts.lean`](../LeanEmscripten/Proofs/ConfigAndPorts.lean) | **14** | Direct production `FeatureMatrix` proofs (`disable` overrides `enable`, `enable` override when not disabled, `WASM2JS` disables growable ArrayBuffers, 4-platform browser/Node version monotonicity, no dead features, `autoEnableFeatures` no-op); compile-time kernel audit of **all 29 official + contrib `Ports.allOfficialPorts`** (exact count 29, pairwise distinct names, non-empty name + `https://` URL + 128-char lowercase hex SHA-512 on every port, dependency closure, strict topological ordering, and **global transitive DAG acyclicity** `¬ PortTransDep a a`); direct `SystemLibs` ABI mutual exclusion (`mtSuffixAndFlags`, `ehSuffixAndFlags`, `sjljSuffixAndFlags`) |
| [`LeanEmscripten/Proofs/JsAndCompiler.lean`](../LeanEmscripten/Proofs/JsAndCompiler.lean) | **7** | Direct production `Js.minInitChars`/`minLaterChars` validity & injectivity; `Js.shortIdent` identifier validity and **global collision-freedom** (`Js.shortIdent a = Js.shortIdent b → a = b` across all `Nat`); `Js.jsReservedNames` zero duplicates & complete 40-keyword ES6 coverage; `Wasm.shortIdent` validity & **global collision-freedom** (`Wasm.shortIdent a = Wasm.shortIdent b → a = b`); `ResponseFile.escapeResponseChars` universal POSIX double-quote round-trip & `escapeResponseArg` quoting/empty-arg invariants |
| [`LeanEmscripten/Proofs/IssueFixes.lean`](../LeanEmscripten/Proofs/IssueFixes.lean) | **31** | Direct production regression-prevention theorems covering Issues #1–#7, cold-cache `libc-mt`, parallel system-library builds, and `Wasm2Js` |

---

## Running Verification & Axiom Audit

Because all 11 proof modules are imported by [`LeanEmscripten.lean`](../LeanEmscripten.lean), every standard build checks every theorem automatically:

```bash
# 1. Build entire toolchain + kernel-check all 186 theorems
lake build

# 2. Verify zero sorry / native_decide / bv_decide in proof files
rg '\bsorry\b|\badmit\b|native_decide|bv_decide|^axiom ' LeanEmscripten/Proofs.lean LeanEmscripten/Proofs/

# 3. Run #print axioms audit across all 186 public theorems (must show ONLY propext / Classical.choice / Quot.sound)
python3 - << 'EOF'
import glob, re, subprocess
files = ["LeanEmscripten/Proofs.lean"] + sorted(glob.glob("LeanEmscripten/Proofs/*.lean"))
theorems = []
for f in files:
    for line in open(f):
        m = re.match(r"^(?:theorem|lemma)\s+([A-Za-z0-9_.']+)", line)
        if m:
            theorems.append(f"LeanEmscripten.Proofs.{m.group(1)}")
src = "import LeanEmscripten\n" + "\n".join(f"#print axioms {t}" for t in theorems) + "\n"
res = subprocess.run(["lake", "env", "lean", "--stdin"], input=src, text=True, capture_output=True)
assert res.returncode == 0, res.stderr
entries = re.split(r"(?='LeanEmscripten\.Proofs\.)", res.stdout)
entries = [re.sub(r"\s+", " ", e).strip() for e in entries if e.strip()]
allowed = {"propext", "Classical.choice", "Quot.sound"}
bad = []
for e in entries:
    if "does not depend on any axioms" in e:
        continue
    m = re.search(r"depends on axioms: \[(.*)\]", e)
    if not m or not {x.strip() for x in m.group(1).split(",") if x.strip()}.issubset(allowed):
        bad.append(e)
assert len(entries) == len(theorems) and not bad, f"Non-standard axioms found: {bad}"
print(f"OK: {len(theorems)} / {len(theorems)} public theorems verified with standard kernel axioms only.")
EOF
```

---

## Architectural Pushback: Where Lean Proofs Replace Tests — and Where Tests Must Stay

A natural question when porting a compiler toolchain to Lean 4 is: *"Can we replace tests with Lean proofs so the codebase becomes permanently robust and maintainable?"*

The honest engineering answer is **no — proofs and tests are complementary, not interchangeable**. Formalizing the right boundary gives massive long-term leverage (and already caught 7 upstream Emscripten bugs and 2 of our own bugs); formalizing the wrong boundary creates brittle proof maintenance debt without real safety guarantees.

### Tier 1 — High ROI: Proofs Genuinely Beat Unit Tests

These components are pure, self-contained mathematical specifications where a Lean proof eliminates entire bug classes across infinitely many inputs (or exhaustively audits finite tables at compile time):

1. **Binary wire codecs & framing** (`LEB128`, `Base64`, `VLQ`, `LZ4`, Wasm binary parser/encoder, UTF-8 string length prefixing): A single round-trip theorem covers every integer, byte array, and multi-byte UTF-8 string — directly preventing Upstream Bugs #2, #4, #5, and #6.
2. **Collision-free naming & escaping** (`Js.shortIdent`, `Wasm.shortIdent`, `Js.jsReservedNames`, `ResponseFile.escapeResponseChars`): Injectivity over all `Nat` cannot be exhaustively tested, yet takes ~150 lines to prove once and permanently prevents Upstream Bugs #3 and #7.
3. **Algebraic & local IR laws** (peephole rewrites, `legalizeFuncType`, `packLocalDecls`, `remapInstrTypes`, `stripOptSections`, `alignMemory`, `MEMORY64=2` bounds checks): Small, composable invariants directly over production functions that survive refactoring easily and fail `lake build` immediately on regression.
4. **Finite configuration & catalog integrity** (`FeatureMatrix` monotonicity/overrides, all 29 `Ports.allOfficialPorts` HTTPS/SHA-512/DAG-acyclicity, `SystemLibs` ABI mutual exclusion): Compile-time kernel verification replaces fragile runtime assertions — immediately catching missing SHA-512 hashes on `icu` and `libmodplug`.

### Tier 2 — Moderate ROI: Prove Structural Invariants, Test Full End-to-End Semantics

Full-module optimization pipelines (`inlining`, structured CFG `block`/`br_if` → `if-else` conversion, fixed-point duplicate-function merging, `ASYNCIFY` full-CFG rewriting, `CtorEval`, `Wasm2Js`, `Js.Optimizer` / `--closure 1/2`) interact with the entire WebAssembly 2.0/3.0 and ECMAScript operational semantics:

- Mechanizing full CompCert/CakeML-level operational-semantics equivalence for a 30K-LOC Wasm+JS toolchain would add 50K–150K LOC of proof infrastructure and slow every optimization iteration to a crawl.
- **Recommended balance (applied here):** Prove **structural & safety invariants** directly on the production passes (e.g. `dedupTypes` preserves WasmGC modules, `instrStackArity` never misclassifies control-flow opcodes, `trimZeroDataSegments` preserves all non-data sections, `packLocalDecls` preserves exact local lists) AND keep **V8 `WebAssembly.validate` + differential execution tests** to validate whole-program behavior.

### Tier 3 — Do Not Replace With Proofs: Differential & E2E Tests Are Non-Negotiable

Formal proofs in Lean **cannot** replace tests at external trust boundaries, because any proof about an external system only proves properties of your *assumed model* of that system — if the external tool changes, the proof still compiles while production breaks:

1. **External LLVM (`clang`, `wasm-ld`, `llvm-ar`, …):** CLI flags, target triples, relocation encodings, LTO/Wasm-EH/table64 codegen, and LLVM version upgrades.
2. **Upstream Emscripten `src/lib/*.js` & `system/` C/C++ libraries:** 40+ untyped JavaScript runtime libraries containing `#if`/`{{{ ... }}}` macros, dynamic property lookups, and browser/Node environment assumptions.
3. **Target JavaScript & WebAssembly engines (V8 / Node.js / browsers):** `WebAssembly.validate`, `table64`, `SharedArrayBuffer`, `Atomics.wait`, `Worker` pthreads, `WebAssembly.Exception`, JSPI.
4. **OS, filesystem, process, and build-system integration:** `emcmake`, `emconfigure`, `emmake`, file locking, symlinks, Windows `.cmd` wrappers, and standalone zero-`emsdk` distributions.

For Tier 3, our test suites remain essential and permanently complementary to the proof suite:
- Unit tests: `.lake/build/bin/lean-emscripten-test` (588 / 588)
- E2E & strict `env -i` LLVM-only isolation suite: [`scripts/verify_e2e.sh`](../scripts/verify_e2e.sh) (235 / 235)
- Elastic Linear Stack, Local Coloring & Tail-Call E2E suite: [`scripts/verify_elastic_stack.sh`](../scripts/verify_elastic_stack.sh) (32 / 32) + headless Chrome DedicatedWorker/pthread test [`scripts/verify_chrome_worker_elastic.mjs`](../scripts/verify_chrome_worker_elastic.mjs)
- Generic Tier-1 flags & intrinsics E2E suite: [`scripts/verify_tier1_generic.sh`](../scripts/verify_tier1_generic.sh) (14 / 14)
- Official upstream Emscripten 7.0.3 differential parity: [`scripts/verify_upstream_core.sh`](../scripts/verify_upstream_core.sh) (246 / 246)
- Real-world stress test: `FawadHa1der/lean4@qed64-wasm64` + `QED64` (96 / 96 `GATE PASSED`)
- Upstream LLVM temporary CI checks & retirement tracking: [`docs/UPSTREAM_LLVM_WORKAROUNDS.md`](./UPSTREAM_LLVM_WORKAROUNDS.md)

### Maintainability Rule Going Forward

To keep formal verification **low-friction and high-value** over time:
1. **Prove directly over production code, not shadow models.** When a production function uses `partial` or imperative `Id.run` loops (`Wasm.packLocalDecls`, `Js.shortIdent`, `Wasm.shortIdent`, `ResponseFile.escapeResponseArg`), extract a tiny structurally terminating pure kernel (`packLocalStep`, `shortIdentBucket`, `shortIdentDigits`, `escapeResponseChars`) with zero runtime overhead so proofs talk directly to the exact bytes/strings executed in production.
2. **Keep proofs modular by layer** (`LeanEmscripten/Proofs/*.lean`), so editing JS optimization never triggers recompilation of Wasm binary or Ports proofs.
3. **Enforce standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`) — never allow `sorry` or `native_decide` (`Lean.ofReduceBool`) into `LeanEmscripten/Proofs/`.
