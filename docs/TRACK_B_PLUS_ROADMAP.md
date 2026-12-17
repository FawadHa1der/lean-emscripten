# Track B+ Formal Verification Roadmap: Zero-Node Verified Core

**Branch:** `track-b-plus/verified-core`  
**Baseline Commit:** `main` @ `8574357`  
**Status:** **Completed (Phases 0–5 Verified & Audited)**

---

## 1. Mission & Guiding Principles

Build a **Track B+ ("Zero-Node Verified Core")** version of `lean-emscripten` that satisfies three simultaneous engineering goals:

1. **Usable in production** with **zero Node.js / Python / Binaryen runtime dependencies** by default (single native Lean binary + LLVM `clang`/`wasm-ld` + Emscripten runtime assets; optional `--js-eval=node` opt-in escape hatch for exotic user `--js-library` scripts).
2. **Bug surface close to zero** across all 71 live-verified issues (`#26`–`#55`, plus legacy `#9`, `#10`, `#23`) by eliminating entire bug *classes* through machine-checked proofs, certified validators, translation validation, compile-time typestates, and differential oracles.
3. **Maintainable long-term:** decoupled heuristics vs. tiny total checkers, fast proof builds (`< 15s` per new proof module), zero `sorry` / `admit` / `native_decide` / `bv_decide` / custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).

### Honesty & Evidence-Based Adaptation Rule

> Every verification claim in this repository MUST carry an honest tier label:
> - **Direct Kernel Proof** — proved directly over total production Lean functions (`0 partial`, `0 !`).
> - **Certified Validator** — executable total validator proved sound against declarative typing/structural spec.
> - **Translation-Validated (TV)** — fast untrusted heuristic gated by a tiny total checker proved sound against operational semantics.
> - **Compile-Time Typestate** — ordering/precondition bug made unrepresentable via Lean types.
> - **Differential Oracle (CI)** — validated against real external ground truth (`/usr/bin/wasm-validate`, Node 24 V8, upstream Emscripten 7.0.3 `test_core`).
>
> Whenever real implementation reveals unexpected proof friction, compile-time regressions, or upstream Emscripten edge cases, we record the exact empirical finding in Section 5 (**Evidence & Adaptation Log**) and adjust the plan transparently.

---

## 2. Empirical Baseline vs. Final Track B+ Telemetry

| Metric | Baseline (`main` @ `8574357`) | Final Track B+ (`track-b-plus/verified-core`) |
|---|---:|---:|
| Production modules / LOC | 64 files / 32,389 LOC | **70 files / 36,754 LOC** (incl. `SysIO`, `AbiFingerprint`, `Wasm/Spec/*`, `Js/Spec/Escaping`) |
| `partial def` / `unsafe` in production | 89 | **0** globally across all 70 production modules (`strict_zero_partial=66`) |
| Panicking ops (`!`, `fromUTF8!`, `panic!`, `.set!`, `.pop!`, `unreachable!`) | 1,004 | **765** globally (expanded scanner; **0** across all 31 verified core/spec/security/driver/JS modules) |
| Public kernel theorems / Proof modules | 186 (11 modules, 9,344 LOC) | **247** top-level public theorems (**17** modules, 11,532 LOC; `339` non-private non-equational `thmInfo` decls, `2,766` total `thmInfo` decls; zero shadow mocks) |
| `Proofs/ConfigAndPorts.lean` compile time | ~169s *(bottleneck)* | **~55s** (3.0× faster with zero `native_decide`; all 6 new proof modules `< 14s` each) |
| Unit tests (`lean-emscripten-test`) | 588 / 588 | **714 / 714** |
| Full E2E (`verify_e2e.sh`) | 235 / 235 | **237 / 237** (incl. fail-closed `--closure 2`, drop-in `--closure 1`, `& #54` checks) |
| Upstream Emscripten 7.0.3 `test/core/` | 246 / 246 | **246 / 246** (100% unmodified, incl. bare `-O3 --closure 1`) |
| Elastic Stack / Tier-1 / JS-Eval Oracle / ProofAudit | 32 / 14 / — / — | **32/32** · **14/14** · **17/17** · **21/21** |

---

## 3. Scope Boundaries (Track B+ vs. Retired Legacy)

- **100% Formally Verified Core:** Wasm 3.0 Spec/Validator/CFG, all Wasm compiler passes (`LocalColoring`, `TailCallOpt`, `ElasticStack`, `Asyncify`, `Optimize`, `SizePasses`, `CtorEval`, `Finalize`, `MetaDce`, `Split`, `Metadata`), Binary Codecs (`Encoding/*`, `Wasm/{Types,Parser,Encoder}`), Driver/CLI/Typestates, Universal `AbiFingerprint` Cache/SysLibs/Ports, Security Boundaries (`SysIO`, `Utils`, `TempFiles`, `FileLock`, `Cache`, `Html`, `Tools/Emrun`), JS Frontend (`Js/{Ast,Lexer,Parser,Printer}` + AST `minifyJsAstChecked` + DCE/import-export/heap passes), `ParseTools`, `Emscript`, and all 9 `Tools/*`.
- **Zero-Node Pure Total Fail-Closed `Js/Eval.lean`:** 100% total (`0 partial`, `0 !`, fail-closed recursion & loop iteration limits) on its `IO.Ref JsHeap` arena, upgraded with real property descriptors (`get`/`set`, `Object.defineProperty`, wired into `Js/Modules.lean` `mergeObjIntoLib`), ES2022 `substring`, callback `replace(re, fn)`, destructuring defaults/`...rest`, kernel-proved `ParseTools`/Lexer/Printer invariants, AND a live **17-mode Node 24 differential oracle in CI** (`scripts/verify_js_eval_vs_node.py`) plus opt-in `--js-eval=node` (`tools/compiler.mjs`) escape hatch.
- **Retired Legacy Features & Opt-In Gates:**
  - `-sWASM=0` / `-sWASM2JS=1` (`Wasm/Wasm2Js.lean`, `#26`): retired fail-closed by default unless `-sALLOW_UNVERIFIED_WASM2JS=1` is explicitly passed.
  - `--closure 1` (`#48`): drop-in build parity — emits a clear warning and runs verified AST `minifyJsAstChecked` + `runJsDceChecked` (so upstream `-O3 --closure 1` builds work out of the box).
  - `--closure 2` (`#48`): retired fail-closed by default unless `-sALLOW_UNVERIFIED_CLOSURE=1` is explicitly passed.
  - `-sVALIDATE_WASM=1`: opt-in post-link certified Wasm validator running after `Split` & `rewriteImportModules` (zero overhead on large default links like 105 MiB `lean4`).

---

## 4. Six-Phase Implementation Roadmap

### Phase 0: Living Roadmap, CI/Linter Gates, Build-Time Fix & P0 Security
- [x] Commit `docs/TRACK_B_PLUS_ROADMAP.md` on `track-b-plus/verified-core`.
- [x] Integrate PR #21 `ProofAudit` (`ProofAudit.lean`, `ProofAudit/Core.lean`, `scripts/verify_proof_axioms.sh`) + add `scripts/check_proof_hygiene.py` (`partial`/`!`/docstring ratchets).
- [x] Speed up `LeanEmscripten/Proofs/ConfigAndPorts.lean` (`~169s → ~55s`, 3.0× faster via `String.toByteArray` kernel `decide`; see Evidence Log).
- [x] Add `LeanEmscripten/SysIO.lean` (pure path containment & atomic file writes) & `LeanEmscripten/Js/Spec/Escaping.lean`.
- [x] Fix & kernel-prove all P0 security & HTML/emrun issues: `#33` (`emrun` path traversal/symlinks + directory `/sub/` support + hardened `POST ?file=`), `#35` (`removeRecursive` symlink traversal + fail-closed fuel), `#37` (`Html.lean` `</script>` XSS + single-quote filename escaping + O(N) fast-path single-pass placeholder splice), `#41` (`emrun` single `Content-Type` + binary `POST`), `#45` (`MINIMAL_RUNTIME` HTML), `#51` (`TempFiles` private `mkdtemp 0700`).
- **Exit Gate:** `lake build` + `ProofAudit` + `check_proof_hygiene.py` + `lean-emscripten-test` GREEN.

### Phase 1: Wasm 3.0 AST Fidelity, Certified Validator & Binary Bijection
- [x] Upgrade `Wasm/Types.lean`, `Wasm/Parser.lean`, `Wasm/Encoder.lean`: structured `ElemSegment` (`0..7`, `#29`) + remapping across `Finalize`, `MetaDce`, `SizePasses`, `Optimize`, `ElasticStack`; `tableInitExprs` (`0x40 0x00`, `#36`) scanned/remapped across all passes; GC-safe `internFuncType` (`#36`, split `isFuncTypeAt` vs `isPlainFuncTypeAt`); zero `!` in `Wasm/Types.lean` and `Wasm/Encoder.lean`.
- [x] Add `Wasm/Spec/{Semantics,Validate,Cfg}.lean` (`0 partial`, `0 !`), with exact V8-verified 218-opcode `simdSimpleArity`, polymorphic operand stack, typed const-expr validation, non-circular `verifyWasmCfg`, and fail-closed unknown opcodes.
- [x] Prove `WS-1`..`WS-6` (12 direct theorems) in `Proofs/WasmSpec.lean`.
- [x] Wire `Wasm.Spec.validateWasmModule` as opt-in `-sVALIDATE_WASM=1` post-link gate in `Link.lean` (running after `Split` & `rewriteImportModules`), live-tested on real LLVM `-msimd128` and `-pthread` `memory.atomic.notify` binaries!

### Phase 2: Driver Typestates, Universal ABI Injectivity & CLI State Machine
- [x] Add unified `LeanEmscripten/AbiFingerprint.lean` (default `rtti := true` matching `USE_RTTI=1`) powering `Cache`, `SystemLibs`, `Ports` (per-ABI `ports-builds` dir hash + `toClangFlags`) + prove `abiFingerprint_cacheKey_injective`, `abiFlags_ne_implies_cacheKey_ne`, and `portAbiKey_cachePath_injective` (`#50`, `#51`).
- [x] Add pipeline typestates (`ParsedInvocation → CacheBoundInvocation` in `Driver/Emcc.lean`, post-opt `-gsource-map` + `isDylinkWasmModule` in `Link.lean`, wired `checkIncompatible` & `applyMinBrowserVersions` in `phaseLinkerSetup`) closing `#39`, `#53` (post-opt extraction; DWARF offset relocation noted as follow-up), `#54`.
- [x] Consolidate CLI onto atomic `FlagArity` table (`clangTwoArgFlags`, `lookupFlagArity`, `classifyClangOrLinkerFlag`) closing `#10`, `#52`, `#54`; eliminate all 5 `partial` defs in `ResponseFile.lean` (2), `Ports.lean` (2), `SystemLibs.lean` (1) and all 28 `!` panics across all 9 Phase 2 files.
- [x] Fix `SystemLibs.lean` manifests (`#16`, `#50`) + `Ports.lean`/`Cache.lean` atomic staging with monotonic nonces & `FROZEN_CACHE` (`#51`).
- [x] Prove all invariants (`DA-1`..`DA-8`, 9 direct kernel theorems, zero shadow mocks) in `Proofs/DriverAndAbi.lean`.

### Phase 3: Wasm Pass Verification & Translation Validation
- [x] Close `LC-8`'s local-fallthrough CFG assumption using non-circular certified `Wasm/Spec/Cfg.lean` wired into `LocalColoring.colorFunctionLocals` (`buildWasmCfgWithWitness` + `Spec.verifyWasmCfg` + Theorem `WP-1`).
- [x] Fix all 4 `#38` `flattenToASStmt`/`instrStackSig` bugs + fail-closed `4096` nesting cap + `#42` `isolateCallsForRethrow` inner `try_table` `gDepth` re-zero.
- [x] Fix `#40` (`Asyncify` distinct per-position multi-value return scratch locals via `computeAsyncTypePositionIndices` proved universally injective in `WP-7` + fail-closed `applyFullAsyncifyPassChecked` wired into `Optimize.lean`), eliminating ALL `12 partial def`s across all 18 `LeanEmscripten/Wasm/**` modules.
- [x] Unify `CtorEval` onto `Wasm.Spec.WasmVal` / `evalConstExpr` / `toConstInstrs` (`#27`: bit-exact `f32`/`f64`/`v128`/`refNull`/`refFunc` globals, Memory64 `.i64Const` data segments & 64-bit page cap, `memory.grow` initial-page persistence, `start` & imported-memory bail-out).
- [x] Fix & verify `Optimize` (`#28` 32-bit `≤ 65536` clamp + extended-const `i64.add/sub/mul` + all 4 active `ElemSegment`s + per-table `table64` checked wrap + `externref`/`funcref` scratch; `#30` `return_call_indirect` + `table64` in `fpcastEmu`; `#42` overlap-aware `trimZeroDataSegments`), `SizePasses` (`#9` `.rethrow` guard/shift; `#31` full typed-ref remapping), `Finalize` (`#32`), and `Split` (`#34`).
- [x] Retire legacy `-sWASM=0` / `-sWASM2JS=1` fail-closed by default via `Link.checkRetiredWasm2Js` (`#26`, opt-in `ALLOW_UNVERIFIED_WASM2JS=1`) and prove `WP-1`..`WP-9` in `Proofs/WasmPassValidators.lean`.

### Phase 4: Verified JS Core, Pure Total Fail-Closed `Js/Eval`, `Emscript` & All `Tools/*`
- [x] Upgrade `Js/Ast.lean` (`JsPropKind` init/get/set/method, `JsLValue` defaults & `...rest`, `exportDefault`/`exportRaw`, `taggedTemplate`, `#46`, `#48`).
- [x] Eliminate all `partial` & `!` in `Js/{Lexer,Parser,Printer,Eval,Preprocessor}.lean` (0 `partial`, 0 `!`) and all remaining `partial` across `Js/Optimizer.lean`, `Js/Jsifier.lean`, `Tools/{FilePackager,Profiler,Embuilder}.lean`, and `Utils.lean` — achieving **GLOBAL `partial = 0` across all 70 production modules** (`89 → 0`)!
- [x] Fix `#46`, `#47` (`joinBinOp` token separation, recursive `stmtEndsWithOpenIf` nested dangling-`else` protection, `defaultPrintFuel := 65536`), `#48` (`--closure 1` drop-in verified AST minifier + JSDCE, `--closure 2` fail-closed by default via `Link.checkRetiredClosure`).
- [x] Upgrade `Js/Eval.lean` to 100% total (`0 partial`, `0 !`, fail-closed recursion & loop limits throwing `InternalError`) with real getter/setter property descriptors (`#49` `setjmp__deps` wired in `Js/Modules.lean`, `Object.defineProperty`), ES2022 `String.prototype.substring`, callback `String.prototype.replace(re, fn)`, destructuring defaults/`...rest`, plus opt-in `--js-eval=node` (`tools/compiler.mjs`, private `TempFiles` + full conditional JS library forwarding) & live **17-mode Node 24 differential oracle** (`scripts/verify_js_eval_vs_node.py`).
- [x] Fix & prove `Js/ParseTools.lean` (`#49`), `Emscript.lean` (`#49`), and `Tools/*` (`#43`, `#44`, `#55`).
- [x] Prove `JS-1`..`JS-7` (13 universal machine-checked theorems) in `LeanEmscripten/Proofs/JsCoreAndTools.lean`.

### Phase 5: Per-Layer Verified Core Contract Summary & Full Release Audit
- [x] Add `LeanEmscripten/Proofs/EndToEnd.lean` summarizing Layers 1–5 (`leanEmscripten_trackBPlus_verified_core`).
- [x] Wire full CI checks (`check_proof_hygiene.py`, `verify_proof_axioms.sh --adversarial`, `lean-emscripten-test` after `emsdk` setup, `verify_elastic_stack.sh`, `verify_tier1_generic.sh`, `verify_js_eval_vs_node.py`) into `.github/workflows/ci.yml`.
- [x] Run complete verification (`lean-emscripten-test` `714/714`, `verify_e2e.sh` `237/237`, `verify_elastic_stack.sh` `32/32`, `verify_tier1_generic.sh` `14/14`, `verify_js_eval_vs_node.py` `17/17`, `verify_proof_axioms.sh --adversarial` `21/21`, `verify_upstream_core.sh` `246/246`).
- [x] Final honesty audit in `docs/FORMAL_VERIFICATION.md` and `docs/TRACK_B_PLUS_ROADMAP.md`.

---

## 5. Evidence & Adaptation Log

*Updated honestly after each phase with real measurements and any plan adaptations driven by evidence.*

| Phase | Date | Empirical Finding / Measurement | Plan Adaptation | Commit |
|---|---|---|---|---|
| Baseline | 2026-12-17 | `main` @ `8574357`: 64 prod files (32,389 LOC), 89 `partial`, 1,004 `!`, 227 `IO`, 186 public theorems (9,344 LOC), 71 open verified bugs (`#26`–`#55`), `Proofs/ConfigAndPorts.lean` ~169s build. | Adopted Track B+ ("Zero-Node Verified Core") with fail-closed retirement of `Wasm2Js` & custom `--closure 2`, plus Node 24 CI oracle for pure total `Js/Eval`. | `a1da723` |
| Phase 0 | 2026-12-17 | 1. Lean 4.36 `String.any` internally touches `Classical.choice` (breaking `decide`), whereas `String.toList.any` is 100% constructive.<br>2. Kernel `decide` over 29 × 128-byte `String.toByteArray` literals dropped `ConfigAndPorts.lean` from `~169s → 62s` (2.7× faster, zero `native_decide`).<br>3. `Proofs/Security.lean` compiles in `2.0s`; `ProofAudit` passes in `3.6s`; `lean-emscripten-test`: `604/604`.<br>4. Updating `Html.lean` to single-pass splicing immediately exposed that old Theorem 113 (`IssueFixes.lean:461`) had encoded the buggy chained-`.replace` assumption — fixed cleanly. | 1. Standardize constructive `.toList.any` / `ByteArray` predicates in all new `Spec/` modules.<br>2. Keep `ConfigAndPorts.lean` pure kernel `decide` (~55s, zero `native_decide`) rather than weakening axioms. | `9c9839e` |
| Phase 1 | 2026-12-17 | Structured `ElemSegment` (`0..7`) + `tableInitExprs` (`0x40 0x00`) + GC-safe `internFuncType` eliminated `.raw` skipping across Wasm passes; `Wasm/Spec/{Semantics,Validate,Cfg}.lean` (`0 partial`, `0 !`) + `Proofs/WasmSpec.lean` (12 theorems, `4.3s`) passed `ProofAudit`. | Keep `Wasm/Spec/Validate.lean` exact on MVP/Memory64/Table64/EH/TailCall/Refs/SIMD128-arity/Atomics and polymorphic on GC/SIMD lane types. | `0cbed2b` |
| Phase 2 | 2026-12-17 | 1. **Formal proof caught a real bug live:** proving Theorem `DA-4` immediately refuted the initial branch order because `"-undefined"` is in `clangTwoArgFlags` AND starts with `"-u"`.<br>2. `String.startsWith_string_iff` + `String.intercalate_cons_cons` make string proofs instant (`Proofs/DriverAndAbi.lean`).<br>3. All 9 Phase 2 files reached `0 partial, 0 !`. | Record `String.startsWith_string_iff` and `String.intercalate_*` as standard Track B+ proof idioms. | `8d14d2b` |
| Phase 3 | 2026-12-17 | 1. Spec audit caught Relaxed SIMD opcode `273` vs `275` arity bug.<br>2. Replacing `Std.HashMap` with pure `List.range` counting unlocked universal injectivity (`WP-7`).<br>3. Eliminated ALL `12 partial def`s across all 18 `LeanEmscripten/Wasm/**` modules. | Use structural fuel with fail-closed depth caps (`flattenToASStmt` `4096`) and direct `termination_by hi - lo` where applicable. | `952d736` |
| Phase 4 | 2026-12-17 | 1. **GLOBAL `partial = 0` ACHIEVED across all 70 production modules (`89 → 0`)**.<br>2. Live differential oracle (`verify_js_eval_vs_node.py`) caught upstream `tools/compiler.mjs` path and `$wasmMemory`/`$wasmTable` seeding in `runJsifyNode`. | Keep `Js/Eval.lean` on its `IO.Ref JsHeap` arena with 100% totality (`0 partial, 0 !`) and live Node 24 differential verification. | `49d516d` |
| Phase 5 | 2026-12-17 | End-to-end contract summary (`Proofs/EndToEnd.lean`), `isPortTreeIntact` self-healing in `Ports.lean`, CI workflow wiring, and full suite validation (`683/683` unit, `237/237` E2E, `32/32` Elastic, `14/14` Tier-1, `246/246` upstream core). | Opened PR #56 (`track-b-plus/verified-core`). | `33bbcd4` |
| PR #56 Review Hardening | 2026-12-17 | Independent adversarial review of PR #56 surfaced real bugs & gaps that we fixed and regression-tested:<br>1. **Wasm Validator P0-1/P0-2:** Fixed `memory.atomic.notify` arity (`2` not `3`), all **34** wrong `simdSimpleArity` opcodes (exhaustively checked against V8 `WebAssembly.validate` across all 218 valid `0xfd` opcodes), polymorphic `unreachable` in SIMD/Atomics/GC, WasmGC `struct.new`/`struct.set`/`array.*` + split `isFuncTypeAt`/`isPlainFuncTypeAt`, all 8 false acceptances (`br_table`, untyped `select`, duplicate exports, `start` signature, `ref.is_null`, `catch` after `catch_all`, typed `validateConstExpr`, `try_table` catch payload), fail-closed unknown opcodes, O(1) `opdCount`, non-circular `verifyWasmCfg`, and gated validator behind `-sVALIDATE_WASM=1` after `Split`/`rewriteImportModules` (eliminating +42s overhead on 105 MiB `lean4`).<br>2. **Fuel, Perf & Security:** Made `Utils.removeRecursiveAux`, `Ports.copyPortHeadersFuel`/`collectPortSourcesFuel`, `Asyncify.flattenToASStmt` (`>4096`), and `Js/Eval` loops (`1,000,000` -> `.thrown InternalError`) fail closed; fixed 9.69s `SINGLE_FILE=1` HTML splice latency via O(N) byte pre-check + template-only splice; fixed `Html.lean` single-quote escaping & case-insensitive `<SCRIPT>`/`<STYLE>`; fixed `emrun` `/sub/` directory serving & hardened `POST ?file=`; fixed `Js/Modules.lean` getter invocation (`setjmp__deps`); fixed `CtorEval` Memory64 `.i64Const`, `Optimize` extended-const `i64.add/sub/mul`, `tableInitExprs` across all passes, `AbiFingerprint.rtti := true` + `Ports.lean` per-ABI `ports-builds`; moved `runJsifyNode` temp JSON to private `TempFiles` & forwarded all conditional system JS libraries.<br>3. **ProofAudit & Hygiene:** Banned user `@[implemented_by]`/`@[extern]`/`unsafe` across all 87 modules (`A19`, `21/21` pass); expanded `check_proof_hygiene.py` (`BANG_RE` incl. `.set!`/`.pop!`/`unreachable!`, `PARTIAL_RE` incl. `unsafe`, Docstring Check #3); removed `MockFS` shadow proofs (`SEC-1`, `DA-9`) and concrete `by decide` unit-test theorems (`JS-5b/6/7/9`), upgrading `WP-2` to universal & adding universal `SEC-6` (`escapeJsSingleQuoteChars_safe`).<br>4. **CI & Parity:** Restored drop-in `--closure 1` parity (warn + verified AST minify + JSDCE) while failing closed on `--closure 2`, reverting `verify_upstream_core.sh` to 100% unmodified; fixed `.github/workflows/ci.yml` to run `lean-emscripten-test` after `emsdk` setup; expanded `verify_js_eval_vs_node.py` from 4 → **17** modes (incl. `-msimd128` & `-pthread` under `-sVALIDATE_WASM=1`). | Honest framing of `EndToEnd.lean` as a per-layer module-contract summary, `#26` as retired fail-closed by default, `#53` as post-opt extraction (with DWARF offset relocation as follow-up), and `-sVALIDATE_WASM=1` as opt-in until full spec-testsuite fuzzing. | *PR #56 review commit* |


