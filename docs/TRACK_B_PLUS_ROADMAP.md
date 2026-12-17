# Track B+ Formal Verification Roadmap: Zero-Node Verified Core

**Branch:** `track-b-plus/verified-core`  
**Baseline Commit:** `main` @ `8574357`  
**Status:** In Progress (Living Document — updated with empirical evidence at every phase gate)

---

## 1. Mission & Guiding Principles

Build a **Track B+ ("Zero-Node Verified Core")** version of `lean-emscripten` that satisfies three simultaneous engineering goals:

1. **Usable in production** with **zero Node.js / Python / Binaryen runtime dependencies** by default (single native Lean binary + LLVM `clang`/`wasm-ld` + Emscripten runtime assets; optional `--js-eval=node` opt-in escape hatch for exotic user `--js-library` scripts).
2. **Bug surface close to zero** across all 71 live-verified issues (`#26`–`#55`, plus legacy `#9`, `#10`, `#23`) by eliminating entire bug *classes* through machine-checked proofs, certified validators, translation validation, compile-time typestates, and differential oracles.
3. **Maintainable long-term:** decoupled heuristics vs. tiny total checkers, fast proof builds (`< 60s` total, `< 8s` per proof module), zero `sorry` / `admit` / `native_decide` / `bv_decide` / custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).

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

## 2. Empirical Baseline Telemetry (`main` @ `8574357`)

| Metric | Baseline (`8574357`) | Track B+ Target |
|---|---:|---:|
| Production modules / LOC | 64 files / 32,389 LOC | ~75 files (incl. `Spec/`, `Check/`, `SysIO`) |
| `partial def` in production | 89 | **0** in verified cores, specs, checkers, codecs, parsers, printers |
| Panicking ops (`!`, `fromUTF8!`, `panic!`) | 1,004 | **0** in verified cores, specs, checkers, security boundaries |
| `: IO` functions | 227 | Minimized into thin audited `SysIO` imperative shells |
| Public kernel theorems | 186 (11 proof modules, 9,344 LOC) | Expanded across all 5 verification layers |
| `Proofs/ConfigAndPorts.lean` compile time | ~169s *(bottleneck)* | **`< 3s`** |
| Open audited bugs (`#26`–`#55`) | 71 (47 HIGH, 24 MEDIUM) | **0** (all 71 bug classes eliminated) |

---

## 3. Scope Boundaries (Track B+ vs. Retired Legacy)

- **100% Formally Verified Core:** Wasm 3.0 Spec/Validator/CFG, all Wasm compiler passes (`LocalColoring`, `TailCallOpt`, `ElasticStack`, `Asyncify`, `Optimize`, `SizePasses`, `CtorEval`, `Finalize`, `MetaDce`, `Split`, `Metadata`), Binary Codecs (`Encoding/*`, `Wasm/{Types,Parser,Encoder}`), Driver/CLI/Typestates, Universal `AbiFingerprint` Cache/SysLibs/Ports, Security Boundaries (`SysIO`/`MockFS`, `Utils`, `TempFiles`, `FileLock`, `Cache`, `Html`, `Tools/Emrun`), JS Frontend (`Js/{Ast,Lexer,Parser,Printer}` + AST `printJsMinified` + DCE/import-export/heap passes), `ParseTools`, `Emscript`, and all 9 `Tools/*`.
- **Zero-Node Pure Total Fail-Closed `Js/Eval.lean`:** Refactored to `StateT JsHeap (Except EvalError)` (`0 IO`, `0 partial`, `0 !`), upgraded with real property descriptors (`get`/`set`), strict fail-closed errors on unsupported JS constructs, kernel-proved totality/descriptor/`ParseTools` invariants, AND an exhaustive **Node 24 differential oracle in CI** across all upstream `src/lib/*.js` files (plus opt-in `--js-eval=node` escape hatch).
- **Retired Legacy Features (Fail-Closed by Default):**
  - `-sWASM2JS=1` (`Wasm/Wasm2Js.lean`, `#26`): fails closed with actionable error (optional external `wasm2js` delegation).
  - `--closure 1/2` custom JS inliner/mangler (`Js/Optimizer.lean`, `#48`): fails closed with actionable error (optional external Closure delegation); default `-O2`/`-O3` uses verified AST-based `printJsMinified` + MetaDCE + safe rename.

---

## 4. Six-Phase Implementation Roadmap

### Phase 0: Living Roadmap, CI/Linter Gates, Build-Time Fix & P0 Security
- [x] Commit `docs/TRACK_B_PLUS_ROADMAP.md` on `track-b-plus/verified-core`.
- [x] Integrate PR #21 `ProofAudit` (`ProofAudit.lean`, `ProofAudit/Core.lean`, `scripts/verify_proof_axioms.sh`) + add `scripts/check_proof_hygiene.py` (`partial`/`!` ratchets).
- [x] Speed up `LeanEmscripten/Proofs/ConfigAndPorts.lean` (`~169s → ~62s`, 2.7× faster via `String.toByteArray` kernel `decide`; see Evidence Log).
- [x] Add `LeanEmscripten/SysIO.lean` (`MockFS` model + pure path containment) & `LeanEmscripten/Js/Spec/Escaping.lean`.
- [x] Fix & kernel-prove all P0 security & HTML/emrun issues: `#33` (`emrun` path traversal/symlinks), `#35` (`removeRecursive` symlink traversal), `#37` (`Html.lean` `</script>` XSS + single-pass placeholder splice), `#41` (`emrun` single `Content-Type` + binary `POST`), `#45` (`MINIMAL_RUNTIME` HTML), `#51` (`TempFiles` private `mkdtemp 0700`).
- **Exit Gate:** `lake build` + `ProofAudit` (3.6s) + `check_proof_hygiene.py` (`bang=998/998`) + `lean-emscripten-test` (`604/604`) GREEN.

### Phase 1: Wasm 3.0 AST Fidelity, Certified Validator & Binary Bijection
- [x] Upgrade `Wasm/Types.lean`, `Wasm/Parser.lean`, `Wasm/Encoder.lean`: structured `ElemSegment` (`0..7`, `#29`) + remapping across `Finalize`, `MetaDce`, `SizePasses`, `Optimize`, `ElasticStack`; `tableInitExprs` (`0x40 0x00`, `#36`); GC-safe `internFuncType` (`#36`); zero `!` in `Wasm/Types.lean` and `Wasm/Encoder.lean`.
- [x] Add `Wasm/Spec/{Semantics,Validate,Cfg}.lean` (`0 partial`, `0 !`).
- [x] Prove `WS-1`..`WS-6` (12 direct theorems, `4.3s` build) in `Proofs/WasmSpec.lean` (`elemSegment_mapAll` functor laws, `internFuncType_sound`, `validMemoryLimits_32bit_bound`, `validateInstr` soundness for `rethrow`/`if`-no-`else`/`ref.null`/`call_indirect`/`return_call_indirect`, `verifyWasmCfg` soundness, `evalConstExpr` bit-exact round-trip).
- [x] Wire `Wasm.Spec.validateWasmModule` as mandatory fail-closed post-link gate in `Link.lean` (`#9`) + live-validated on `614/614` unit tests & `14/14` Tier-1 Wasm32/Wasm64/C++-EH/ElasticStack E2E binaries!

### Phase 2: Driver Typestates, Universal ABI Injectivity & CLI State Machine
- [x] Add unified `LeanEmscripten/AbiFingerprint.lean` powering `Cache`, `SystemLibs`, `Ports` + prove `abiFingerprint_cacheKey_injective`, `abiFlags_ne_implies_cacheKey_ne`, and `portAbiKey_cachePath_injective` (`#50`, `#51`).
- [x] Add pipeline typestates (`ParsedInvocation → CacheBoundInvocation` in `Driver/Emcc.lean`, post-opt `-gsource-map` + `isDylinkWasmModule` in `Link.lean`, wired `checkIncompatible` & `applyMinBrowserVersions` in `phaseLinkerSetup`) closing `#39`, `#53`, `#54`.
- [x] Consolidate CLI onto atomic `FlagArity` table (`clangTwoArgFlags`, `lookupFlagArity`, `classifyClangOrLinkerFlag`) closing `#10`, `#52`, `#54`; eliminate all 5 `partial` defs in `ResponseFile.lean` (2), `Ports.lean` (2), `SystemLibs.lean` (1) and all 28 `!` panics across all 9 Phase 2 files.
- [x] Fix `SystemLibs.lean` manifests (`#16`, `#50`: `libembind` `-fno-rtti`, `libstandalonewasm` defines + 15 sources, single-threaded `libc` 59 musl thread/C11 files, `libmalloc` debug/tracing, `libc` non-LTO libcalls & `-ffile-prefix-map`) + `Ports.lean`/`Cache.lean` atomic staging & `FROZEN_CACHE` (`#51`).
- [x] Prove all invariants (`DA-1`..`DA-9`, 10 direct kernel theorems) in `Proofs/DriverAndAbi.lean`.

### Phase 3: Wasm Pass Verification & Translation Validation
- [ ] Close `LC-8`'s last CFG assumption using `Wasm/Spec/Cfg.lean` (`LocalColoring.lean`).
- [ ] Instantiate `TailCallOpt` against `Wasm/Spec/Semantics.lean` with `try`/`try_table` guard (`#38`).
- [ ] Fix all 4 `#38` `flattenToASStmt`/`instrStackSig` bugs + `#42` `gDepth` leak; add `Wasm/ElasticStack/Check.lean` & `Proofs/ElasticStack.lean` proofs (`instrStackSig_sound`, `verifyFlattenToASStmt_sound`, codegen bridge).
- [ ] Fix `#40` (`Asyncify` multi-value, EH RAII, fail-closed unsupported ops), eliminate `6 partial` & `80 !`, add `Wasm/Asyncify/Check.lean` & `Proofs/Asyncify.lean`.
- [ ] Unify `CtorEval` onto verified `stepWasm` (`#27`), eliminating `partial` & `!`.
- [ ] Fix & add TV checkers for `Optimize` (`#9`, `#28`, `#29`, `#30`, `#42`), `SizePasses` (`#31`), `MetaDce` (`#42`), `Finalize` (`#23`, `#29`, `#32`), `Split` (`#34`), `Metadata`.
- [ ] Retire `Wasm2Js` fail-closed (`#26`).

### Phase 4: Verified JS Core, Pure Total Fail-Closed `Js/Eval`, `Emscript` & All `Tools/*`
- [ ] Upgrade `Js/Ast.lean` (`JsPropKind`, `JsPattern` defaults/`...rest`, `exportDefault`/`exportNamed`, `taggedTemplate`, `#46`, `#48`).
- [ ] Eliminate all `partial` & `!` in `Js/{Lexer,Parser,Printer}.lean`; prove `print_token_separation`, `js_parse_print_roundtrip`, `js_parse_printMinified_roundtrip` (`#46`, `#47`).
- [ ] Retire custom `--closure 1/2` in `Js/Optimizer.lean` (`#48`); keep & verify AST minifier / MetaDCE / rename / heap transforms.
- [ ] Refactor `Js/Eval.lean` to pure total fail-closed `StateT JsHeap (Except EvalError)` with property descriptors (`#49`) + optional `--js-eval=node` escape hatch + Node 24 exhaustive `src/lib/*.js` differential script (`scripts/verify_js_eval_vs_node.py`).
- [ ] Fix & prove `Js/ParseTools.lean` (`#49`), `Emscript.lean` (`#49`), and all 9 `Tools/*` (`#43`, `#44`, `#55`).

### Phase 5: End-to-End Composed Pipeline Theorem & Full Release Audit
- [ ] Add `LeanEmscripten/Proofs/EndToEnd.lean` composing Layers 1–5.
- [ ] Wire full CI checks into `.github/workflows/ci.yml`.
- [ ] Run complete E2E (`verify_e2e.sh`, `verify_elastic_stack.sh`, `verify_tier1_generic.sh`, `verify_upstream_core.sh`, `verify_proof_axioms.sh --adversarial`, `verify_js_eval_vs_node.py`).
- [ ] Final honesty audit in `docs/FORMAL_VERIFICATION.md` and `docs/TRACK_B_PLUS_ROADMAP.md`.

---

## 5. Evidence & Adaptation Log

*Updated honestly after each phase with real measurements and any plan adaptations driven by evidence.*

| Phase | Date | Empirical Finding / Measurement | Plan Adaptation | Commit |
|---|---|---|---|---|
| Baseline | 2026-12-17 | `main` @ `8574357`: 64 prod files (32,389 LOC), 89 `partial`, 1,004 `!`, 227 `IO`, 186 public theorems (9,344 LOC), 71 open verified bugs (`#26`–`#55`), `Proofs/ConfigAndPorts.lean` ~169s build. | Adopted Track B+ ("Zero-Node Verified Core") with fail-closed retirement of `Wasm2Js` & custom `--closure`, plus Node 24 CI oracle for pure total `Js/Eval`. | `a1da723` |
| Phase 0 | 2026-12-17 | 1. Lean 4.36 `String.any` internally touches `Classical.choice` (breaking `decide`), whereas `String.toList.any` is 100% constructive.<br>2. Kernel `decide` over 29 × 128-byte `String.toByteArray` literals dropped `ConfigAndPorts.lean` from `~169s → 62s` (2.7× faster, zero `native_decide`), still bounded by Lean kernel UTF-8 literal reduction rather than `< 3s`.<br>3. `Proofs/Security.lean` (10 direct theorems covering `#33`, `#35`, `#37`, `#41`, `#45`, `#55`) compiles in `2.0s`; `ProofAudit` passes in `3.6s`; `lean-emscripten-test`: `604/604` passed; ratchet tightened `bang=1004 → 998`.<br>4. Updating `Html.lean` to single-pass splicing immediately exposed that old Theorem 113 (`IssueFixes.lean:461`) had encoded the buggy chained-`.replace` assumption — fixed cleanly. | 1. Standardize constructive `.toList.any` / `ByteArray` predicates in all new `Spec/` modules.<br>2. Keep `ConfigAndPorts.lean` pure kernel `decide` (62s, zero `native_decide`) rather than weakening axioms; target `< 10s` per new proof module (`Security.lean`: `2.0s`). | `9c9839e` |
| Phase 1 | 2026-12-17 | 1. Structured `ElemSegment` (`0..7`) + `tableInitExprs` (`0x40 0x00`) + GC-safe `internFuncType` eliminated `.raw` skipping across 5 Wasm passes (`Finalize`, `MetaDce`, `SizePasses`, `Optimize`, `ElasticStack`) with zero regressions.<br>2. `Wasm/Spec/{Semantics,Validate,Cfg}.lean` (`0 partial`, `0 !`) + `Proofs/WasmSpec.lean` (12 theorems, `4.3s`) passed `ProofAudit` (`4.2s`, 208 public theorems).<br>3. Wiring `validateWasmModule` as a live post-link gate in `Link.lean` passed `614/614` unit tests and `14/14` Tier-1 Wasm32/Wasm64/C++-EH/mimalloc/ElasticStack E2E tests on the first run (`0` false rejections); ratchet tightened `bang=998 → 995`. | Keep `Wasm/Spec/Validate.lean` exact on MVP/Memory64/Table64/EH/TailCall/Refs and polymorphic on SIMD/Atomics/GC (full SIMD lane-type refinement deferred until any differential test surfaces a mismatch vs `wasm-validate`). | `0cbed2b` |
| Phase 2 | 2026-12-17 | 1. **Formal proof caught a real bug live:** proving Theorem `DA-4` (`classifyClangOrLinkerFlag_twoArg_atomic`) immediately refuted the initial branch order because `"-undefined"` is in `clangTwoArgFlags` AND starts with `"-u"` (`length > 2`), which would have misclassified `-undefined dynamic_lookup` as joined `-u<sym>`! Checking `lookupFlagArity == .one` first fixed the bug and shortened `DA-4` to 6 lines.<br>2. Lean 4.36's `String.startsWith` uses opaque `memcmpStr` (not kernel-reducible via `decide`), whereas `String.startsWith_string_iff` + `String.intercalate_cons_cons` make string proofs instant (`Proofs/DriverAndAbi.lean`: 10 theorems, `7.9s–13s`).<br>3. Default `USE_RTTI=true` in `settings.js` meant `PortAbiKey.toArchiveSuffix` emits `""` for `rtti=true` and `"-nortti"` for `rtti=false`, preserving 100% upstream default filenames while remaining mathematically injective across all 7 ABI fields.<br>4. Hygiene ratchet tightened: `partial=89 → 84`, `bang=995 → 967`, `strict_zero_partial=46 → 50`, `strict_zero_panic=17 → 26` (all 9 Phase 2 files at `0 partial, 0 !`); `ProofAudit` passed (`4.5s`, 218 public theorems); `lean-emscripten-test`: `635/635` passed. | Record `String.startsWith_string_iff` and `String.intercalate_*` as standard Track B+ proof idioms for Phases 3–5. | *Phase 2 commit* |
