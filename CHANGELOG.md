# Changelog

All notable changes to `lean-emscripten` are documented in this file.

## [v1.0.0] - 2026-12-09

First production drop-in release of `lean-emscripten` targeting **Emscripten 7.0.3** compatibility in **100% Pure Lean 4** (with only LLVM retained as the external C/C++/wasm-ld backend).

### Highlights
- **Complete Emscripten 7.0.3 Drop-In Toolchain**: 59 Lean 4 modules (~30.8K LOC), 23 installed POSIX + Windows (`.cmd`) CLI wrappers (`emcc`, `em++`, `emar`, `emcmake`, `emconfigure`, `emmake`, `embuilder`, `file_packager`, `wasm-sourcemap`, `emsymbolizer`, `webidl_binder`, `emrun`, `emprofile`, `empath-split`, `gen_struct_info`, `emcoverage`, etc.), and standalone zero-`emsdk` distribution bundler (`scripts/bundle-dist.sh`).
- **Pure Lean Wasm Optimizer Beats Binaryen `wasm-opt -O3` on Lean 4**:
  - Added [`LeanEmscripten/Wasm/SizePasses.lean`](LeanEmscripten/Wasm/SizePasses.lean) and upgraded [`LeanEmscripten/Wasm/Optimize.lean`](LeanEmscripten/Wasm/Optimize.lean) with `dedupTypes`, `foldImmutableGlobalsAndGc`, `--low-memory-unused` offset folding, zero-local elimination, cross-block single-use local stack forwarding, O(N) structured `block`/`br_if` → `if`/`if-else` conversion (with IEEE-754 float NaN safety), local packing/reordering, size-aware inlining, `elem`-slot-preserving fixed-point duplicate function merging, and globally optimal call+`elem` frequency function reordering.
  - Reduced `FawadHa1der/lean4@qed64-wasm64` `lean.wasm` from `132,739,451` B (132.74 MB) to **`109,380,797` B (109.38 MB)** — **10,477 bytes smaller than upstream Emscripten 7.0.3 + Binaryen `wasm-opt -O3`** (`109,391,274` B), with the `code` section **154,439 bytes smaller**.
- **Pure Lean JS Compiler, AST Optimizer & Companion Engines**: Full ES6+ JS lexer/parser/evaluator running 40/40 upstream `src/lib/*.js`, `--closure 1/2` with externs, Pure Lean Embind `--emit-tsd`, full-CFG + Wasm EH Asyncify & live JSPI, 256-opcode SIMD128/EH/memory64 `Wasm2Js`, deferred-chunk `SPLIT_MODULE`, all 39 system libraries, and all 29 official + contrib ports.
- **Verification**:
  - **36 / 36** machine-checked formal proofs in [`LeanEmscripten/Proofs.lean`](LeanEmscripten/Proofs.lean) (zero `sorry`, zero warnings, standard axioms only)
  - **385 / 385** unit tests (`lean-emscripten-test`)
  - **211 / 211** E2E + strict `env -i` LLVM-only isolation checks (`scripts/verify_e2e.sh`)
  - **246 / 246** official upstream Emscripten 7.0.3 `test/core/` parity tests (`scripts/verify_upstream_core.sh`)
  - **97 / 97 `ok`, 0 `FAIL`, `GATE PASSED`** on `FawadHa1der/lean4@qed64-wasm64` + `QED64` `resident-probe.mjs`
