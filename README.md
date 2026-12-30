# lean-emscripten

A complete, production drop-in **Pure Lean 4** replacement for the [Emscripten](https://emscripten.org) toolchain (targeting **Emscripten 7.0.3** compatibility), with **only LLVM** (`clang`, `clang++`, `wasm-ld`, `llvm-ar`, `llvm-ranlib`, `llvm-nm`, `llvm-objcopy`, `llvm-objdump`, `llvm-size`, `llvm-strip`, `llvm-dwarfdump`, `llvm-symbolizer`, `llvm-dwp`, `clang-scan-deps`) retained as the external compiler/linker backend.

- **Zero Python** during compilation, linking, optimization, packaging, port builds, or companion tool execution
- **Zero Binaryen binaries** (`wasm-emscripten-finalize`, `wasm-metadce`, `wasm-opt`, `wasm-ctor-eval`, `wasm-split`, full-CFG + Wasm EH `ASYNCIFY`, `MEMORY64=2` lowering, WasmGC/multi-memory support, and `--stack-check` are all implemented natively in Lean 4; legacy `-sWASM=0`/`wasm2js` is retired fail-closed)
- **Zero Node.js / Closure Compiler / Java build-time dependencies** (`compiler.mjs`, `preprocessor.mjs`, `parseTools.mjs`, `jsifier.mjs`, `acorn-optimizer.mjs`, drop-in `--closure 1` verified AST minifier + JSDCE, and Pure Lean Embind `--emit-tsd` reflection are all implemented natively in Lean 4; unverified `--closure 2` property mangling is retired fail-closed)
- **Zero external Lean dependencies** (pure Lean 4 `v4.36.0` + `Std`)
- **Zero `emsdk` runtime requirement** when bundled with `scripts/bundle-dist.sh` (`<prefix>/share/emscripten` auto-discovery + 23 POSIX and 23 Windows `.cmd` wrappers)
- **Smaller than Binaryen `wasm-opt -O3` on Lean 4 itself**: builds the full `FawadHa1der/lean4@qed64-wasm64` wasm64 runtime to **`109.38 MB`** (`109,380,797` B) vs upstream Emscripten 7.0.3 + Binaryen `wasm-opt -O3` at `109.39 MB` (`109,391,274` B), passing **97 / 97 `GATE PASSED`** (including QED64's resident FileWorker probe)
- **Opt-in browser stack-safety & Tier-1 optimizations**: Local coloring (`-sWASM_LOCAL_COLORING=1`), tail-call promotion & SP hoisting (`-sWASM_TAIL_CALL=1 -sWASM_TAIL_CALL_HOIST_SP=1`), surgical & whole-module Pure-Wasm Pthread-Safe Elastic Linear Stack (`-sELASTIC_STACK=1`, `-sELASTIC_STACK_ONLY=...`), `-sERROR_ON_SIGNATURE_MISMATCH=1`, `-sWASM_NO_INLINE_FUNCS=...`, and `-sMIMALLOC_NEW_THROWS=1` ([`docs/STACK_OPTIMIZATION.md`](docs/STACK_OPTIMIZATION.md) · [Interactive Deep-Dive & Live Simulator](https://fawadha1der.github.io/lean-emscripten/))
- **256 machine-checked formal proofs** across 17 proof modules & **`0 partial def`s** across all 69 production modules ([`docs/FORMAL_VERIFICATION.md`](docs/FORMAL_VERIFICATION.md), [`docs/TRACK_B_PLUS_ROADMAP.md`](docs/TRACK_B_PLUS_ROADMAP.md), [`docs/UPSTREAM_FINDINGS.md`](docs/UPSTREAM_FINDINGS.md) — zero `sorry`, zero warnings, zero user `@[implemented_by]`/`@[extern]`/`unsafe`, standard kernel axioms only)
- **246 / 246 official upstream Emscripten 7.0.3 `test/core/` parity** (201 official `.out` golden matches + 45 live byte-for-byte differential checks against upstream Emscripten 7.0.3)

---

## Getting Started

### Prerequisites

| Requirement | Purpose | Notes |
|---|---|---|
| **Lean 4 (`v4.36.0`)** via [`elan`](https://github.com/leanprover/elan) | Build `lean-emscripten` from source | Version pinned in [`lean-toolchain`](lean-toolchain) |
| **LLVM (`clang`, `wasm-ld`, `llvm-ar`, …)** with WebAssembly target | C/C++ → Wasm object compilation & linking | From system LLVM or an `emsdk` LLVM toolchain (`LLVM_ROOT`) |
| **Emscripten sysroot/JS assets** (`src/`, `system/`, `html/`) | C/C++ standard library sources & JS runtime snippets | Auto-discovered from `<prefix>/share/emscripten`, `$EMSCRIPTEN_ROOT`, or `~/.emsdk/upstream/emscripten` |
| **Node.js** *(optional, runtime only)* | Running compiled `.js`/`.wasm` outputs | Node 18+ for wasm32; **Node 24+** for `MEMORY64=1` with 64-bit tables (`table64`) |

> **Note:** Neither Python, nor Binaryen (`wasm-opt`), nor Node.js, nor Java is needed to **compile or link** with `lean-emscripten`.

---

### Option A: Automated Dev Setup (Ubuntu / Debian)

```bash
git clone https://github.com/FawadHa1der/lean-emscripten.git
cd lean-emscripten
bash scripts/env-setup.sh
source ~/.bashrc
```

### Option B: Build & Install from Source

```bash
git clone https://github.com/FawadHa1der/lean-emscripten.git
cd lean-emscripten

# 1. Build the native Pure Lean 4 binary
lake build

# 2. Install all 23 Emscripten CLI wrappers into ./bin/
bash scripts/install-bins.sh           # POSIX wrappers
bash scripts/install-bins.sh --windows # POSIX + Windows .cmd wrappers

# 3. Put ./bin/ first on PATH (drop-in replacement for upstream emcc/em++/...)
export PATH="$(pwd)/bin:$PATH"
emcc --version
```

### Option C: Create a Standalone Zero-`emsdk` Distribution

To ship a self-contained toolchain directory with **zero `emsdk` / `$HOME` dependencies** (only LLVM on `PATH`):

```bash
bash scripts/bundle-dist.sh ./dist --with-cache
# Optional: specify a custom Emscripten assets source
# bash scripts/bundle-dist.sh ./dist --emscripten-assets /path/to/emscripten --with-cache

# Verify completely isolated execution (no emsdk, no python, no node, no Binaryen):
env -i HOME=/nonexistent PATH="/path/to/llvm/bin:/usr/bin:/bin" \
  ./dist/bin/emcc -O2 hello.c -o hello.js
```

The bundled prefix automatically discovers `<prefix>/share/emscripten` and `<prefix>/cmake` relative to the executable path.

---

## Everyday Usage Examples

### Compile & Run C / C++

```bash
# Optimized C build + drop-in --closure 1 (verified AST minifier + JSDCE)
emcc -O3 --closure 1 hello.c -o hello.js
node hello.js

# C++ with native WebAssembly exceptions
em++ -O2 -fwasm-exceptions app.cpp -o app.js
node app.js

# Size-optimized standalone Wasm reactor or single-file bundle
emcc -Oz -sSINGLE_FILE=1 hello.c -o hello.js
emcc -Oz -sSTANDALONE_WASM=1 --no-entry lib.c -o lib.wasm

# HTML page output (or MINIMAL_RUNTIME=1)
emcc -O2 app.c -o index.html
emcc -O2 -sMINIMAL_RUNTIME=1 app.c -o minimal.html
```

### Advanced WebAssembly Modes

```bash
# Memory64 (native wasm64 — run with Node 24+)
emcc -O3 -m64 -sMEMORY64=1 app.c -o app64.js

# Memory64 lowered to wasm32 (runs on any wasm32 engine)
emcc -O2 -sMEMORY64=2 app.c -o app_lowered.js

# Pthreads + PROXY_TO_PTHREAD
emcc -O2 -pthread -sPTHREAD_POOL_SIZE=4 -sPROXY_TO_PTHREAD=1 mt.c -o mt.js

# Asyncify & JSPI (including with modern/legacy Wasm EH)
emcc -O2 -sASYNCIFY=1 async_app.c -o async_app.js
emcc -O2 -sJSPI=1 jspi_app.c -o jspi_app.js

# Opt-in certified post-link Wasm 3.0 validation
emcc -O2 -sVALIDATE_WASM=1 app.c -o app.js

# Embind + TypeScript declarations (--emit-tsd runs natively in Pure Lean)
em++ -O2 --bind --emit-tsd bindings.d.ts bindings.cpp -o bindings.js

# Official & contrib ports (29 recipes supported; downloads & caches automatically)
emcc -O2 --use-port=zlib --use-port=sqlite3 app.c -o app.js
emcc -O2 --use-port=contrib.lua lua_app.c -o lua_app.js

# Virtual filesystem preloading (Pure Lean file_packager + LZ4)
emcc -O2 app.c --preload-file assets@/assets --lz4 -o app.js

# Source maps, symbol maps, & debugging
emcc -O2 -gsource-map --emit-symbol-map app.c -o app.js
emsymbolizer -s sourcemap app.wasm 0x1234
```

### Build Systems (CMake, Autotools, Make)

```bash
# CMake
emcmake cmake -B build -DCMAKE_BUILD_TYPE=Release
emmake cmake --build build -j

# Autotools / Make
emconfigure ./configure
emmake make -j
```

### Building `FawadHa1der/lean4@qed64-wasm64` with `lean-emscripten`

Point `PATH` (or `LEAN_CC` / CMake toolchain) at `lean-emscripten/bin`:

```bash
export PATH="/path/to/lean-emscripten/bin:$PATH"
# Standard lean4 wasm64-build/build.sh or leanc.sh uses emcc/em++/emar/emcmake directly
```

---

## Configuration & Environment Variables

`lean-emscripten` respects standard Emscripten environment variables and `.emscripten` config files:

| Variable | Description |
|---|---|
| `LLVM_ROOT` | Path to LLVM binary directory (`clang`, `wasm-ld`, `llvm-ar`, …). Auto-detected from `.emscripten`, `$PATH`, or `~/.emsdk/upstream/bin`. |
| `EMSCRIPTEN_ROOT` | Path to Emscripten `src/` and `system/` assets. Auto-discovered from `<prefix>/share/emscripten`, `$EMSCRIPTEN_ROOT`, or `~/.emsdk/upstream/emscripten`. |
| `EM_CACHE` | Directory for compiled system libraries (`libc`, `libc++`, `mimalloc`, …) and built ports. Defaults to `<EMSCRIPTEN_ROOT>/cache` or a writable cache dir. |
| `EM_CONFIG` | Path to a custom `.emscripten` config file (or inline config). |
| `EMCC_LOCAL_PORTS` | Comma-separated `name=path` overrides for local port source directories. |
| `EMPROFILE` | Set to `1` (JSON trace for `emprofile`) or `2` (live stderr phase timing). |

Inspect your resolved configuration anytime with:

```bash
emcc --check
em-config LLVM_ROOT
emcc --show-ports
```

### Troubleshooting

- **`invalid table elements limits flags` in Node.js**: When running `MEMORY64=1` modules using 64-bit indirect function tables (`table64`), run with **Node 24+** (Node 22 validates `memory64` linear memories but predates `table64`).
- **Stale system library cache**: If you switch LLVM versions or flags, pass a fresh `EM_CACHE=/tmp/emcache` or run `emcc --clear-cache`.
- **Inspecting the exact LLVM invocations**: Run `emcc -### ...` (dry run) or `emcc -v ...` to print the exact `clang` and `wasm-ld` commands.

---

## All 23 Installed CLI Tools

| Category | Tools |
|---|---|
| **Compilers & Linker** | `emcc`, `em++` |
| **LLVM Binutils Wrappers** | `emar`, `emranlib`, `emnm`, `emdwp`, `emstrip`, `emsize`, `emscan-deps` |
| **Build System Wrappers** | `emconfigure`, `emmake`, `emcmake`, `embuilder`, `em-config` |
| **Packaging, Debug & Analysis** | `file_packager`, `wasm-sourcemap`, `emsymbolizer` (`dwarf`/`sourcemap`/`names`/`symbolmap`), `webidl_binder`, `emrun`, `emprofile`, `empath-split`, `gen_struct_info`, `emcoverage` |

---

## Architecture

**69 production Lean 4 modules** (`35.5K` LOC, **`0 partial def`s**) + **17 proof modules** (`11.9K` LOC, **256 top-level public theorems**) organized in clean layers:

| Layer | Modules | Responsibilities |
|---|---|---|
| **Core, Security & Encodings** | `Version`, `Utils`, `SysIO`, `AbiFingerprint`, `Diagnostics`, `ResponseFile`, `FileLock`, `TempFiles`, `Config`, `Process`, `Encoding/{Leb128,Base64,Vlq,Hash,Lz4}` | LEB128, Base64, Base64-VLQ, SHA-1/256/512, MiniLZ4, `@file` response files, canonical path containment & atomic staging, unified ABI cache fingerprinting (`Cache` & `Ports`), native `IO.FS.Handle.lock`, standalone zero-emsdk `<prefix>/share/emscripten` auto-discovery, POSIX & Windows `.exe`/`.cmd` path resolution |
| **Settings & CLI** | `Settings`, `FeatureMatrix`, `Cmdline` | All 227 public + 76 internal + 85 legacy settings (`EMSCRIPTEN_VERSION=7.0.3`, `ABORTING_MALLOC=0` under `ALLOW_MEMORY_GROWTH=1`), browser/Node minimum version feature matrix, atomic `FlagArity` GCC/Clang/Emscripten CLI parser |
| **Pure Lean Wasm Engine & Spec** | `Wasm/{Types,Parser,Encoder,Metadata,Finalize,MetaDce,SizePasses,Optimize,Asyncify,CtorEval,LocalColoring,TailCallOpt,ElasticStack,Split}`, `Wasm/Spec/{Semantics,Validate,Cfg}` | Full Wasm 3.0 binary decoder/encoder (MVP, bulk-memory, SIMD128, legacy & modern `exnref` `try_table` EH, threads, memory64, table64, multi-memory, WasmGC `rec`/`sub`/`struct`/`array`/typed refs, structured `ElemSegment` `0..7`, `tableInitExprs`, custom/name/dylink.0 sections), opt-in certified post-link validator (`-sVALIDATE_WASM=1`) & non-circular CFG verifier, metadata extraction, i64 legalization, `dynCall_*`, `--stack-check`, MetaDCE, full Pure Lean `wasm-opt`, full-CFG + Wasm EH Asyncify & live JSPI, loop-capable `CtorEval` + Embind `--emit-tsd` reflection, deferred-chunk `SPLIT_MODULE`, and browser stack-safety passes (legacy `-sWASM=0`/`wasm2js` is retired fail-closed) |
| **Pure Lean JS Compiler & Optimizer** | `Js/{Ast,Lexer,Parser,Printer,Manipulation,Eval,Preprocessor,ParseTools,Modules,Jsifier,Optimizer}`, `Js/Spec/Escaping`, `Html` | ES6+ JS lexer/parser/AST/total fail-closed evaluator (`0 partial`, `0 !`) executing 40/40 upstream `src/lib/*.js` libraries (verified differentially against Node 24 via `verify_js_eval_vs_node.py` + opt-in `--js-eval=node`), `#if`/`#include`/`{{{ ... }}}` macro engine, full `parseTools` + wasm64 `SIZE_TYPE`/`LONG_TYPE`/`POINTER_TYPE`, `makeDynCall`, formal-param-preserving `__proxy`, verified Pure Lean JS AST optimizer + JSDCE & drop-in `--closure 1` AST minification (custom `--closure 2` mangler is retired fail-closed), `MODULARIZE=1`/`instance`, HTML & `MINIMAL_RUNTIME=1` emitter |
| **Compiler, Linker & Sysroot** | `Cache`, `SystemLibs`, `Ports`, `Compile`, `Building`, `Emscript`, `Link`, `Driver/Emcc` | All 39 system libraries (`WASMFS`, `WASM_WORKERS`, `libc-mt`, `mimalloc`, `libfetch`, `libGL`, ASan/UBSan, `libembind`), all **29 official + contrib Emscripten 7.0.3 port recipes**, 1,700+ `native_sigs.py` signatures parsed natively, `EMSCRIPTEN_KEEPALIVE` promotion, typestate-checked 10-phase link pipeline, self-contained CMake platform module, `EMPROFILE=1/2` |
| **23 Companion CLI Tools** | `Tools/{Binutils,BuildWrappers,Embuilder,FilePackager,WasmSourceMap,EmSymbolizer,WebIdlBinder,Emrun,Profiler}`, `Main` | All 23 Emscripten CLI tools including `Std.Http.Server`-based `emrun` and real LLVM-probe `gen_struct_info` |
| **Formal Proofs & Audit** | `Proofs`, `Proofs/{Encodings,WasmBinary,WasmPasses,LocalColoring,TailCallOpt,ElasticStack,Tier1Generic,ConfigAndPorts,JsAndCompiler,IssueFixes,Security,WasmSpec,DriverAndAbi,WasmPassValidators,JsCoreAndTools,EndToEnd}`, `ProofAudit` | **256 kernel-checked top-level public theorems** across 17 modules (zero `sorry`, zero warnings, zero user `@[implemented_by]`/`@[extern]`/`unsafe`, standard axioms only — see [`docs/FORMAL_VERIFICATION.md`](docs/FORMAL_VERIFICATION.md), [`docs/TRACK_B_PLUS_ROADMAP.md`](docs/TRACK_B_PLUS_ROADMAP.md), [`docs/STACK_OPTIMIZATION.md`](docs/STACK_OPTIMIZATION.md), & [`docs/UPSTREAM_FINDINGS.md`](docs/UPSTREAM_FINDINGS.md)) |

---

## Real-World Workload Parity (`lean4` wasm64 & `QED64`)

As an end-to-end stress benchmark, `lean-emscripten` builds a 104+ MiB multi-threaded C++20/Wasm64 runtime (`FawadHa1der/lean4@qed64-wasm64`, Lean v4.36.0 — `MEMORY64=1`, `-pthread`, `-sPTHREAD_POOL_SIZE=24`, `-sPROXY_TO_PTHREAD=1`, `-sALLOW_MEMORY_GROWTH=1`, `-fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1`, `--emit-symbol-map`, mimalloc, NODEFS) and passes the full release gate:

| Check / Metric | `lean-emscripten` (Pure Lean 4 + LLVM) | Upstream Emscripten 7.0.3 + Binaryen `wasm-opt -O3` | Delta |
|---|---|---|---|
| **`lean.wasm` total size** | **`109,380,797` B (109.38 MB)** (`109.21 MB` with Tier-1 flags) | `109,391,274` B (109.39 MB) | **-10,477 B (smaller!)** |
| **`lean.wasm` `code` section** | **`95,967,080` B** (`95.83 MB` with Tier-1 flags) | `96,121,519` B | **-154,439 B (smaller!)** |
| **`lean.wasm` `element` section** | **`486,760` B** | `486,406` B | +354 B |
| **`lean.js` glue** | `155,909` B | `121,072` B | Unminified glue |
| **`lean.js.symbols`** | `20,144,283` B | `18,661,359` B | Full symbol map |
| **Node 24 V8 `WebAssembly.validate`** | **`true` (~489 ms)** | `true` | Exact parity |
| **`check-link.py` + `runtime-contract.mjs`** | **PASS** (0 undefined, 0 stubs, all 18 `lean_apply_*` distinct) | PASS | Exact parity |
| **Full release gate + resident FileWorker** | **`GATE PASSED`** (`init.snap` bit-exact across baseline, Tier-1, & Elastic Stack) | PASS | Exact parity |

For browser stack-budget and surgical Elastic Linear Stack benchmarks on this workload, see [`docs/STACK_OPTIMIZATION.md`](docs/STACK_OPTIMIZATION.md).

---

## Verification

### 1. Formal Proofs, Axiom Audit & Hygiene Ratchet (256 theorems, `0 partial`, zero `sorry`)

```bash
lake build                                        # Builds binary + checks all 256 theorems + compile-time ProofAudit
python3 scripts/check_proof_hygiene.py            # Enforces 0 partial defs, panic ratchet, & docstring hygiene
bash scripts/verify_proof_axioms.sh --adversarial # Fresh kernel axiom + @[implemented_by] audit + adversarial self-tests
```

All 17 proof modules are imported directly by [`LeanEmscripten.lean`](LeanEmscripten.lean) and audited by [`ProofAudit`](ProofAudit.lean), so every `lake build` kernel-checks all 256 public theorems automatically. See [`docs/FORMAL_VERIFICATION.md`](docs/FORMAL_VERIFICATION.md) for the complete theorem catalog and architectural pushback on proofs vs tests, and [`docs/UPSTREAM_FINDINGS.md`](docs/UPSTREAM_FINDINGS.md) for the 7 upstream Emscripten 7.0.3 bugs uncovered during formalization.

### 2. Unit Test Suite & Differential JS-Eval Oracle

```bash
lake build lean-emscripten-test && lake exe lean-emscripten-test  # 741 unit, live V8 & regression checks
python3 scripts/verify_js_eval_vs_node.py                         # 19 checks: 17 live --js-eval=lean vs Node 24 modes + fail-closed checks
```

### 3. Exhaustive E2E & Strict LLVM-Only Isolation Suite (228 / 228 passed, 0 failed)

```bash
bash scripts/verify_e2e.sh
```

Verifies all 12 areas end-to-end: differential C/C++ stdout parity across `-O0..-Oz`, static archives, C++ exceptions & `setjmp`/`longjmp`, JS interop, output formats (`.mjs`, `MODULARIZE`, `.html`, `MINIMAL_RUNTIME`, `STANDALONE_WASM`, `SINGLE_FILE`), memory/ABI modes (`MEMORY64=1/2`, `WASM_BIGINT=0`, `EVAL_CTORS`, `SAFE_HEAP`), `file_packager` (`--lz4`), dynamic linking (`MAIN_MODULE`+`SIDE_MODULE`), `ASYNCIFY`/`JSPI`, fail-closed checks on retired `-sWASM=0` and `--closure 2`, drop-in `--closure 1` verified AST minification + JSDCE, live `pthreads` & `WASM_WORKERS`, Embind + `--emit-tsd`, SIMD, ASan/UBSan, all 23 companion CLI tools, **strict `env -i` LLVM-only isolation checks**, all 29 port recipes, standalone zero-`emsdk` distribution bundling, and Issues #1–#7 regressions (including headless Chromium).

### 4. Elastic Linear Stack, Local Coloring, Tail-Call & Generic Tier-1 E2E Suites (50 / 50 passed)

```bash
bash scripts/verify_elastic_stack.sh   # 36 / 36 (Wasm32/64, pthreads, Legacy & Exnref EH, trap recovery, EVAL_CTORS, O(1) tail calls, -O2 ONLY/EXCLUDE)
bash scripts/verify_tier1_generic.sh   # 14 / 14 (ERROR_ON_SIGNATURE_MISMATCH, WASM_NO_INLINE_FUNCS, Elastic intrinsics, MIMALLOC_NEW_THROWS)
```

### 5. Official Upstream Emscripten 7.0.3 `test/core/` Parity Suite (246 / 246 passed, 0 failed)

```bash
bash scripts/verify_upstream_core.sh
```

Compiles and executes **246 official upstream Emscripten 7.0.3 C/C++ tests** from `test/core/` and `test/core/pthread/` in parallel (201 verified against official upstream `.out` golden files + 45 live byte-for-byte differential checks vs upstream Emscripten 7.0.3).
