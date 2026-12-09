# lean-emscripten

A complete, production drop-in **Pure Lean 4** replacement for the [Emscripten](https://emscripten.org) toolchain (targeting Emscripten 7.0.3 compatibility), with **only LLVM** (`clang`, `clang++`, `wasm-ld`, `llvm-ar`, `llvm-ranlib`, `llvm-nm`, `llvm-objcopy`, `llvm-objdump`, `llvm-size`, `llvm-strip`, `llvm-dwarfdump`, `llvm-symbolizer`, `llvm-dwp`, `clang-scan-deps`) retained as the external compiler/linker backend.

- **Zero Python** during compilation, linking, optimization, packaging, port builds, or companion tool execution
- **Zero Binaryen binaries** (`wasm-emscripten-finalize`, `wasm-metadce`, `wasm-opt`, `wasm-ctor-eval`, `wasm2js`, `wasm-split`, full-CFG + Wasm EH `ASYNCIFY`, `MEMORY64=2` lowering, WasmGC/multi-memory support, and `--stack-check` are all implemented natively in Lean 4)
- **Zero Node.js / Closure Compiler / Java build-time dependencies** (`compiler.mjs`, `preprocessor.mjs`, `parseTools.mjs`, `jsifier.mjs`, `acorn-optimizer.mjs`, `--closure 1/2` with externs, and Pure Lean Embind `--emit-tsd` reflection are all implemented natively in Lean 4)
- **Zero external Lean dependencies** (pure Lean 4 `v4.36.0` + `Std`)
- **Zero `emsdk` runtime requirement** when bundled with `scripts/bundle-dist.sh` (`<prefix>/share/emscripten` auto-discovery + 23 POSIX and 23 Windows `.cmd` wrappers)
- **30 machine-checked formal proofs** in [LeanEmscripten/Proofs.lean](LeanEmscripten/Proofs.lean) with **zero `sorry`**, **zero warnings**, and standard kernel axioms only
- **246 / 246 official upstream Emscripten 7.0.3 `test/core/` parity** (201 official `.out` golden matches + 45 live byte-for-byte differential checks vs upstream Emscripten 7.0.3)
- **Live `FawadHa1der/lean4@qed64-wasm64` + `QED64` 96 / 96 `GATE PASSED`** — builds the full Lean 4.36.0 wasm64 runtime (`lean.js`, `lean.wasm`, `lean.js.symbols`) end-to-end from source and passes `check-link.py`, `runtime-contract.mjs`, `gate.mjs`, and `QED64` `resident-probe.mjs`

---

## Architecture

**58 Lean 4 modules** (28,052 LOC in `LeanEmscripten/`, 29,153 LOC total with root & tests) organized in layers:

| Layer | Modules | Responsibilities |
|---|---|---|
| **Core & Encodings** | `Version`, `Utils`, `Diagnostics`, `ResponseFile`, `FileLock`, `TempFiles`, `Config`, `Process`, `Encoding/{Leb128,Base64,Vlq,Hash,Lz4}` | LEB128, Base64, Base64-VLQ, SHA-1/256/512, MiniLZ4, `@file` response files, native `IO.FS.Handle.lock`, standalone zero-emsdk `<prefix>/share/emscripten` auto-discovery, POSIX & Windows `.exe`/`.cmd` path resolution |
| **Settings & CLI** | `Settings`, `FeatureMatrix`, `Cmdline` | All 227 public + 76 internal + 85 legacy settings (`EMSCRIPTEN_VERSION=7.0.3`, `ABORTING_MALLOC=0` under `ALLOW_MEMORY_GROWTH=1`), browser/Node minimum version feature matrix, complete GCC/Clang/Emscripten CLI parser (`-flto=thin`/`full`, `-msimd128`/`-msse*`, `-fsanitize=address`/`undefined`, `--closure 1/2`, `--closure-externs`, `--closure-args=--externs=...`, `--emit-tsd`/`--embind-emit-tsd`, `-###`, `--js-transform`, `--emit-minification-map`) |
| **Pure Lean Wasm Engine** | `Wasm/{Types,Parser,Encoder,Metadata,Finalize,MetaDce,Optimize,Asyncify,CtorEval,Wasm2Js,Split}` | Full Wasm binary decoder/encoder (MVP, bulk-memory, SIMD128, legacy & modern `exnref` `try_table` EH, threads, memory64, table64, multi-memory, WasmGC `rec`/`sub`/`struct`/`array`/typed refs, custom/name/dylink.0 sections), metadata extraction (`em_asm`, `em_js`, `em_lib_deps`, `em_embind`), i64 legalization, `dynCall_*`, `--stack-check` (`__set_stack_limits`), MetaDCE, deep optimizer (`simplifyLocals`, `mergeDuplicateFunctions`, `inlineSmallFunctions`, `gcDeadFunctions`, full i32/i64 constant folding & algebraic peepholes, unused local elimination, zero-data trimming, full load+store `SAFE_HEAP`, `fpcast-emu` thunks/adapters, SIMD/Atomic `MEMORY64=2` lowering, debug/DWARF stripping, import/export minification), **full-CFG + Wasm EH Pure Lean Asyncify** (`try_table`/`exnref` + legacy `try/catch/rethrow` hoisting across `emscripten_sleep`) & live **JSPI** (`-sJSPI=1` / `-sASYNCIFY=2`), full-CFG loop-capable `CtorEval` + **Pure Lean Embind `--emit-tsd` reflection engine**, full-featured `Wasm2Js` (256-opcode scalarized SIMD128 `v128`, modern & legacy Wasm EH, `MEMORY64=1` BigInt pointers, passive data, tail calls), live deferred-chunk `SPLIT_MODULE` / `empath-split` |
| **Pure Lean JS Compiler & Optimizer** | `Js/{Ast,Lexer,Parser,Printer,Manipulation,Eval,Preprocessor,ParseTools,Modules,Jsifier,Optimizer}`, `Html` | ES6+ JS lexer/parser/AST/evaluator executing 40/40 upstream `src/lib/*.js` libraries, `#if`/`#include`/`{{{ ... }}}` multi-statement macro engine, full `parseTools` + `SIZE_TYPE`/`LONG_TYPE`/`POINTER_TYPE` wasm64 parity, `makeDynCall` (`MEMORY64`/JSPI), exact formal-param-preserving `__proxy` wrappers, pre-order `__postset`, template `${...}` implicit dep scanning, full **Pure Lean JS AST optimizer & `--closure 1/2` pipeline** (externs parsing from built-in `src/closure-externs/closure-externs.js` + user `--externs`, small-helper inlining, safe `--closure 2` internal property mangling, constant folding, dead-branch & unreachable post-return pruning, capture-avoiding local alpha-renaming, iterative JSDCE/MetaDCE achieving ~79.7% JS shrinkage), `safeHeap`/`asanify`/`littleEndianHeap`, lexer-span import/export renamer, `src/modularize.js` (`MODULARIZE=1` & `MODULARIZE=instance`), HTML & `MINIMAL_RUNTIME=1` shell emitter |
| **Compiler, Linker & Sysroot** | `Cache`, `SystemLibs`, `Ports`, `Compile`, `Building`, `Emscript`, `Link`, `Driver/Emcc` | All 39 system libraries (incl. `WASMFS`, `WASM_WORKERS` `libc-ww` & `libc-mt` with `-D__EMSCRIPTEN_SHARED_MEMORY__=1`, `libfetch`, `libGL`, `ASan`/`UBSan` runtime libs, `emmalloc`/`dlmalloc`, `libembind`) built on-demand via LLVM `clang`/`llvm-ar`, all **29 official + contrib Emscripten 7.0.3 port recipes** (all 29 with archive URLs, SHA-512 hashes, option/format variant wiring, and transitive deps, plus `EMCC_LOCAL_PORTS`), all 1,700+ `tools/native_sigs.py` signatures parsed in Pure Lean, `EMSCRIPTEN_KEEPALIVE` (`unexpected_exports`) promotion, `wasm-ld` invocation, 10-phase link pipeline, self-contained `cmake/Modules/Platform/Emscripten.cmake`, live `EMPROFILE=1/2` profiling |
| **23 Companion CLI Tools** | `Tools/{Binutils,BuildWrappers,Embuilder,FilePackager,WasmSourceMap,EmSymbolizer,WebIdlBinder,Emrun,Profiler}`, `Main` | `emcc`, `em++`, `emar`, `emranlib`, `emnm`, `emdwp`, `emstrip`, `emsize`, `em-config`, `emscan-deps`, `emconfigure`, `emmake`, `emcmake`, `embuilder`, `file_packager`, `wasm-sourcemap`, `emsymbolizer` (4 modes: `dwarf`, `sourcemap`, `names`, `symbolmap`), `webidl_binder`, `emrun` (built on Lean 4.36 `Std.Http.Server`), `emprofile`, `empath-split`, `gen_struct_info` (real LLVM + Pure Lean Wasm `.rodata` probe extractor), `emcoverage` |
| **Formal Proofs** | `Proofs` | **30 kernel-checked theorems** (zero `sorry`, zero warnings, standard axioms only) covering ULEB128/SLEB128, Base64-VLQ, `alignMemory`, Wasm custom section framing & binary header/tag bijections (`SecType`, `ExternKind`, `ValType`), RFC 4648 Base64, LZ4 compression/decompression, Wasm zero-data trimming, Wasm `i32` constant-folding / local / algebraic peepholes & duplicate function merging, Asyncify state machine & arbitrary N-frame unwind/rewind restoration, JS minifier alphabet, JS AST constant-folding & dead-branch/post-return soundness, `MEMORY64=2` 4GB bounds check, and MetaDCE root preservation & monotonicity |

---

## Quick Start

### 1. Environment Setup (repeatable on fresh VMs)

```bash
bash scripts/env-setup.sh
source ~/.bashrc
```

### 2. Build & Install All 23 CLI Tools (POSIX + optional Windows `.cmd`)

```bash
lake build
bash scripts/install-bins.sh           # POSIX wrappers in ./bin/
bash scripts/install-bins.sh --windows # POSIX + Windows .cmd wrappers in ./bin/
```

### 3. Bundle a Standalone Zero-`emsdk` Distribution

```bash
bash scripts/bundle-dist.sh ./dist --with-cache
# Runs with ZERO emsdk / EMSCRIPTEN_ROOT / HOME dependencies (only LLVM on PATH):
env -i HOME=/nonexistent PATH="/path/to/llvm/bin:/usr/bin:/bin" ./dist/bin/emcc -O2 hello.c -o hello.js
```

### 4. Compile & Run C/C++ to WebAssembly

```bash
./bin/emcc -O3 --closure 1 hello.c -o hello.js
node hello.js

./bin/em++ -O2 -fwasm-exceptions app.cpp -o app.js
node app.js
```

---

## Lean 4 (`FawadHa1der/lean4@qed64-wasm64`) & `QED64` Equivalence

`lean-emscripten` builds the entire `FawadHa1der/lean4@qed64-wasm64` (Lean v4.36.0) wasm64 runtime directly from source (`MEMORY64=1`, `-pthread`, `-sPTHREAD_POOL_SIZE=24`, `-sPROXY_TO_PTHREAD=1`, `-sALLOW_MEMORY_GROWTH=1`, `-fexceptions`, `--emit-symbol-map`, mimalloc, NODEFS) and passes the complete `lean4` + `QED64` verification gate:

| Check / Metric | `lean-emscripten` (Pure Lean 4 + LLVM) | Official `lean-v4.36.0-8143729` (Emscripten 7.0.3 + Binaryen) |
|---|---|---|
| **`lean.js` size** | 153,984 B | 117,883 B |
| **`lean.wasm` size** | 132,739,451 B | 109,425,315 B (with Binaryen `wasm-opt -O3`) |
| **`lean.js.symbols`** | 26,073,577 B (full symbol map, exported fns preserved) | 26 MB |
| **Full link wall-clock time (2 vCPU)** | **3m 00s** | >10m (Binaryen `wasm-opt -O3` overhead) |
| **`check-link.py` + `runtime-contract.mjs`** | **PASS** | PASS |
| **Full `gate.mjs` + `QED64` `resident-probe.mjs`** | **96 / 96 `ok`, 0 `FAIL`, `GATE PASSED`** (`5 diagnostics, 37 frames, 0 non-frame stdout bytes, 7225 ms; header exact #[Init]`, `G7 no lookup in any run missed a lean_* name`) | PASS |

---

## Verification

### 1. Formal Proofs (30 / 30 theorems, zero `sorry`, zero warnings, standard axioms only)

```bash
lake build LeanEmscripten.Proofs
```

### 2. Unit Test Suite (344 / 344 passed, 0 failed)

```bash
lake build lean-emscripten-test && lake exe lean-emscripten-test
```

### 3. Exhaustive E2E & Strict LLVM-Only Isolation Suite (211 / 211 passed, 0 failed)

```bash
bash scripts/verify_e2e.sh
```

`scripts/verify_e2e.sh` verifies all 11 areas end-to-end:
1. C (`-O0`, `-O1`, `-O2`, `-O3`, `-Os`, `-Oz`) and C++ (`-O0`, `-O2`) differential byte-for-byte stdout parity against upstream Emscripten 7.0.3 + `wasm-validate`
2. Multi-file compilation and static archives (`emcc -c`, `emar`, `emranlib`, `emnm`, `emsize`, `emstrip`)
3. C++ exceptions (`-fwasm-exceptions` and `-fexceptions`) and `setjmp`/`longjmp` (`emscripten` and `wasm`)
4. JS interop (`EM_JS`, `EM_ASM_INT`, `ccall`/`cwrap`, `--js-library`, `--pre-js`/`--post-js`/`--extern-pre-js`/`--extern-post-js`)
5. All output formats (`.mjs` ES6 module, `MODULARIZE=instance`, `.html` traditional + `--shell-file` + live `MINIMAL_RUNTIME=1`, `STANDALONE_WASM` reactor, `SINGLE_FILE=1`)
6. Memory & ABI modes (`ALLOW_MEMORY_GROWTH`, `INITIAL_MEMORY=32MB`, `MEMORY64=1`, `MEMORY64=2` real wasm32 lowering, `WASM_BIGINT=0`, `EVAL_CTORS=1`, `SAFE_HEAP=1` including live null-pointer trap)
7. Pure Lean `file_packager` (`--preload-file`, `--embed-file`, `--lz4`)
8. Dynamic linking (`SIDE_MODULE=1` `dylink.0` + live `MAIN_MODULE`+`SIDE_MODULE` `dlopen`/`dlsym`), `ASYNCIFY=1`, rich `WASM=0` (`Wasm2Js`), live `pthreads`, `Embind`, `fpcast-emu`, `--emit-minification-map`, `-flto=thin`/`full`, SIMD (`-msimd128 -msse2`), and `EMCC_LOCAL_PORTS`
9. Debug & all 23 companion CLI tools (`-gsource-map`, `-gseparate-dwarf`, `--emit-symbol-map`, `--emit-tsd`, 4-mode `emsymbolizer`, `em-config`, `emconfigure`+`emmake`, `emcmake`+`emmake`, `embuilder`, `webidl_binder`, live `emrun` HTTP server, `emprofile`, `empath-split`, real LLVM-probe `gen_struct_info`, `@args.rsp`, `-E`, `-S`, `-###`, `--check`, `--show-ports`, `--cflags`, `--js-transform`)
10. **Strict LLVM-Only Isolation (32 / 32 checks)**: runs `emcc`, `em++`, `file_packager`, `webidl_binder`, `emsymbolizer`, `gen_struct_info`, `empath-split`, and `emcoverage` inside a clean `env -i` sandbox whose `PATH` contains **only** LLVM binaries + minimal POSIX utilities (zero `python`, zero `node`, zero Binaryen)
11. **Production Drop-In Parity (Phases P1–P6 & G1–G7)**:
    - Full-CFG Asyncify torture (`-O0`/`-O2`/`-O3`), live JSPI (`-sJSPI=1`), **Asyncify + modern `exnref` `try_table` & legacy `try/catch` Wasm EH**
    - Deep Wasm optimizer (`-O0 -> -Oz`: `23,408 B -> 16,116 B`), loop-based `CtorEval`, `MEMORY64=2` + SIMD, **`Wasm2Js` + SIMD128 / modern & legacy Wasm EH / `MEMORY64=1`**, live deferred-chunk `SPLIT_MODULE` hot-patching
    - All **29 official + contrib ports** verified live (`zlib`, `bzip2`, `sqlite3`, `libpng`+`zlib`, `contrib.lua`, `contrib.libwebp`, `libjpeg`, `giflib`, `boost_headers`, `sdl2` + `sdl2_image:formats=png,jpg` option-wired variant)
    - All 13 advanced runtime modes + **QED64/wasm64 regression suite** (`PTHREAD_POOL_SIZE=24`, `--emit-symbol-map`, `NODEFS`, `HEAPU64` `SIZE_TYPE`, `ABORTING_MALLOC=0`, mimalloc, pthreads, `PROXY_TO_PTHREAD`, legacy EH) + live multi-threaded `WASM_WORKERS=1` spawn & round-trip
    - Pure Lean `--closure 1` & `--closure 2` (`52,127 B -> 10,558 B`, 79.7% shrinkage) + `--closure-args=--externs=...` preservation, internal prop mangling, small-helper inlining, `MINIMAL_RUNTIME=1`, and **Pure Lean Embind `--emit-tsd` reflection**
    - **Standalone Zero-`emsdk` Distribution (`scripts/bundle-dist.sh`)**: 23 POSIX + 23 Windows `.cmd` wrappers, self-contained `cmake/` + `share/emscripten/`, verified compiling & running under `env -i HOME=/nonexistent`

### 4. Official Upstream Emscripten 7.0.3 `test/core/` Parity Suite (246 / 246 passed, 0 failed)

```bash
bash scripts/verify_upstream_core.sh
```

Compiles and executes **246 real official upstream Emscripten 7.0.3 C/C++ tests** from `test/core/` and `test/core/pthread/` in parallel (201 verified against official upstream `.out` golden files + 45 verified via live byte-for-byte differential execution against upstream Emscripten 7.0.3).
