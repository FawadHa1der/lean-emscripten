# lean-emscripten

A complete, production drop-in **Pure Lean 4** port of the [Emscripten](https://emscripten.org) toolchain (targeting Emscripten 7.0.3 compatibility), with **only LLVM** (`clang`, `clang++`, `wasm-ld`, `llvm-ar`, `llvm-ranlib`, `llvm-nm`, `llvm-objcopy`, `llvm-objdump`, `llvm-size`, `llvm-strip`, `llvm-dwarfdump`, `llvm-symbolizer`, `llvm-dwp`, `clang-scan-deps`) retained as the external compiler/linker backend.

- **Zero Python** during compilation, linking, optimization, packaging, port builds, or companion tool execution
- **Zero Binaryen binaries** (`wasm-emscripten-finalize`, `wasm-metadce`, `wasm-opt`, `wasm-ctor-eval`, `wasm2js`, `wasm-split`, full-CFG `ASYNCIFY`, `MEMORY64=2` lowering, and `--stack-check` are all implemented natively in Lean 4)
- **Zero Node.js / Closure Compiler / Java build-time dependencies** (`compiler.mjs`, `preprocessor.mjs`, `parseTools.mjs`, `jsifier.mjs`, `acorn-optimizer.mjs`, and `--closure 1/2` are all implemented natively in Lean 4)
- **Zero external Lean dependencies** (pure Lean 4 `v4.36.0` + `Std`)
- **20 machine-checked formal proofs** in `LeanEmscripten/Proofs.lean` with **zero `sorry`** and standard kernel axioms only
- **63 / 63 official upstream Emscripten 7.0.3 `test/core/` differential parity** (54 official `.out` golden matches + 9 live byte-for-byte differential checks vs upstream Emscripten 7.0.3)

---

## Architecture

**58 Lean 4 modules** (24,346 LOC in `LeanEmscripten/`, 25,275 LOC total with root & tests) organized in layers:

| Layer | Modules | Responsibilities |
|---|---|---|
| **Core & Encodings** | `Version`, `Utils`, `Diagnostics`, `ResponseFile`, `FileLock`, `TempFiles`, `Config`, `Process`, `Encoding/{Leb128,Base64,Vlq,Hash,Lz4}` | LEB128, Base64, Base64-VLQ, SHA-1/256/512, MiniLZ4, `@file` response files, native `IO.FS.Handle.lock`, process execution |
| **Settings & CLI** | `Settings`, `FeatureMatrix`, `Cmdline` | All 227 public + 76 internal + 85 legacy settings, browser/Node minimum version feature matrix, complete GCC/Clang/Emscripten CLI parser (`-flto=thin`/`full`, `-msimd128`/`-msse*`, `-fsanitize=address`/`undefined`, `--closure 1/2`, `-###`, `--js-transform`, `--emit-minification-map`) |
| **Pure Lean Wasm Engine** | `Wasm/{Types,Parser,Encoder,Metadata,Finalize,MetaDce,Optimize,Asyncify,CtorEval,Wasm2Js,Split}` | Full Wasm binary decoder/encoder (MVP, bulk-memory, SIMD, EH, threads, memory64, table64, custom/name/dylink.0 sections), metadata extraction (`em_asm`, `em_js`, `em_lib_deps`, `em_embind`), i64 legalization, `dynCall_*`, `--stack-check` (`__set_stack_limits`), MetaDCE, deep optimizer (small-function inlining, unreachable function GC, full i32/i64 constant folding & peepholes, unused local elimination, zero-data trimming, full load+store `SAFE_HEAP`, `fpcast-emu` thunks/adapters, SIMD/Atomic `MEMORY64=2` lowering, debug/DWARF stripping, import/export minification), **full-CFG Pure Lean Asyncify** (nested `block`/`loop`/`if`/`br`/`br_if`/`br_table` + live operand stack spilling) & live **JSPI** (`-sJSPI=1` / `-sASYNCIFY=2`), full-CFG loop-capable `CtorEval`, rich `Wasm2Js` (passive data + tail calls + scalarized SIMD `v128`), full multi-split with `call_indirect` trampolines & table-patching element segments |
| **Pure Lean JS Compiler & Optimizer** | `Js/{Ast,Lexer,Parser,Printer,Manipulation,Eval,Preprocessor,ParseTools,Modules,Jsifier,Optimizer}`, `Html` | ES6+ JS lexer/parser/AST/evaluator executing 40/40 upstream `src/lib/*.js` libraries, `#if`/`#include`/`{{{ ... }}}` macro engine, full `parseTools` + legacy helpers (`makeDynCall` with `MEMORY64`/JSPI, exact formal-param-preserving `__proxy` wrappers, pre-order `__postset`, template `${...}` implicit dep scanning), full **Pure Lean JS AST optimizer & `--closure 1/2` pipeline** (constant folding, dead-branch & unreachable post-return pruning preserving hoisted decls, capture-avoiding local alpha-renaming, iterative JSDCE/MetaDCE with full top-level root tracking, achieving ~79–81% JS size reduction), `safeHeap`/`asanify`/`littleEndianHeap`, lexer-span import/export renamer, `src/modularize.js` (`MODULARIZE=1` & `MODULARIZE=instance`), HTML & `MINIMAL_RUNTIME` shell emitter |
| **Compiler, Linker & Sysroot** | `Cache`, `SystemLibs`, `Ports`, `Compile`, `Building`, `Emscript`, `Link`, `Driver/Emcc` | All 39 system libraries (incl. `WASMFS`, `WASM_WORKERS` `libc-ww`, `libfetch`, `libGL`, `ASan`/`UBSan` runtime libs, `emmalloc`/`dlmalloc`, `libembind`) built on-demand via LLVM `clang`/`llvm-ar`, all **26 official Emscripten 7.0.3 port recipes** + `EMCC_LOCAL_PORTS` C/C++ builder & header installer, all 1,700+ `tools/native_sigs.py` signatures parsed in Pure Lean, `wasm-ld` invocation, 10-phase link pipeline (`MAIN_MODULE=1/2`+`SIDE_MODULE=1/2`, `NODERAWFS`, `pthreads`, `PROXY_TO_PTHREAD`, `WASM_WORKERS`, `AUDIO_WORKLET`, `MEMORY64=1/2` + `-pthread`, `WASMFS`, `Embind`, `SAFE_HEAP`, `STACK_OVERFLOW_CHECK=2`, `SUPPORT_BIG_ENDIAN`, `DYNAMIC_EXECUTION=0`, `FETCH`, `MAX_WEBGL_VERSION=2`, `ASan`/`UBSan`, `SINGLE_FILE`, `--closure 1/2`), live `EMPROFILE=1/2` profiling |
| **23 Companion CLI Tools** | `Tools/{Binutils,BuildWrappers,Embuilder,FilePackager,WasmSourceMap,EmSymbolizer,WebIdlBinder,Emrun,Profiler}`, `Main` | `emcc`, `em++`, `emar`, `emranlib`, `emnm`, `emdwp`, `emstrip`, `emsize`, `em-config`, `emscan-deps`, `emconfigure`, `emmake`, `emcmake`, `embuilder`, `file_packager`, `wasm-sourcemap`, `emsymbolizer` (4 modes: `dwarf`, `sourcemap`, `names`, `symbolmap`), `webidl_binder`, `emrun` (built on Lean 4.36 `Std.Http.Server`), `emprofile`, `empath-split`, `gen_struct_info` (real LLVM + Pure Lean Wasm `.rodata` probe extractor), `emcoverage` |
| **Formal Proofs** | `Proofs` | 20 kernel-checked theorems (zero `sorry`) proving LEB128/SLEB128 round-trip, Base64-VLQ invertibility, `alignMemory` soundness, Wasm custom section framing & header round-trip, RFC 4648 Base64 alphabet & 3-byte/4-char round-trip, LZ4 extended length / match copy / literal block / general sequence round-trip, Wasm data-segment zero-trimming linear-memory equivalence, Wasm `i32` constant-folding & peephole stack-machine soundness, JS minifier identifier alphabet validity, and `MEMORY64=2` 4GB bounds-check equivalence |

---

## Quick Start

### 1. Environment Setup (repeatable on fresh VMs)

```bash
bash scripts/env-setup.sh
source ~/.bashrc
```

### 2. Build & Install All 23 CLI Tools

```bash
lake build
bash scripts/install-bins.sh
```

All 23 POSIX wrapper tools are installed in `./bin/` (`./bin/emcc`, `./bin/em++`, `./bin/emar`, `./bin/emcmake`, `./bin/emrun`, `./bin/emcoverage`, etc.).

### 3. Compile & Run C/C++ to WebAssembly

```bash
./bin/emcc -O3 --closure 1 hello.c -o hello.js
node hello.js

./bin/em++ -O2 -fwasm-exceptions app.cpp -o app.js
node app.js
```

---

## Verification

### 1. Formal Proofs (20 / 20 theorems, zero `sorry`, zero warnings, standard kernel axioms only)

```bash
lake build LeanEmscripten.Proofs
```

### 2. Unit Test Suite (306 / 306 passed, 0 failed)

```bash
lake build lean-emscripten-test && lake exe lean-emscripten-test
```

### 3. Exhaustive E2E & Strict LLVM-Only Isolation Suite (183 / 183 passed, 0 failed)

```bash
bash scripts/verify_e2e.sh
```

`scripts/verify_e2e.sh` verifies all 11 areas end-to-end:
1. C (`-O0`, `-O1`, `-O2`, `-O3`, `-Os`, `-Oz`) and C++ (`-O0`, `-O2`) differential byte-for-byte stdout parity against upstream Emscripten 7.0.3 + `wasm-validate`
2. Multi-file compilation and static archives (`emcc -c`, `emar`, `emranlib`, `emnm`, `emsize`, `emstrip`)
3. C++ exceptions (`-fwasm-exceptions` and `-fexceptions`) and `setjmp`/`longjmp` (`emscripten` and `wasm`)
4. JS interop (`EM_JS`, `EM_ASM_INT`, `ccall`/`cwrap`, `--js-library`, `--pre-js`/`--post-js`/`--extern-pre-js`/`--extern-post-js`)
5. All output formats (`.mjs` ES6 module, `MODULARIZE=instance`, `.html` traditional + `--shell-file` + `MINIMAL_RUNTIME`, `STANDALONE_WASM` reactor, `SINGLE_FILE=1`)
6. Memory & ABI modes (`ALLOW_MEMORY_GROWTH`, `INITIAL_MEMORY=32MB`, `MEMORY64=1`, `MEMORY64=2` real wasm32 lowering, `WASM_BIGINT=0`, `EVAL_CTORS=1`, `SAFE_HEAP=1` including live null-pointer trap)
7. Pure Lean `file_packager` (`--preload-file`, `--embed-file`, `--lz4`)
8. Dynamic linking (`SIDE_MODULE=1` `dylink.0` + live `MAIN_MODULE`+`SIDE_MODULE` `dlopen`/`dlsym`), `ASYNCIFY=1`, rich `WASM=0` (`Wasm2Js`), live `pthreads`, `Embind` (functions + C++ classes), `fpcast-emu`, `--emit-minification-map`, `-flto=thin`/`full`, SIMD (`-msimd128 -msse2`), and `EMCC_LOCAL_PORTS`
9. Debug & all companion CLI tools (`-gsource-map`, `-gseparate-dwarf`, `--emit-symbol-map`, `--emit-tsd`, 4-mode `emsymbolizer`, `em-config`, `emconfigure`+`emmake`, `emcmake`+`emmake`, `embuilder`, `webidl_binder`, live `emrun` HTTP server with COOP/COEP + sequenced POST reordering, `emprofile`, `empath-split`, real LLVM-probe `gen_struct_info`, `@args.rsp`, `-E`, `-S`, `-###`, `--check`, `--show-ports`, `--cflags`, `--js-transform`)
10. **Strict LLVM-Only Isolation (32 / 32 checks)**: runs `emcc`, `em++`, `file_packager`, `webidl_binder`, `emsymbolizer`, `gen_struct_info`, `empath-split`, and `emcoverage` (covering `-O0`/`-O2`/`-O3 -gsource-map`, `-O3 --closure 1`, `-O2 -sASYNCIFY=1`, `-sWASMFS=1`, `SINGLE_FILE=1`, rich `WASM=0`, `--preload-file`, `-fwasm-exceptions`, `MEMORY64=2`, `fpcast-emu`, `--emit-minification-map`, `SAFE_HEAP=1`, and `--lz4`) inside a clean `env -i` sandbox whose `PATH` contains **only** LLVM binaries + minimal POSIX utilities (explicitly excluding `python`, `python3`, `node`, and all Binaryen binaries)
11. **Production Drop-In Parity (Phases P1–P6)**:
    - **P1**: Full-CFG Asyncify torture test (loops, if/else, switch, recursion, live operand stack) at `-O0`/`-O2`/`-O3` + live **JSPI** (`-sJSPI=1` in Node 24)
    - **P2**: Loop-based C++ `EVAL_CTORS=1`, `MEMORY64=2` + `-msimd128`, `Wasm2Js` + scalarized SIMD `v128`, and Wasm `-O0 -> -Oz` shrinkage (`23,408 B -> 16,173 B`)
    - **P3**: Official ports built & linked from source (`zlib`, `bzip2`, `sqlite3`, `libpng` + transitive `zlib`)
    - **P4**: All 13 advanced runtime modes (`WASMFS=1`, `PROXY_TO_PTHREAD=1`, `WASM_WORKERS=1`, `SUPPORT_BIG_ENDIAN=1`, `STACK_OVERFLOW_CHECK=2` + `ASSERTIONS=2`, `DYNAMIC_EXECUTION=0` + `STRICT=1`, `FETCH=1`, `MAX_WEBGL_VERSION=2` + `FULL_ES3=1`, `AUDIO_WORKLET=1`, `MAIN_MODULE=2` + `SIDE_MODULE=2` + `NODERAWFS=1`, `MEMORY64=1` + `-pthread`, `-fsanitize=undefined` live overflow catch, `-fsanitize=address` live heap-buffer-overflow catch)
    - **P5**: Pure Lean `--closure 1` & `--closure 2` (`52,129 B -> 10,948 B`, 79.0% shrinkage), verified live with `MODULARIZE=1`, `SINGLE_FILE=1`, `ASYNCIFY=1`, Embind, and `-pthread`
    - **P6**: `emcoverage` (23rd CLI tool: `reset`/`run`/`report`/`html`/`xml`), `EMPROFILE=1` trace JSON -> `emprofile` HTML timeline, and `EMPROFILE=2` stderr block profiling

### 4. Official Upstream Emscripten 7.0.3 `test/core/` Parity Suite (63 / 63 passed, 0 failed)

```bash
bash scripts/verify_upstream_core.sh
```

Compiles and executes 63 real official upstream Emscripten 7.0.3 C/C++ tests from `test/core/` (54 verified against official upstream `.out` golden files + 9 verified via live byte-for-byte differential execution against upstream Emscripten 7.0.3, covering `EM_ASM`/`EM_JS`, `i64`/`BigInt`, `varargs`, `-fexceptions`/`-fwasm-exceptions`, `setjmp`/`longjmp`, `dlmalloc`/`emmalloc`, `getopt_long`, `sscanf`/`printf`, atomics, bitfields, structs, and `--closure 1`).
