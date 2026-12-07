# lean-emscripten

A complete, end-to-end **Pure Lean 4** port of the [Emscripten](https://emscripten.org) toolchain (targeting Emscripten 7.0.3 compatibility), with **only LLVM** (`clang`, `clang++`, `wasm-ld`, `llvm-ar`, `llvm-ranlib`, `llvm-nm`, `llvm-objcopy`, `llvm-objdump`, `llvm-size`, `llvm-strip`, `llvm-dwarfdump`, `llvm-symbolizer`, `llvm-dwp`, `clang-scan-deps`) retained as the external compiler/linker backend.

- **Zero Python** during compilation, linking, packaging, or companion tool execution
- **Zero Binaryen binaries** (`wasm-emscripten-finalize`, `wasm-metadce`, `wasm-opt`, `wasm-ctor-eval`, `wasm2js`, `wasm-split` are all implemented natively in Lean 4)
- **Zero Node.js compiler/optimizer scripts** (`compiler.mjs`, `preprocessor.mjs`, `parseTools.mjs`, `jsifier.mjs`, `acorn-optimizer.mjs` are all implemented natively in Lean 4)
- **Zero external Lean dependencies** (pure Lean 4 `v4.36.0` + `Std`)
- **15 machine-checked formal proofs** in `LeanEmscripten/Proofs.lean` with **zero `sorry`**

---

## Architecture

**57 Lean 4 modules** (~20,500 LOC in `LeanEmscripten/`, ~21,300 LOC total with tests) organized in layers:

| Layer | Modules | Responsibilities |
|---|---|---|
| **Core & Encodings** | `Version`, `Utils`, `Diagnostics`, `ResponseFile`, `FileLock`, `TempFiles`, `Config`, `Process`, `Encoding/{Leb128,Base64,Vlq,Hash,Lz4}` | LEB128, Base64, Base64-VLQ, SHA-1/256/512, MiniLZ4, `@file` response files, native `IO.FS.Handle.lock`, process execution |
| **Settings & CLI** | `Settings`, `FeatureMatrix`, `Cmdline` | All 227 public + 76 internal + 85 legacy settings, browser/Node minimum version feature matrix, complete GCC/Clang/Emscripten CLI parser (including `-flto=thin`/`full`, `-msimd128`/`-msse*`, `-###`, `--js-transform`, `--emit-minification-map`) |
| **Pure Lean Wasm Engine** | `Wasm/{Types,Parser,Encoder,Metadata,Finalize,MetaDce,Optimize,CtorEval,Wasm2Js,Split}` | Full Wasm binary decoder/encoder (MVP, bulk-memory, SIMD, EH, threads, memory64, table64, custom/name/dylink.0 sections), metadata extraction (`em_asm`, `em_js`, `em_lib_deps`, `em_embind`), i64 legalization, `dynCall_*`, MetaDCE, optimization passes (i32/i64 constant folding, algebraic peepholes, unused local elimination, full load+store `SAFE_HEAP` with segfault/alignfault injection, `fpcast-emu` thunks/adapters, `ASYNCIFY`, real `MEMORY64=2` wasm32 lowering, debug/DWARF/producers/target-features stripping, import/export minification), ctor evaluation, rich Wasm-to-JS compiler, full multi-split with `call_indirect` trampolines & table-patching element segments |
| **Pure Lean JS Compiler & Optimizer** | `Js/{Ast,Lexer,Parser,Printer,Manipulation,Eval,Preprocessor,ParseTools,Modules,Jsifier,Optimizer}`, `Html` | ES6+ JS lexer/parser/AST/evaluator (including `eval` & `Function`), `#if`/`#include`/`{{{ ... }}}` macro engine, full `parseTools` + legacy helpers, library dependency solver (`Modules` + `Jsifier`) with `i53abi`/`MEMORY64` ABI wrappers, `__cxa_find_matching_catch_N`, `postset` deps & dotted alias resolution, JSDCE, upstream-accurate `safeHeap`/`asanify`/`littleEndianHeap`, AST local minifier, lexer-span import/export renamer, `src/modularize.js` (`MODULARIZE=1` & `MODULARIZE=instance`), HTML & `MINIMAL_RUNTIME` shell emitter |
| **Compiler, Linker & Sysroot** | `Cache`, `SystemLibs`, `Ports`, `Compile`, `Building`, `Emscript`, `Link`, `Driver/Emcc` | All 39 system libraries (built on-demand from `system/` via LLVM `clang`/`llvm-ar`), all 26 official ports + `EMCC_LOCAL_PORTS` C/C++ port builder & header installer, `wasm-ld` invocation, 10-phase link pipeline (`MAIN_MODULE`+`SIDE_MODULE`, `pthreads`, `Embind`, `SAFE_HEAP`, `USE_ASAN`, `SINGLE_FILE`, `--emit-minification-map`, `--js-transform`), `applySignatureConversions` |
| **22 Companion CLI Tools** | `Tools/{Binutils,BuildWrappers,Embuilder,FilePackager,WasmSourceMap,EmSymbolizer,WebIdlBinder,Emrun,Profiler}`, `Main` | `emcc`, `em++`, `emar`, `emranlib`, `emnm`, `emdwp`, `emstrip`, `emsize`, `em-config`, `emscan-deps`, `emconfigure`, `emmake`, `emcmake`, `embuilder`, `file_packager`, `wasm-sourcemap`, `emsymbolizer` (4 modes: `dwarf`, `sourcemap`, `names`, `symbolmap`), `webidl_binder`, `emrun` (built on Lean 4.36 `Std.Http.Server`), `emprofile`, `empath-split`, `gen_struct_info` (real LLVM + Pure Lean Wasm `.rodata` probe extractor) |
| **Formal Proofs** | `Proofs` | 15 kernel-checked theorems (zero `sorry`) proving LEB128/SLEB128 round-trip, Base64-VLQ digit/sign/Nat/Int invertibility, `alignMemory` soundness, Wasm custom section framing & binary header round-trip, RFC 4648 Base64 alphabet & 3-byte/4-char round-trip, and LZ4 extended length, overlapping match copy, literal block & general sequence round-trip |

---

## Quick Start

### 1. Environment Setup (repeatable on fresh VMs)

```bash
bash scripts/env-setup.sh
source ~/.bashrc
```

### 2. Build & Install All 22 CLI Tools

```bash
lake build
bash scripts/install-bins.sh
```

All 22 tools are installed in `./bin/` (`./bin/emcc`, `./bin/em++`, `./bin/emar`, `./bin/emcmake`, `./bin/emrun`, etc.).

### 3. Compile & Run C/C++ to WebAssembly

```bash
./bin/emcc -O2 hello.c -o hello.js
node hello.js

./bin/em++ -O2 -fwasm-exceptions app.cpp -o app.js
node app.js
```

---

## Verification

### Formal Proofs (15 theorems, zero `sorry`, standard kernel axioms only)

```bash
lake build LeanEmscripten.Proofs
```

### Unit Test Suite (263 checks)

```bash
lake build lean-emscripten-test && lake exe lean-emscripten-test
```

### Differential E2E & Strict LLVM-Only Isolation Suite (132 checks)

```bash
bash scripts/verify_e2e.sh
```

`scripts/verify_e2e.sh` verifies:
1. C (`-O0`, `-O1`, `-O2`, `-O3`, `-Os`, `-Oz`) and C++ (`-O0`, `-O2`) differential byte-for-byte stdout parity against upstream Emscripten 7.0.3 + `wasm-validate`
2. Multi-file compilation and static archives (`emcc -c`, `emar`, `emranlib`, `emnm`, `emsize`, `emstrip`)
3. C++ exceptions (`-fwasm-exceptions` and `-fexceptions`) and `setjmp`/`longjmp` (`emscripten` and `wasm`)
4. JS interop (`EM_JS`, `EM_ASM_INT`, `ccall`/`cwrap`, `--js-library`, `--pre-js`/`--post-js`/`--extern-pre-js`/`--extern-post-js`)
5. All output formats (`.mjs` ES6 module, `MODULARIZE=instance`, `.html` traditional + `--shell-file` + `MINIMAL_RUNTIME`, `STANDALONE_WASM` reactor, `SINGLE_FILE=1`)
6. Memory & ABI modes (`ALLOW_MEMORY_GROWTH`, `INITIAL_MEMORY=32MB`, `MEMORY64=1`, `MEMORY64=2` real wasm32 lowering, `WASM_BIGINT=0`, `EVAL_CTORS=1`, `SAFE_HEAP=1` including live null-pointer trap)
7. Pure Lean `file_packager` (`--preload-file`, `--embed-file`, `--lz4`)
8. Dynamic linking (`SIDE_MODULE=1` `dylink.0` + live `MAIN_MODULE`+`SIDE_MODULE` `dlopen`/`dlsym`), `ASYNCIFY=1`, rich `WASM=0` (`Wasm2Js` with `printf`+`malloc`+`switch`+recursion), live `pthreads` (`pthread_create`+`pthread_join` in Node 24), `Embind` (functions + C++ classes), `fpcast-emu` (`-sEMULATE_FUNCTION_POINTER_CASTS=1`), `--emit-minification-map`, `-flto=thin`/`-flto=full`, SIMD (`-msimd128 -msse2`), and `EMCC_LOCAL_PORTS` build+link+run
9. Debug & all 22 companion CLI tools (`-gsource-map`, `-gseparate-dwarf`, `--emit-symbol-map`, `--emit-tsd`, 4-mode `emsymbolizer` [`dwarf`, `sourcemap`, `names`, `symbolmap`], `em-config`, `emconfigure`+`emmake`, `emcmake`+`emmake`, `embuilder`, `webidl_binder`, live `emrun` HTTP server with COOP/COEP + sequenced POST reordering, `emprofile`, `empath-split` valid primary+secondary, real LLVM-probe `gen_struct_info`, `@args.rsp`, `-E`, `-S`, `-###`, `--check`, `--show-ports`, `--cflags`, `--js-transform`)
10. **Strict LLVM-Only Isolation (25/25 checks)**: executes `emcc`, `em++`, `file_packager`, `webidl_binder`, `emsymbolizer`, `gen_struct_info`, and `empath-split` (covering `-O0`/`-O2`/`-O3 -gsource-map`, `SINGLE_FILE=1`, rich `WASM=0`, `--preload-file`, `-fwasm-exceptions`, `MEMORY64=2`, `fpcast-emu`, `--emit-minification-map`, `SAFE_HEAP=1`, and `--lz4`) inside a clean `env -i` sandbox whose `PATH` contains **only** LLVM binaries + minimal POSIX utilities (explicitly excluding `python`, `python3`, `node`, and all Binaryen binaries) and verifies identical outputs!
