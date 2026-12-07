# lean-emscripten

A complete, end-to-end **Pure Lean 4** port of the [Emscripten](https://emscripten.org) toolchain (targeting Emscripten 7.0.3 compatibility), with **only LLVM** (`clang`, `clang++`, `wasm-ld`, `llvm-ar`, `llvm-ranlib`, `llvm-nm`, `llvm-objcopy`, `llvm-objdump`, `llvm-size`, `llvm-strip`, `llvm-dwarfdump`, `llvm-symbolizer`, `llvm-dwp`, `clang-scan-deps`) retained as the external compiler/linker backend.

- **Zero Python** during compilation, linking, packaging, or companion tool execution
- **Zero Binaryen binaries** (`wasm-emscripten-finalize`, `wasm-metadce`, `wasm-opt`, `wasm-ctor-eval`, `wasm2js`, `wasm-split` are all implemented natively in Lean 4)
- **Zero Node.js compiler/optimizer scripts** (`compiler.mjs`, `preprocessor.mjs`, `parseTools.mjs`, `jsifier.mjs`, `acorn-optimizer.mjs` are all implemented natively in Lean 4)
- **Zero external Lean dependencies** (pure Lean 4 `v4.36.0` + `Std`)
- **8 machine-checked formal proofs** in `LeanEmscripten/Proofs.lean` with **zero `sorry`**

---

## Architecture

**56 Lean 4 modules** (~18,700 LOC) organized in layers:

| Layer | Modules | Responsibilities |
|---|---|---|
| **Core & Encodings** | `Version`, `Utils`, `Diagnostics`, `ResponseFile`, `FileLock`, `TempFiles`, `Config`, `Process`, `Encoding/{Leb128,Base64,Vlq,Hash,Lz4}` | LEB128, Base64, Base64-VLQ, SHA-1/256/512, MiniLZ4, `@file` response files, native `IO.FS.Handle.lock`, process execution |
| **Settings & CLI** | `Settings`, `FeatureMatrix`, `Cmdline` | All 227 public + 76 internal + 85 legacy settings, browser/Node minimum version feature matrix, complete GCC/Clang/Emscripten CLI parser |
| **Pure Lean Wasm Engine** | `Wasm/{Types,Parser,Encoder,Metadata,Finalize,MetaDce,Optimize,CtorEval,Wasm2Js,Split}` | Full Wasm binary decoder/encoder (MVPs, bulk-memory, SIMD, EH, threads, memory64, table64, custom/name/dylink.0 sections), metadata extraction (`em_asm`, `em_js`, `em_lib_deps`, `em_embind`), i64 legalization, `dynCall_*`, MetaDCE, optimization/SAFE_HEAP/Asyncify/Memory64 passes, ctor evaluation, Wasm-to-JS compiler, module splitting |
| **Pure Lean JS Compiler & Optimizer** | `Js/{Ast,Lexer,Parser,Printer,Manipulation,Eval,Preprocessor,ParseTools,Jsifier,Optimizer}`, `Html` | ES6+ JS lexer/parser/AST/evaluator (including `eval` & `Function`), `#if`/`#include`/`{{{ ... }}}` macro engine, `parseTools` compile-time helpers, `jsifier` dependency solver + `i53abi`/`MEMORY64` ABI wrappers + `__cxa_find_matching_catch_N`, JSDCE, heap transforms, whitespace minifier, `src/modularize.js` wrapping, HTML & `MINIMAL_RUNTIME` shell emitter |
| **Compiler, Linker & Sysroot** | `Cache`, `SystemLibs`, `Ports`, `Compile`, `Building`, `Emscript`, `Link`, `Driver/Emcc` | All 39 system libraries (built on-demand from `system/` via LLVM `clang`/`llvm-ar`), all 26 official ports with topological dependency resolution, `wasm-ld` invocation, 10-phase link pipeline, `applySignatureConversions`, `SINGLE_FILE` binary/base64 embedding |
| **22 Companion CLI Tools** | `Tools/{Binutils,BuildWrappers,Embuilder,FilePackager,WasmSourceMap,EmSymbolizer,WebIdlBinder,Emrun,Profiler}`, `Main` | `emcc`, `em++`, `emar`, `emranlib`, `emnm`, `emdwp`, `emstrip`, `emsize`, `em-config`, `emscan-deps`, `emconfigure`, `emmake`, `emcmake`, `embuilder`, `file_packager`, `wasm-sourcemap`, `emsymbolizer`, `webidl_binder`, `emrun` (built on Lean 4.36 `Std.Http.Server`), `emprofile`, `empath-split`, `gen_struct_info` |
| **Formal Proofs** | `Proofs` | 8 kernel-checked theorems (zero `sorry`) proving LEB128/SLEB128 round-trip, Base64-VLQ digit/sign/Nat/Int invertibility, `alignMemory` soundness, and Wasm custom section framing round-trip |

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

### Formal Proofs (zero `sorry`, standard kernel axioms only)

```bash
lake build LeanEmscripten.Proofs
```

### Unit Test Suite (228 checks)

```bash
lake build lean-emscripten-test && lake exe lean-emscripten-test
```

### Differential E2E & Strict LLVM-Only Isolation Suite (94 checks)

```bash
bash scripts/verify_e2e.sh
```

`scripts/verify_e2e.sh` verifies:
1. C (`-O0`, `-O1`, `-O2`, `-O3`, `-Os`, `-Oz`) and C++ (`-O0`, `-O2`) differential byte-for-byte stdout parity against upstream Emscripten 7.0.3 + `wasm-validate`
2. Multi-file compilation and static archives (`emcc -c`, `emar`, `emranlib`, `emnm`, `emsize`, `emstrip`)
3. C++ exceptions (`-fwasm-exceptions` and `-fexceptions`) and `setjmp`/`longjmp` (`emscripten` and `wasm`)
4. JS interop (`EM_JS`, `EM_ASM_INT`, `ccall`/`cwrap`, `--js-library`, `--pre-js`/`--post-js`/`--extern-pre-js`/`--extern-post-js`)
5. All output formats (`.mjs` ES6 module, `.html` traditional + `--shell-file` + `MINIMAL_RUNTIME`, `STANDALONE_WASM` reactor, `SINGLE_FILE=1`)
6. Memory & ABI modes (`ALLOW_MEMORY_GROWTH`, `INITIAL_MEMORY=32MB`, `MEMORY64=1`, `WASM_BIGINT=0`, `EVAL_CTORS=1`, `SAFE_HEAP=1`)
7. Pure Lean `file_packager` (`--preload-file`, `--embed-file`, `--lz4`)
8. Dynamic linking (`SIDE_MODULE=1` `dylink.0`), `ASYNCIFY=1`, `WASM=0` (`Wasm2Js`), `pthreads`, and `Embind`
9. Debug & companion tools (`-gsource-map`, `-gseparate-dwarf`, `--emit-symbol-map`, `--emit-tsd`, `emsymbolizer`, `em-config`, `emconfigure`+`emmake`, `emcmake`+`emmake`, `embuilder`, `webidl_binder`, live `emrun` HTTP server with COOP/COEP + sequenced POST reordering, `emprofile`, `empath-split`, `gen_struct_info`)
10. **Strict LLVM-Only Isolation**: executes `emcc`, `em++`, `file_packager`, `webidl_binder`, and `emsymbolizer` inside a clean `env -i` sandbox whose `PATH` contains **only** LLVM binaries + minimal POSIX utilities (explicitly excluding `python`, `python3`, `node`, and all Binaryen binaries) and verifies identical outputs!
