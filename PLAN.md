# Implementation Plan: End-to-End Port of Emscripten to Lean 4 (`lean-emscripten`)

> **Scope**: Port **all parts of Emscripten except the LLVM compiler** (`clang`, `clang++`, `wasm-ld`, `llvm-*`) to **100% pure Lean 4 (`v4.36.0`)** — zero Python, zero Node.js compiler scripts (`compiler.mjs`, `preprocessor.mjs`, `acorn-optimizer.mjs`, `lz4-compress.mjs`), and zero Binaryen binaries (`wasm-opt`, `wasm-emscripten-finalize`, `wasm-metadce`, `wasm-ctor-eval`, `wasm2js`, `wasm-split`, `wasm-as`/`wasm-dis`) at compile/link time.

## Goal Description

Build a complete, zero-shortcut, native Lean 4 port of the entire Emscripten 7.0.3 toolchain where the **only external compiler backend is LLVM** (`clang`/`clang++`, `wasm-ld`, `llvm-ar`, `llvm-ranlib`, `llvm-nm`, `llvm-objcopy`, `llvm-objdump`, `llvm-size`, `llvm-strip`, `llvm-dwarfdump`, `llvm-symbolizer`, `llvm-dwp`, `clang-scan-deps`).

Every non-LLVM stage of Emscripten is implemented natively in Lean 4:
1. **Emscripten Host Toolchain & 22 CLI Entrypoints** (~27k LOC Python -> Pure Lean 4)
2. **JavaScript Compiler, Preprocessor, Macro Evaluator & JSifier** (`compiler.mjs`, `preprocessor.mjs`, `jsifier.mjs`, `parseTools.mjs`, `modules.mjs`, `utility.mjs` -> Pure Lean 4)
3. **JavaScript AST Parser, Printer & Optimizer + LZ4** (`acorn-optimizer.mjs`, `js_optimizer.py`, `unsafe_optimizations.mjs`, `lz4-compress.mjs` -> Pure Lean 4)
4. **WebAssembly Binary IR, Decoder/Encoder & Binaryen Transform Suite** (`wasm-emscripten-finalize`, `wasm-metadce`, `wasm-opt`, `wasm-ctor-eval`, `wasm2js`, `wasm-split`, `wasm-dis`/`wasm-as` -> Pure Lean 4)
5. **Formal Lean 4 Proofs** (zero `sorry`) of core binary/encoding/alignment/framing invariants
6. **Differential End-to-End Verification** against upstream Emscripten 7.0.3 + `wasm-validate` + Node.js execution, including an **LLVM-only isolation test** verifying zero Python, zero Binaryen, and zero Node compiler script execution during compilation.

---

## Architecture Overview

```mermaid
flowchart TD
    CLI["bin/emcc, em++, emar, emsize, embuilder, emsymbolizer, file_packager, wasm-sourcemap, webidl_binder, emrun, ... (22 Tools)"]
    CLI --> Main["LeanEmscripten.Main (Multicall Native Lean 4 Binary)"]

    subgraph L1["Layer 1: Core Infrastructure & Verified Encodings"]
        Config["Config, Diagnostics, Utils, ResponseFile, FileLock, TempFiles, Process"]
        Enc["LEB128, Base64, BinaryEncode, VLQ, SHA-1/256/512, LZ4 (with Lean Proofs)"]
    end

    subgraph L2["Layer 2: Settings, Feature Matrix & CLI"]
        Settings["Settings (227 Public + 76 Internal + 85 Legacy)"]
        FM["FeatureMatrix (Browser/Node/Deno/Bun -> Wasm Features)"]
        Cmd["Cmdline Parser (GCC/Clang + -s + -jsD + OFormat)"]
    end

    subgraph L3["Layer 3: Pure Lean WebAssembly Binary & Transformation Engine (Replaces Binaryen)"]
        WasmIR["Wasm.Types + Wasm.Parser + Wasm.Encoder (Full 14-Section Binary Round-Trip)"]
        Meta["Wasm.Metadata (EM_ASM, EM_JS, EM_LIB_DEPS, Embind, Passive memory.init)"]
        Finalize["Wasm.Finalize (i64 Legalization, dynCalls, Stack Check, sourceMappingURL)"]
        MetaDCE["Wasm.MetaDce (JS<->Wasm Reachability Graph Pruning)"]
        Opt["Wasm.Optimize (Peephole, Constant Fold, DCE, Minify Imports/Exports, SafeHeap, FPCastEmu, Asyncify, Memory64 Lowering)"]
        CtorEval["Wasm.CtorEval (Compile-Time Ctor Interpreter)"]
        Wasm2Js["Wasm.Wasm2Js (Wasm-to-JavaScript Compiler)"]
        Split["Wasm.Split & Wasm.Wat (Module Splitting & Import Rewriting)"]
    end

    subgraph L4["Layer 4: Pure Lean JS Compiler, Macro Engine & AST Optimizer (Replaces compiler.mjs + Acorn)"]
        JsAst["Js.Ast + Js.Lexer + Js.Parser + Js.Printer"]
        JsEval["Js.Eval (Compile-Time JS Expression & Statement Interpreter)"]
        Preproc["Js.Preprocessor (#if/#elif/#else/#endif/#include/#error/#warning)"]
        ParseTools["Js.ParseTools (All 71 parseTools.mjs Compile-Time Helpers + cDefs)"]
        Modules["Js.Modules (addToLibrary, autoAddDeps, LibraryManager, struct_info)"]
        Jsifier["Js.Jsifier (Transitive Deps, Implicit Dep Scanner, --symbols-only, finalCombiner)"]
        JsOpt["Js.Optimizer (JSDCE, AJSDCE, emitDCEGraph, applyDCEGraphRemovals, applyImportAndExportNameChanges, unsignPointers, safeHeap, asanify, growableHeap, littleEndianHeap, minifyWhitespace/Locals)"]
        JsManip["Js.Manipulation & Html (SPDX, Shell Templates, MINIMAL_RUNTIME)"]
    end

    subgraph L5["Layer 5: Cache, System Libraries, Ports & Compiler/Linker Pipeline"]
        SysLibs["Cache + SystemLibs (All 39 Libs + Variants + On-Demand LLVM Builds) + Ports (26 Ports)"]
        Driver["Compile + Building + Emscript + Link (Full 10-Phase Driver) + Driver.Emcc"]
    end

    subgraph L6["Layer 6: Companion CLI Tools (100% Pure Lean 4)"]
        Tools["Binutils, BuildWrappers, Embuilder, WasmSourceMap, EmSymbolizer, FilePackager, WebIdlBinder, Emrun (Std.Http.Server), Profiler"]
    end

    LLVM["External LLVM Only: clang/clang++, wasm-ld, llvm-*"]

    Main --> L1
    Main --> L2
    Main --> L5
    Main --> L6
    L5 --> L3
    L5 --> L4
    L5 --> LLVM
    L6 --> L3
    L6 --> LLVM
```

---

## Milestones & Complete Module Layout

### Milestone 0 & 1: Package Scaffolding, Core Infrastructure & Verified Encodings
- `lakefile.toml`, `scripts/install-bins.sh`
- `LeanEmscripten/Version.lean`
- `LeanEmscripten/Encoding/Leb128.lean`, `Base64.lean`, `Vlq.lean`, `Hash.lean` (SHA-1/256/512), `Lz4.lean` (pure Lean LZ4 block compressor & decompressor replacing `dist/lz4-compress.mjs`)
- `LeanEmscripten/Utils.lean`, `Diagnostics.lean`, `ResponseFile.lean`, `FileLock.lean`, `TempFiles.lean`, `Config.lean`, `Process.lean`

### Milestone 2: Feature Matrix, Settings Engine & Full CLI Parser
- `LeanEmscripten/FeatureMatrix.lean` — Browser/Node/Deno/Bun minimum version matrix & feature enablement.
- `LeanEmscripten/Settings.lean` — All 388 settings (227 public + 76 internal + 85 legacy), `src/settings.js`/`src/settings_internal.js` loader, `STRICT`, 36 incompatible pairs, fuzzy suggestions, `externalDict`.
- `LeanEmscripten/Cmdline.lean` — Full GCC/Clang + Emscripten CLI parser (`OFormat`, `EmccOptions`, `-O*`, `-g*`, `-s`, `-jsD`, `-Wl`, `-Xlinker`, SIMD, sanitizers, LTO, EH, packaging, early-exit flags).

### Milestone 3: Pure Lean WebAssembly Binary Engine, Metadata & Full Binaryen Replacement
- `LeanEmscripten/Wasm/Types.lean` — Complete Wasm binary & instruction IR (`SecType`, `ValType`, `ExternType`, full MVP + bulk-memory + sign-ext + saturating-trunc + atomics + SIMD + EH + ref-types opcodes, `WasmModule`).
- `LeanEmscripten/Wasm/Parser.lean` — Full binary `.wasm` decoder for all 14 sections, full function-body instruction decoding, and all custom sections (`name`, `dylink`/`dylink.0`, `target_features`, `producers`, `sourceMappingURL`, `external_debug_info`, `linking`, `.debug_*`).
- `LeanEmscripten/Wasm/Encoder.lean` — Full binary `.wasm` encoder & custom-section/debug-stripping mutator (producing `wasm-validate`-clean binaries).
- `LeanEmscripten/Wasm/Metadata.lean` — Full port of `tools/extract_metadata.py` (`EM_ASM`, `EM_JS`, `EM_LIB_DEPS`, `em_embind`, active & passive `memory.init` scanner, `isOrigMainWrapper`, `hasEmptyCtors`, `updateMetadata`).
- `LeanEmscripten/Wasm/Finalize.lean` — Pure Lean `wasm-emscripten-finalize` (JS i64 legalization, `dynCall_<sig>` synthesis, stack-overflow checks, `sourceMappingURL`, side/standalone handling).
- `LeanEmscripten/Wasm/MetaDce.lean` — Pure Lean `wasm-metadce` (combined JS+Wasm reachability graph pruning, index remapping, unused symbol reporting).
- `LeanEmscripten/Wasm/Optimize.lean` — Pure Lean `wasm-opt` (peephole/constant folding, dead code & local elimination, `--strip-target-features`/`--strip-debug`/`--strip-producers`, `--minify-imports*`, `--safe-heap`, `--fpcast-emu`, `--asyncify`, `--memory64-lowering`/`--table64-lowering`, `--zero-filled-memory`, `--low-memory-unused`).
- `LeanEmscripten/Wasm/CtorEval.lean` — Pure Lean `wasm-ctor-eval` (compile-time Wasm evaluator baking constructor memory/global effects into data segments).
- `LeanEmscripten/Wasm/Wasm2Js.lean` — Pure Lean `wasm2js --emscripten` (Wasm-to-JavaScript compiler emitting `__wasm2jsInstantiate__`).
- `LeanEmscripten/Wasm/Split.lean` — Pure Lean `wasm-split` (`--instrument`, `--multi-split --manifest`) & Wasm import-module rewriter (replacing `wasm-dis`/`wasm-as` for `WASM_ESM_INTEGRATION`).

### Milestone 4: Pure Lean JS Compiler, Macro Engine & Acorn Optimizer Replacement
- `LeanEmscripten/Js/Ast.lean`, `LeanEmscripten/Js/Lexer.lean`, `LeanEmscripten/Js/Parser.lean`, `LeanEmscripten/Js/Printer.lean` — Complete pure Lean JavaScript lexer, recursive-descent AST parser, and pretty/minified printer.
- `LeanEmscripten/Js/Eval.lean` — Pure Lean compile-time JavaScript expression & statement interpreter (supporting primitives, objects, arrays, Sets, Maps, closures, operators, templates, RegExp/string/array/Object/Math/JSON builtins, `addToLibrary`, `autoAddDeps`, `{{{ ... }}}` macro evaluation, and function source preservation for `stringifyWithFunctions`).
- `LeanEmscripten/Js/Preprocessor.lean` — Pure Lean `#if`/`#elif`/`#else`/`#endif`/`#include`/`#error`/`#warning`/`#preprocess` preprocessor with HTML `<style>` handling.
- `LeanEmscripten/Js/ParseTools.lean` — Pure Lean port of all 71 helpers in `src/parseTools.mjs` + `src/parseTools_legacy.mjs` + `cDefs` (`struct_info_generated*.json`) + `AT*` hooks.
- `LeanEmscripten/Js/Modules.lean` — Pure Lean port of `src/modules.mjs` (`calculateLibraries`, `addToLibrary`, `autoAddDeps`, `loadStructInfo`, `exportJSSymbols`, `exportRuntimeSymbols`, `exportLibrarySymbols`).
- `LeanEmscripten/Js/Jsifier.lean` — Pure Lean port of `src/jsifier.mjs` (`runJSify`, `--symbols-only`, transitive dep closure, implicit dep scanner, `sigToArgs`, i64/i53/async/proxy wrappers, `finalCombiner`).
- `LeanEmscripten/Js/Optimizer.lean` — Pure Lean port of `tools/acorn-optimizer.mjs` + `tools/unsafe_optimizations.mjs` + `tools/js_optimizer.py` (`JSDCE`, `AJSDCE`, `emitDCEGraph`, `applyDCEGraphRemovals`, `applyImportAndExportNameChanges`, `unsignPointers`, `safeHeap`, `asanify`, `growableHeap`, `littleEndianHeap`, `minifyWhitespace`, `minifyLocals`/`minifyGlobals`).
- `LeanEmscripten/Js/Manipulation.lean` & `LeanEmscripten/Html.lean` — JS escaping, identifier check, SPDX headers, EOL normalization, classic `shell.html` / `--shell-file`, `MINIMAL_RUNTIME` shell, and HTML minification.

### Milestone 5: Cache, System Libraries, Ports & Full Compiler/Linker Driver
- `LeanEmscripten/Cache.lean`, `LeanEmscripten/SystemLibs.lean` (all 39 libraries + on-demand LLVM compilation + `ensureSysroot`), `LeanEmscripten/Ports.lean` (all 26 ports + SHA-512 verification).
- `LeanEmscripten/Compile.lean`, `LeanEmscripten/Building.lean`, `LeanEmscripten/Emscript.lean`, `LeanEmscripten/Link.lean`, `LeanEmscripten/Driver/Emcc.lean`.

### Milestone 6: All 22 Companion CLI Tools (100% Pure Lean 4)
- `LeanEmscripten/Tools/Binutils.lean` (`emar`, `emranlib`, `emnm`, `emdwp`, `emstrip`, `emsize`, `emscan-deps`, `em-config`)
- `LeanEmscripten/Tools/BuildWrappers.lean` (`emconfigure`, `emmake`, `emcmake`)
- `LeanEmscripten/Tools/Embuilder.lean` (`embuilder`)
- `LeanEmscripten/Tools/WasmSourceMap.lean` (`wasm-sourcemap`)
- `LeanEmscripten/Tools/EmSymbolizer.lean` (`emsymbolizer`)
- `LeanEmscripten/Tools/FilePackager.lean` (`file_packager` with pure Lean LZ4 & SHA-256)
- `LeanEmscripten/Tools/WebIdlBinder.lean` (`webidl_binder`)
- `LeanEmscripten/Tools/Emrun.lean` (`emrun` on Lean 4.36 `Std.Http.Server`)
- `LeanEmscripten/Tools/Profiler.lean` (`emprofile`, `empath-split`, `gen_struct_info`)
- `LeanEmscripten/Main.lean` (Multicall dispatcher for all 22 tools)

### Milestone 7: Formal Proofs (`LeanEmscripten/Proofs.lean`) & Exhaustive Verification Suite
- Machine-checked Lean 4 theorems (zero `sorry`): unsigned/signed LEB128 round-trip, Base64-VLQ round-trip, LZ4 compress/decompress round-trip, memory alignment soundness, Wasm custom-section framing round-trip.
- `Tests/Main.lean` unit & property test suite covering every module.
- `scripts/verify_e2e.sh` differential E2E suite against upstream Emscripten 7.0.3 + `wasm-validate` + Node.js execution + **strict LLVM-only isolation test** (no Python, no Binaryen, no Node compiler scripts accessible to `lean-emscripten`).

---

## Verification Commands

```bash
lake build
bash scripts/install-bins.sh
lake env lean LeanEmscripten/Proofs.lean
lake exe lean-emscripten-test
bash scripts/verify_e2e.sh
```
