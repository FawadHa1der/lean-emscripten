# Implementation Plan: End-to-End Port of Emscripten to Lean 4 (`lean-emscripten`)

## Goal Description

Port the Emscripten compiler toolchain (targeting upstream **Emscripten 7.0.3** parity) end-to-end into **Lean 4 (`v4.36.0`)** with zero Python runtime dependency, zero shortcuts, formal proofs for core binary/encoding invariants, and differential end-to-end verification against upstream Emscripten across C, C++, WebAssembly, Node.js, Binaryen, and LLVM.

Emscripten's architecture separates cleanly into:
1. **External native backends** orchestrated by the driver: LLVM/Clang (`clang`, `clang++`, `wasm-ld`, `llvm-ar`, `llvm-ranlib`, `llvm-nm`, `llvm-objcopy`, `llvm-objdump`, `llvm-size`, `llvm-strip`, `llvm-dwarfdump`, `llvm-symbolizer`, `llvm-dwp`, `clang-scan-deps`), Binaryen (`wasm-opt`, `wasm-emscripten-finalize`, `wasm-metadce`, `wasm-ctor-eval`, `wasm2js`, `wasm-split`, `wasm-as`, `wasm-dis`), and Node.js.
2. **Emscripten's host toolchain & compiler engine (~27,000 lines of Python across 22 CLI entrypoints and 35 core modules)** — **100% ported to native compiled Lean 4**.
3. **Runtime assets & JS library compiler** (`system/` C/C++ sysroot sources, `src/lib/lib*.js` JS runtime libraries, `src/*.js` shell/preamble/postamble, `html/` templates):
   - Full upstream JS library compatibility is preserved by speaking the exact `settings.json` / `--symbols-only` / `//FORWARDED_DATA:` protocol with `dist/compiler.mjs` (and `dist/acorn-optimizer.mjs` for AST passes), so all 81 JS runtime libraries (`libfs`, `libwasi`, `libwebgl`, `libpthread`, `libembind`, `libwasmfs`, `libdylink`, etc.) and arbitrary user `--js-library` scripts execute faithfully.
   - In addition, `lean-emscripten` ships a **pure-Lean preprocessor** (`#if`/`#elif`/`#else`/`#endif`/`#include` + expression evaluation + `{{{ ... }}}`), **pure-Lean JS manipulation/HTML shell generation**, **pure-Lean Wasm binary parser/writer/metadata extractor**, **pure-Lean Source Map v3 VLQ engine**, **pure-Lean File Packager**, **pure-Lean WebIDL Binder**, **pure-Lean HTTP/1.1 `emrun` server** (via Lean 4.36 `Std.Http.Server`), AND a **pure-Lean standalone JS glue emitter** (`--pure-lean-js`) that produces runnable JS+Wasm output without invoking `dist/compiler.mjs` at all.

---

## Architecture Overview

```mermaid
flowchart TD
    CLI["bin/emcc, em++, emar, emsize, embuilder, emsymbolizer, file_packager, wasm-sourcemap, webidl_binder, emrun, ..."]
    CLI --> Main["LeanEmscripten.Main (Multicall Native Lean 4 Binary)"]

    subgraph L1["Layer 1: Core Infrastructure & Verified Encodings"]
        Config["Config & Sanity"]
        Diag["Diagnostics & Warnings"]
        Resp["ResponseFile & Utils"]
        Enc["LEB128 / Base64 / VLQ / SHA-1,256,512 (with Lean Proofs)"]
        Lock["Cache, FileLock & TempFiles"]
    end

    subgraph L2["Layer 2: Settings, Feature Matrix & CLI"]
        Settings["Settings (227 Public + 76 Internal + 85 Legacy)"]
        FM["FeatureMatrix (Browser/Node/Deno/Bun -> Wasm Features)"]
        Cmd["Cmdline Parser (GCC/Clang + -s + -jsD + OFormat)"]
    end

    subgraph L3["Layer 3: Pure Lean Wasm Binary & Metadata Engine"]
        WasmP["Wasm.Parser (All 14 Sections + name/dylink.0/target_features/sourceMappingURL)"]
        WasmW["Wasm.Writer (Custom Sections + Debug Stripping)"]
        Meta["Wasm.Metadata (EM_ASM, EM_JS, EM_LIB_DEPS, Embind, Passive memory.init)"]
    end

    subgraph L4["Layer 4: System Libraries & Ports"]
        SysLibs["SystemLibs (All 39 Libs + Variants + On-Demand Build + Sysroot)"]
        Ports["Ports (26 Official Ports + DAG + SHA-512 Fetch)"]
    end

    subgraph L5["Layer 5: Compile, Link, Emscript & Binaryen Pipeline"]
        Comp["Compile (clang/clang++ Driver)"]
        Link["Link (Full 10-Phase Orchestrator)"]
        Bld["Building (wasm-ld, #STUB, Binaryen, metadce, Acorn, Closure, wasm2js)"]
        Emscr["Emscript (finalize_wasm, JS glue, hooks, TSD)"]
        JS["Js.Preprocessor + Js.Manipulation + Js.PureJsGen + Html"]
    end

    subgraph L6["Layer 6: Companion CLI Tools (100% Pure Lean 4)"]
        Binutils["emar, emranlib, emnm, emdwp, emstrip, emsize, emscan-deps, em-config"]
        Wrappers["emconfigure, emmake, emcmake, embuilder"]
        DevTools["wasm-sourcemap, emsymbolizer, file_packager, webidl_binder, emrun, emprofile, empath-split, gen_struct_info"]
    end

    Main --> L1
    Main --> L2
    Main --> L5
    Main --> L6
    L5 --> L3
    L5 --> L4
    L6 --> L3
    L6 --> L4
```

### Key Design Decisions

- **Multicall Native Binary (`lean-emscripten`) + Symlinked `bin/*` Tools**: A single compiled native Lean 4 executable dispatches on `argv[0]` basename (or explicit first subcommand), with executable symlinks in `bin/` for all 22 Emscripten CLI tools (`emcc`, `em++`, `emar`, `emranlib`, `emnm`, `emdwp`, `emstrip`, `emsize`, `em-config`, `emconfigure`, `emmake`, `emcmake`, `embuilder`, `emscan-deps`, `emsymbolizer`, `file_packager`, `wasm-sourcemap`, `webidl_binder`, `emrun`, `emprofile`, `empath-split`, `gen_struct_info`).
- **Zero Python Runtime Guarantee**: No Python interpreter is ever invoked by `lean-emscripten`.
- **Zero External Lake Dependencies**: Built strictly on Lean 4.36.0's built-in `Init`, `Std`, and `Lean` libraries (`ByteArray`, `Std.Data.ByteSlice`, `Lean.Data.Json`, `Std.HashMap`, `Std.TreeMap`, `IO.FS.Handle.lock`, `Std.Http.Server`, `Std.Internal.Parsec`).

---

## Milestones & Proposed File Layout

### Milestone 0: Package Scaffolding & Build Layout
- `lakefile.toml` — Library `LeanEmscripten`, executable `lean-emscripten`, test executable `lean-emscripten-test`.
- `scripts/install-bins.sh` — Installs/updates all 22 executable symlinks in `bin/`.

### Milestone 1: Core Infrastructure, Verified Encodings & Config
- `LeanEmscripten/Version.lean` — Version & toolchain compatibility metadata (`7.0.3`).
- `LeanEmscripten/Encoding/Leb128.lean` — Unsigned & signed arbitrary-precision LEB128.
- `LeanEmscripten/Encoding/Base64.lean` — RFC 4648 Base64 + Emscripten UTF-8 `binaryEncode`.
- `LeanEmscripten/Encoding/Vlq.lean` — Source Map v3 Base64-VLQ encoder/decoder.
- `LeanEmscripten/Encoding/Hash.lean` — Pure Lean FIPS 180-4 SHA-1, SHA-256, and SHA-512.
- `LeanEmscripten/Diagnostics.lean` — All 20 warning categories, `-W*`/`-Wno-*`/`-Werror*`, color diagnostics.
- `LeanEmscripten/Utils.lean` — Path helpers, `shlexSplit`/`shlexJoin`, mangling, alignment, byte suffixes, magic checks, Levenshtein matching.
- `LeanEmscripten/ResponseFile.lean` — Recursive `@file` and `-Wl,@file` expansion & writer.
- `LeanEmscripten/FileLock.lean` & `LeanEmscripten/TempFiles.lean` — Native OS file locking & temp file / debug intermediate lifecycle.
- `LeanEmscripten/Config.lean` & `LeanEmscripten/Process.lean` — `.emscripten` discovery/parser, `EM_*` env overrides, LLVM/Binaryen/Node resolution, sanity checks, `ToolchainProfiler`, subprocess execution.

### Milestone 2: Feature Matrix, Settings Engine & Full CLI Parser
- `LeanEmscripten/FeatureMatrix.lean` — Browser/Node/Deno/Bun version matrix & Wasm feature gating.
- `LeanEmscripten/Settings.lean` — Full 388-attribute `SettingsManager` (227 public + 76 internal + 85 legacy), `settings.js`/`settings_internal.js` loader, compile-time lock, strict mode, all 36 incompatible pairs, delta JSON serialization.
- `LeanEmscripten/Cmdline.lean` — Full GCC/Clang + Emscripten CLI parser (`OFormat`, `EmccOptions`, `-O*`, `-g*`, `-s`, `-jsD`, `-Wl`, `-Xlinker`, SIMD, sanitizers, LTO, EH, packaging, early-exit flags).

### Milestone 3: Pure Lean WebAssembly Binary Engine & Metadata Extractor
- `LeanEmscripten/Wasm/Types.lean` — All Wasm binary enums & AST types (14 sections, opcodes, dylink.0, target_features, name).
- `LeanEmscripten/Wasm/Parser.lean` — Pure Lean binary `.wasm` parser for all standard & custom sections.
- `LeanEmscripten/Wasm/Writer.lean` — Pure Lean custom-section appending (`sourceMappingURL`, `external_debug_info`) & UTF-8-correct debug section stripping.
- `LeanEmscripten/Wasm/Metadata.lean` — Pure Lean port of `extract_metadata.py` (`EM_ASM`, `EM_JS`, `EM_LIB_DEPS`, `em_embind`, passive segment `__wasm_init_memory` scanner, `isOrigMainWrapper`, `hasEmptyCtors`, post-finalize `updateMetadata`).

### Milestone 4: Cache, All 39 System Libraries & Ports Manager
- `LeanEmscripten/Cache.lean` — Sysroot & variant directory layout, locked `cache.get`, `FROZEN_CACHE`, bounded 500-entry `getCachedFile`.
- `LeanEmscripten/SystemLibs.lean` — All 39 concrete system libraries with exact suffix ordering, `calculate()` link ordering, `--whole-archive` grouping, `ensureSysroot()`, and real on-demand C/C++ builds via `clang`/`llvm-ar`.
- `LeanEmscripten/Ports.lean` — All 26 official ports, option parsing (`port:k=v`), transitive dependency DAG, `EMCC_LOCAL_PORTS`, SHA-512 verification, fetch & atomic unpack.

### Milestone 5: Compilation, Linking, Emscript, JS/HTML & Binaryen Pipeline
- `LeanEmscripten/Compile.lean` — `clang`/`clang++` driver flags, SIMD macros, `separateLinkerFlags`, multi-input unique `.o` compilation.
- `LeanEmscripten/Js/Preprocessor.lean`, `LeanEmscripten/Js/Manipulation.lean`, `LeanEmscripten/Js/PureJsGen.lean` — Pure Lean `#if`/`#elif`/`#else`/`#endif`/`#include` + expression evaluator + `{{{ ... }}}`, JS manipulation & SPDX license handling, plus pure-Lean standalone JS+Wasm runtime emitter (`--pure-lean-js`).
- `LeanEmscripten/Building.lean` — `wasm-ld` flags & `#STUB` synthesis, Binaryen pipeline (`wasm-opt`, `wasm-emscripten-finalize`, `wasm-ctor-eval`, `wasm-metadce`, `wasm2js`, `wasm-split`), Acorn/Closure/JS optimizer, symbol maps, side DWARF, source maps.
- `LeanEmscripten/Emscript.lean` — `finalizeWasm`, metadata -> settings sync, `ASM_CONSTS`/`EM_JS`, `createModule` (`createSending`/`createReceiving`/`createReexports`/invoke & pointer wrappers), `AT*` hooks, cached `compiler.mjs` IPC, `.d.ts` generation.
- `LeanEmscripten/Html.lean` — Classic `shell.html` / `--shell-file` and `MINIMAL_RUNTIME` HTML shell emitter.
- `LeanEmscripten/Link.lean` & `LeanEmscripten/Driver/Emcc.lean` — Full 10-phase link/post-link pipeline across all Emscripten modes + `emcc`/`em++` entrypoint & `--reproduce`.

### Milestone 6: All Companion CLI Tools (100% Pure Lean 4)
- `LeanEmscripten/Tools/Binutils.lean` — `emar`, `emranlib`, `emnm`, `emdwp`, `emstrip`, `emsize`, `emscan-deps`, `em-config`.
- `LeanEmscripten/Tools/BuildWrappers.lean` — `emconfigure`, `emmake`, `emcmake`.
- `LeanEmscripten/Tools/Embuilder.lean` — `embuilder` (`build`, `clear`, `rebuild`, meta-targets, globs, `--lto`, `--pic`, `--wasm64`).
- `LeanEmscripten/Tools/WasmSourceMap.lean` — Pure Lean `wasm-sourcemap` (`llvm-dwarfdump` parser + Source Map v3 VLQ + binary strip/append).
- `LeanEmscripten/Tools/EmSymbolizer.lean` — Pure Lean `emsymbolizer` (DWARF / SourceMap / name / linking / symbolmap).
- `LeanEmscripten/Tools/FilePackager.lean` — Pure Lean `file_packager` (`--preload`, `--embed` `.s`/`.incbin` -> `.o`, `--exclude`, SHA-256 IDB cache, `.metadata`, `--depfile`, `--lz4`).
- `LeanEmscripten/Tools/WebIdlBinder.lean` — Pure Lean WebIDL lexer, parser, and C++/JS glue code generator.
- `LeanEmscripten/Tools/Emrun.lean` — Pure Lean `emrun` HTTP/1.1 + COOP/COEP + POST telemetry server (`Std.Http.Server`).
- `LeanEmscripten/Tools/Profiler.lean` — `emprofile`, `empath-split`, `gen_struct_info`.
- `LeanEmscripten/Main.lean` — Multicall CLI entrypoint.

### Milestone 7: Formal Verification (`LeanEmscripten/Proofs.lean`) & Exhaustive Verification Suite
- `LeanEmscripten/Proofs.lean` — Machine-checked Lean 4 theorems (zero `sorry`) for unsigned/signed LEB128 round-trip, Base64-VLQ round-trip, memory alignment soundness, and Wasm custom section framing round-trip.
- `Tests/Main.lean` — Unit & property test suite covering all subsystems.
- `scripts/verify_e2e.sh` — Comprehensive differential E2E verification suite against upstream Emscripten 7.0.3, `wasm-validate`, and Node.js across C, C++, exceptions, `EM_ASM`/`EM_JS`, `--js-library`, `.js`/`.mjs`/`.html`/`.wasm`/`SINGLE_FILE`/`MINIMAL_RUNTIME`, `MEMORY64`, `WASM_BIGINT=0`, `--preload-file`/`--embed-file`, `MAIN_MODULE`/`SIDE_MODULE`, `ASYNCIFY`, `WASM2JS`, `PTHREADS`, `EMBIND`, sourcemaps & symbolizer, `emconfigure`/`emmake`/`emcmake`/`embuilder`/`webidl_binder`/`emrun`, `--pure-lean-js`, and a strict zero-Python isolation check.

---

## Verification Commands

```bash
lake build
bash scripts/install-bins.sh
lake env lean LeanEmscripten/Proofs.lean
lake exe lean-emscripten-test
bash scripts/verify_e2e.sh
```
