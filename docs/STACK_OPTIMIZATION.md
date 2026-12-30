# Browser WebAssembly Stack Optimization & Elastic Linear Stack Guide

> **Interactive Visual Deep-Dive & Live Simulator:** See the companion GitHub Page ([`docs/index.html`](./index.html) / [live site](https://fawadha1der.github.io/lean-emscripten/)) for interactive diagrams, a step-by-step animated execution simulator (`sum`, mutual recursion, and cross-segment C++ exceptions), and our adversarial audit findings (`#57`–`#61`).

Web browsers give WebAssembly threads far smaller native call stacks than desktop OSes (~500–700 KiB in Chromium DedicatedWorkers, ~450 KiB in Safari WebKit, vs. 8 MiB on Linux/macOS). Deep recursive C/C++/runtime workloads that run effortlessly natively can hit V8/JavaScriptCore `RangeError: Maximum call stack size exceeded` in the browser.

`lean-emscripten` remains a **100% opt-in drop-in replacement for Emscripten** — with default flags, output matches upstream Emscripten behavior. When targeting constrained browser stacks, it provides **two composable, application-agnostic layers** that any C/C++ or language-runtime project can enable via standard `-s...` flags:

1. **Tier-1 Stack-Budget & Link-Safety Flags** (zero runtime overhead, minimal or negative binary size impact)
2. **Pure-Wasm Pthread-Safe Elastic Linear Stack (`-sELASTIC_STACK=1`)** (bounded native Wasm stack depth via per-pthread linear-memory frame spilling)

---

## 1. Tier-1 Stack-Budget & Link-Safety Flags (Recommended Baseline)

All flags are opt-in (`0` / empty by default):

| Flag | Purpose |
|---|---|
| `-sWASM_LOCAL_COLORING=1` | Liveness-based register/local coloring with 64-bit word-level translation validation (`verifyLocalColoring`). Shrinks native Wasm stack frame sizes by packing non-interfering locals into shared slots. |
| `-sWASM_TAIL_CALL=1` *(pair with `-mtail-call`)* | Enables Wasm tail-call codegen (`return_call` / `return_call_indirect`) so tail-recursive calls execute in $O(1)$ native stack space. |
| `-sWASM_TAIL_CALL_HOIST_SP=1` | Post-link shadow-stack epilogue hoisting: restores `__stack_pointer` before tail calls when no local address escapes, unlocking `return_call` promotion for C/C++ functions with stack-allocated temporaries. |
| `-sWASM_NO_INLINE_FUNCS=f1,f2,...` | Prevents the Wasm inliner from inlining named functions (supports `*` globs) into callers — keeping hot dispatch/trampoline frames compact without needing artificial JS exports. |
| `-sERROR_ON_SIGNATURE_MISMATCH=1` | Fails closed at link time if `wasm-ld` synthesized any `signature_mismatch:<name>` trap stub (instead of silently trapping at runtime). |
| `-sMIMALLOC_NEW_THROWS=1` *(with `-sMALLOC=mimalloc`)* | Patches Emscripten's mimalloc `operator new` override so out-of-memory runs `std::get_new_handler()` and throws `std::bad_alloc` instead of aborting. |

---

## 2. Elastic Linear Stack (`-sELASTIC_STACK=1`)

When non-tail recursion exceeds the browser's native call stack, `-sELASTIC_STACK=1` rewrites targeted recursive functions to run in bounded native segments (`-sELASTIC_STACK_SEGMENT_DEPTH=N`, default `128`), spilling activation frames into a dedicated private linear memory (`memory[spillMemIdx]`) — isolated per pthread and strictly disjoint from application heap `memory[0]` — with per-type private `RefSpillTable` side tables for `funcref`, `externref`, and `exnref` locals/parameters/results.

### Choosing a Deployment Mode

| Mode | Flags | Binary / Compile Impact | Best For |
|---|---|---|---|
| **Surgical Whitelist *(Recommended for large apps)*** | `-sELASTIC_STACK=1` `-sELASTIC_STACK_ONLY=pat1,pat2,...` | **`~0.2%` size**, negligible boot/runtime overhead outside targets | Large C++/Wasm codebases (10k–200k+ functions) with identifiable direct-call recursive engines (parsers, type checkers, evaluators, interpreters, solvers). |
| **Direct-SCC Whole Module** | `-sELASTIC_STACK=1` `-sELASTIC_STACK_IGNORE_INDIRECT=1` | Larger (`~1.5–2×` code on heavily recursive modules) | Medium codebases where direct recursion is spread across many subsystems and `call_indirect` is only used for non-recursive callbacks. |
| **Full Indirect-SCC** | `-sELASTIC_STACK=1` `-sELASTIC_STACK_MAX_TARGETS=N` | Fails closed if indirect SCC exceeds `N` (default `0` = unlimited) | Small/medium modules with mutually recursive `call_indirect` tables where every table target can be instrumented within budget. |

### Key Elastic Stack Flags & Introspection Intrinsics

- `-sELASTIC_STACK_ONLY=pat1,pat2,...`: Comma-separated symbol names or `*` globs. Short-circuits call-graph construction in $O(N)$ and sets root-table isolation automatically (preserving `return_call_indirect` tail calls with zero dead unwind wrappers even with default `ELASTIC_STACK_IGNORE_INDIRECT=0`).
  - **Pre-pass optimizer protection (`#61`)**: All names and `*` globs in `ELASTIC_STACK_ONLY` and `ELASTIC_STACK_EXCLUDE` are automatically protected from pre-pass inlining and duplicate-function merging at `-O2`/`-O3`/`-Oz` (`elasticProtectedNames`).
  - **Fail-closed glob-drift protection**: Every pattern in `ELASTIC_STACK_ONLY` must match **at least 1 eligible function** in the linked module; otherwise the link fails closed naming the exact unmatched pattern(s). Note that `wasm-ld` writes **demangled** C++ names to the Wasm `name` section by default unless `--no-demangle` is passed (e.g. `*my_ns::evaluator::*`).
- `-sELASTIC_STACK_EXCLUDE=pat1,pat2,...`: Exclude matching functions from instrumentation (also protected from pre-pass inlining).
- `-sELASTIC_STACK_SEGMENT_DEPTH=N` (default `128`): Native recursion depth per spilled segment before unwinding/rewinding.
- `-sELASTIC_STACK_MAX_BYTES=N` (default `67108864` / 64 MiB): Maximum spill linear memory per thread; traps cleanly via `unreachable` on exhaustion or `u32` wrap (never out-of-bounds memory corruption).
- `-sELASTIC_STACK_MAX_TARGETS=N` (default `0` = unlimited): Fails closed if auto-SCC target selection exceeds `N` functions when `N > 0`.
- `-sELASTIC_STACK_STATS=1`: Prints instrumentation summary (`instrumented K/N functions, spillMemIdx=..., depthIsoDirect=..., depthIsoIndirect=..., validated=true`) to stderr at link time.
- `-sELASTIC_STACK_INTRINSICS=1`: Links weak introspection getters (`__lean_emscripten_elastic_stack_bytes()`, `__lean_emscripten_elastic_stack_limit()`, `__lean_emscripten_elastic_stack_depth()`) rewritten at link time to live spill-memory globals (or `0` / configured limit when uninstrumented).

---

## 3. Architectural Boundaries & Hardened Soundness Guarantees

Understanding what Elastic Stack guarantees — and intentionally does **not** — rewrite keeps production deployments predictable:

1. **Trap-Safe Boundary Recovery (`#57`)**:
   - WebAssembly traps (`unreachable` on `ELASTIC_STACK_MAX_BYTES` exhaustion, integer division by zero, OOB memory accesses) bypass `try`/`catch_all`/`try_table`. Every `export_wrap` entry sanitizes stale runtime state (`gState`, `gDepth`, `gSegDepth`, `gIsLeaf`, `gAllowFastTable`, `gSp := argBufSize`, plus GC-nulling spilled `RefSpillTable` slots) before invoking the target, and `table_wrap` consumes a one-shot `gAllowFastTable` token set only at live instrumented `call_indirect` sites so a prior trap can never corrupt subsequent calls.
2. **Pass Ordering, Multi-Memory, All 8 Element Segments, Reference Types & Tail Calls (`#58`–`#61`)**:
   - **`EVAL_CTORS` ordering & Mem0 isolation (`#58`)**: `evalCtors` runs strictly *before* `applyElasticStackPass` inside `optimizeWasmModuleChecked`, and `CtorEval` itself fails closed on any non-zero memory index (`ctorInstrAllowsMem0Only`).
   - **Reference-typed signatures & direct Wasm 3.0 bytecode validation (`#59`)**: Targets and `call_indirect` signatures with `funcref`, `externref`, and `exnref` parameters/results are staged via private per-type `RefSpillTable` tables (with immediate GC nulling on load). Every rewritten target body and every generated trampoline/wrapper/helper is directly type-validated by `Wasm.Spec.validateFuncBody` inside `validateElasticModule`.
   - **All 8 Wasm `ElemSegment` forms & `tableInitExprs` (`#60`)**: `collectAddressTakenFuncs` scans all 8 structured element segment encodings (`activeFuncs`, `passiveFuncs`, `declarativeFuncs`, `activeTableFuncs`, `activeExprs`, `passiveExprs`, `declarativeExprs`, `activeTableExprs`), table initializer expressions, global initializers, and function bodies (`ref.func`).
   - **$O(1)$ target tail calls & per-memory `mem64` (`#61`)**: Self-recursive `return_call` stays native $O(1)$, cross-target `return_call` hops via a zero-push `gIsLeaf == 1` leaf-hop helper without growing spill memory, and `mem64` is tracked per memory index (`Nat → Bool`).
3. **Direct-call recursion vs. indirect closure-table dispatch**:
   - In `ELASTIC_STACK_ONLY` and `ELASTIC_STACK_IGNORE_INDIRECT=1` modes, `call_indirect` / `return_call_indirect` sites are depth-isolated rather than spilled across. In language runtimes that dispatch compiled closures through a huge shared `call_indirect` table, full indirect-SCC instrumentation pulls nearly every function in the binary into one SCC; surgical `ELASTIC_STACK_ONLY` avoids this by protecting the direct-call C++/Wasm engines while keeping closure-heavy code at full native speed.
4. **Emscripten C shadow stack (`-sSTACK_SIZE` / `-sDEFAULT_PTHREAD_STACK_SIZE`)**:
   - Elastic Stack bounds the **WebAssembly engine's native call stack**, not the C linear-memory shadow stack (`__stack_pointer`). Functions that allocate large stack buffers or hold address-taken locals across tens of thousands of frames still consume linear shadow-stack bytes up to `DEFAULT_PTHREAD_STACK_SIZE` (e.g. 8 MiB).
5. **Strict fail-closed incompatibilities**:
   - `-sELASTIC_STACK=1` explicitly fails closed at link time when combined with `-sASYNCIFY=1`, `-sWASM=0`, `-sSIDE_MODULE=1`, Emscripten JS exceptions (`-fexceptions` — use `-fwasm-exceptions`), JS `setjmp`/`longjmp` (`-sSUPPORT_LONGJMP=emscripten` — use `-sSUPPORT_LONGJMP=wasm`), typed function-reference calls (`call_ref`/`return_call_ref`), recursive auto-SCC cycles containing unspillable concrete WasmGC `(ref $t)` / `(ref null $t)` / `anyref` types (`findUnspillableCycleFuncs`, unless excluded via `ELASTIC_STACK_EXCLUDE` or scoped via `ELASTIC_STACK_ONLY`), unmatched `ELASTIC_STACK_ONLY` globs, or target counts exceeding `ELASTIC_STACK_MAX_TARGETS`.
6. **Zero lock-in / clean retireability**:
   - Because every pass is flag-gated at link time with zero source-code rewrites required, projects can remove `-sELASTIC_STACK=1` seamlessly once browsers ship native Wasm Stack Switching for pthreads.

---

## 4. Illustrative Real-World Benchmark (104 MiB Wasm64 + Pthreads + Wasm EH Workload)

Measured on a real-world large C++20/Wasm64 multi-threaded language runtime (`FawadHa1der/lean4@qed64-wasm64`, 171k functions, `MEMORY64=1`, `-pthread`, `-fwasm-exceptions`, mimalloc, served in Google Chrome 158 via QED64):

| Profile | Instrumented Funcs | Raw `.wasm` | Gzip-6 | V8 Compile | Chrome 158 Boot | Direct Kernel / Eval / 8-Pthread Deep Recursion | Warm Latency / Overhead |
|---|---:|---:|---:|---:|---:|---|---|
| **Tier-1 flags only** | `0` | `104.15 MiB` | `19.79 MiB` | `489 ms` | `14.1 s` | Hits browser stack guard / `RangeError` on deep `#eval` & pthreads | Baseline (`1.0×`) |
| **Surgical `-sELASTIC_STACK_ONLY`** *(2 engine namespace globs)* | **`96 / 171,495`** | **`104.35 MiB` (`+0.20 MiB`)** | **`19.84 MiB` (`+0.05 MiB`)** | **`503 ms`** | **`14.0 s`** | **Passes all deep kernel, `#eval` (8k), mutual (8k), C++ unwind, & 8-pthread tests** (incl. Safari `0.45 MiB` floor) | **`~1.0×`** (zero overhead outside targeted engines) |
| **Whole-module `IGNORE_INDIRECT=1`** | `14,370 / 171,495` | `199.82 MiB` | `34.42 MiB` | `959 ms` | `21.3 s` | Passes all deep kernel, `#eval`, C++ unwind, & 8-pthread tests (reduces available native stack for uninstrumented indirect closures) | `~1.6–2.2×` slower |

See [`docs/FORMAL_VERIFICATION.md`](./FORMAL_VERIFICATION.md) for the kernel-checked Lean 4 theorems backing `LocalColoring`, `TailCallOpt`, `ElasticStack`, and `Tier1Generic`, and run `bash scripts/verify_elastic_stack.sh` and `bash scripts/verify_tier1_generic.sh` to execute the standalone end-to-end verification suites.
