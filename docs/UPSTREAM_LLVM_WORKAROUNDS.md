# Upstream LLVM Workarounds & Temporary CI Checks

This document tracks upstream LLVM bugs that affect WebAssembly builds and any temporary CI checks kept outside `lean-emscripten` until upstream fixes land.

---

## Native Wasm EH Funclet Miscompiles (`check-eh-funclets.sh` — Temporary CI Check)

**Decision:** Intentionally kept as a temporary downstream CI check (`check-eh-funclets.sh`, originally from `lean4@qed64-wasm64` Patch 0040) rather than baked into `lean-emscripten`, because:
- Static `.wasm` inspection of `catch` pads for `unreachable` produces false positives on legitimate C++ (`abort()`, `std::terminate`, `noreturn` calls).
- Exact detection requires compiling every C++ `-fwasm-exceptions` translation unit twice (normal vs. `-mllvm -disable-cleanups`) and byte-comparing the `.o` outputs.

### Upstream Tracking Status (Last Verified: 2026-12-11)

| Upstream Issue / PR | Component | Status | Summary |
|---|---|---|---|
| [llvm/llvm-project#226286](https://github.com/llvm/llvm-project/issues/226286) | GVN Scalar PRE + WinEHPrepare | **OPEN** | Scalar PRE inserts a call into a `catchpad` without its `"funclet"` operand bundle; `WinEHPrepare` silently turns the handler into `unreachable`. |
| [llvm/llvm-project#229448](https://github.com/llvm/llvm-project/issues/229448) | JumpThreading + WinEHPrepare | **OPEN** | `duplicateCondBranchOnPHIIntoPred` with a `catchret` predecessor hits an assert in debug builds and silently miscompiles the catch handler in release builds (regression since LLVM 18). |
| [llvm/llvm-project#229465](https://github.com/llvm/llvm-project/pull/229465) | JumpThreading fix PR for `#229448` | **OPEN** (unmerged) | Upstream fix PR for `#229448`. |

### Retirement Checklist (Delete CI Check Once Fixed Upstream)

1. Confirm both `llvm/llvm-project#226286` and `llvm/llvm-project#229448` are **CLOSED / merged** and included in our pinned `emsdk` LLVM revision.
2. Re-run the positive controls (`gvn_a.cpp`, `jt.cpp`) against the upgraded LLVM toolchain to confirm normal vs. `-mllvm -disable-cleanups` object files are now identical (i.e., neither bug reproduces).
3. **Delete the temporary `check-eh-funclets.sh` CI check** and remove this section.
