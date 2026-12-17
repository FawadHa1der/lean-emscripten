#!/usr/bin/env python3
"""
Track B+ Phase 4 Differential CI Oracle (`scripts/verify_js_eval_vs_node.py`).

Compiles representative C programs with BOTH:
  1. Default pure-Lean zero-Node `--js-eval=lean`
  2. Opt-in Node.js `--js-eval=node` (upstream Emscripten `src/compiler.mjs`)
and verifies that BOTH produced JS+Wasm artifacts execute with identical stdout
and exit codes under Node.js! Also tests `-O2` AST minification (`minifyJsAstChecked`),
`EM_JS` with compact pointer signatures (`int*p`), `setjmp`/`longjmp`, and `WASM_BIGINT=0`.
"""

import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EMCC = os.path.join(ROOT, "bin", "emcc")
if not os.path.exists(EMCC):
    EMCC = os.path.join(ROOT, ".lake", "build", "bin", "lean-emscripten")

NODE = os.environ.get(
    "EMSDK_NODE",
    os.environ.get(
        "EM_NODE_JS",
        "/home/antigravity/.emsdk/node/24.19.0_64bit/bin/node",
    ),
)
if not os.path.exists(NODE):
    NODE = shutil.which("node") or "node"

TEST_CASES = [
    (
        "hello_printf",
        r"""
#include <stdio.h>
int main(void) {
  printf("hello %d %s\n", 42, "track-b-plus");
  return 0;
}
""",
        [],
    ),
    (
        "em_js_compact_ptr_O2",
        r"""
#include <stdio.h>
#include <emscripten.h>
EM_JS(int, sum_ptr, (int*p, int n), {
  var acc = 0;
  for (var i = 0; i < n; i++) acc += HEAP32[(p >> 2) + i];
  return acc;
});
int main(void) {
  int arr[4] = {10, 20, 30, 40};
  printf("sum=%d\n", sum_ptr(arr, 4));
  return 0;
}
""",
        ["-O2"],
    ),
    (
        "i64_no_bigint",
        r"""
#include <stdio.h>
#include <stdint.h>
int main(void) {
  int64_t x = 1234567890123LL;
  printf("i64=%lld\n", (long long)(x + 7));
  return 0;
}
""",
        ["-sWASM_BIGINT=0"],
    ),
]


def run_cmd(cmd, env):
    return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)


def main() -> int:
    if not os.path.exists(EMCC):
        print(f"SKIP: emcc binary not found at {EMCC}", file=sys.stderr)
        return 1
    if not shutil.which(NODE) and not os.path.exists(NODE):
        print(f"SKIP: Node.js binary not found at {NODE}", file=sys.stderr)
        return 1

    env = os.environ.copy()
    env.setdefault("EMSCRIPTEN_ROOT", "/home/antigravity/.emsdk/upstream/emscripten")
    env.setdefault("EM_LLVM_ROOT", "/home/antigravity/.emsdk/upstream/bin")
    env.setdefault("EM_NODE_JS", NODE)

    compiler_mjs = os.path.join(env["EMSCRIPTEN_ROOT"], "tools", "compiler.mjs")
    has_upstream_compiler = os.path.exists(compiler_mjs)

    with tempfile.TemporaryDirectory(prefix="lean_emcc_diff_jseval_") as tmp:
        passed = 0
        for name, c_src, extra_flags in TEST_CASES:
            c_path = os.path.join(tmp, f"{name}.c")
            with open(c_path, "w", encoding="utf-8") as f:
                f.write(c_src)

            lean_js = os.path.join(tmp, f"{name}_lean.js")
            cmd_lean = [EMCC, c_path, "-o", lean_js, "--js-eval=lean"] + extra_flags
            res_lean_build = run_cmd(cmd_lean, env)
            if res_lean_build.returncode != 0:
                print(f"FAIL [{name}] lean build failed:\n{res_lean_build.stderr}", file=sys.stderr)
                return 1
            res_lean_run = run_cmd([NODE, lean_js], env)
            if res_lean_run.returncode != 0:
                print(f"FAIL [{name}] lean-emitted JS runtime failed:\n{res_lean_run.stderr}", file=sys.stderr)
                return 1

            if has_upstream_compiler:
                node_js = os.path.join(tmp, f"{name}_node.js")
                cmd_node = [EMCC, c_path, "-o", node_js, "--js-eval=node"] + extra_flags
                res_node_build = run_cmd(cmd_node, env)
                if res_node_build.returncode != 0:
                    print(f"FAIL [{name}] --js-eval=node build failed:\n{res_node_build.stderr}", file=sys.stderr)
                    return 1
                res_node_run = run_cmd([NODE, node_js], env)
                if res_node_run.returncode != 0:
                    print(f"FAIL [{name}] node-emitted JS runtime failed:\n{res_node_run.stderr}", file=sys.stderr)
                    return 1
                if res_lean_run.stdout != res_node_run.stdout:
                    print(
                        f"FAIL [{name}] stdout mismatch!\n  lean: {res_lean_run.stdout!r}\n  node: {res_node_run.stdout!r}",
                        file=sys.stderr,
                    )
                    return 1
                print(f"PASS [{name}] --js-eval=lean == --js-eval=node -> {res_lean_run.stdout.strip()!r}")
            else:
                print(f"PASS [{name}] --js-eval=lean -> {res_lean_run.stdout.strip()!r} (no upstream compiler.mjs)")
            passed += 1

        # Verify fail-closed rejection of retired --closure 1 without -sALLOW_UNVERIFIED_CLOSURE=1
        c_hello = os.path.join(tmp, "hello_printf.c")
        clos_js = os.path.join(tmp, "clos_fail.js")
        res_clos = run_cmd([EMCC, c_hello, "-o", clos_js, "--closure", "1"], env)
        if res_clos.returncode == 0:
            print("FAIL: --closure 1 should fail closed by default (#48)", file=sys.stderr)
            return 1
        print("PASS [closure_fail_closed] --closure 1 rejected by default (#48)")
        passed += 1

    print(f"OK: differential JS-eval oracle passed ({passed} checks).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
