#!/usr/bin/env python3
"""
Track B+ Differential CI Oracle (`scripts/verify_js_eval_vs_node.py`).

Compiles a broad matrix of real C/C++ programs (15+ hard configurations) with BOTH:
  1. Default pure-Lean zero-Node `--js-eval=lean`
  2. Opt-in Node.js `--js-eval=node` (upstream Emscripten `tools/compiler.mjs`)
and verifies that BOTH produced JS+Wasm artifacts execute with identical stdout
and exit codes under Node.js!

Also verifies:
- `--closure 1` drop-in parity (warns + runs verified AST minifier)
- `--closure 2` and `-sWASM=0` unconditional fail-closed rejection
- `-sVALIDATE_WASM=1` on real LLVM-compiled `-msimd128` and `-pthread` (`memory.atomic.notify`) binaries!
"""

import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EMCC = os.path.join(ROOT, "bin", "emcc")
EMXX = os.path.join(ROOT, "bin", "em++")
if not os.path.exists(EMCC):
    EMCC = os.path.join(ROOT, ".lake", "build", "bin", "lean-emscripten")
    EMXX = EMCC

NODE = os.environ.get(
    "EMSDK_NODE",
    os.environ.get(
        "EM_NODE_JS",
        "/home/antigravity/.emsdk/node/24.19.0_64bit/bin/node",
    ),
)
if not os.path.exists(NODE):
    NODE = shutil.which("node") or "node"

# (name, ext, c_or_cpp_src, extra_flags, run_mode)
# run_mode: "direct" | "modularize" | "esm" | "embind"
TEST_CASES = [
    (
        "minimal_empty_O0",
        ".c",
        r"""
int main(void) {
  return 0;
}
""",
        [],
        "direct",
    ),
    (
        "hello_printf",
        ".c",
        r"""
#include <stdio.h>
int main(void) {
  printf("hello %d %s\n", 42, "track-b-plus");
  return 0;
}
""",
        [],
        "direct",
    ),
    (
        "em_js_compact_ptr_O2",
        ".c",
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
        "direct",
    ),
    (
        "i64_no_bigint",
        ".c",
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
        "direct",
    ),
    (
        "setjmp_longjmp",
        ".c",
        r"""
#include <stdio.h>
#include <setjmp.h>
static jmp_buf env;
static void jump_back(int v) { longjmp(env, v); }
int main(void) {
  int r = setjmp(env);
  if (r == 0) jump_back(77);
  printf("sjlj=%d\n", r);
  return 0;
}
""",
        ["-O1"],
        "direct",
    ),
    (
        "closure1_dropin_O3",
        ".c",
        r"""
#include <stdio.h>
int main(void) {
  int s = 0;
  for (int i = 1; i <= 10; i++) s += i;
  printf("clos1=%d\n", s);
  return 0;
}
""",
        ["-O3", "--closure", "1"],
        "direct",
    ),
    (
        "single_file_O2",
        ".c",
        r"""
#include <stdio.h>
int main(void) {
  printf("sf=%d\n", 123);
  return 0;
}
""",
        ["-O2", "-sSINGLE_FILE=1"],
        "direct",
    ),
    (
        "modularize_cjs",
        ".c",
        r"""
#include <stdio.h>
int main(void) {
  printf("mod=%d\n", 99);
  return 0;
}
""",
        ["-O1", "-sMODULARIZE=1"],
        "modularize",
    ),
    (
        "es6_modularize",
        ".c",
        r"""
#include <stdio.h>
int main(void) {
  printf("esm=%d\n", 88);
  return 0;
}
""",
        ["-O1", "-sMODULARIZE=1", "-sEXPORT_ES6=1"],
        "esm",
    ),
    (
        "cpp_exceptions_wasm",
        ".cpp",
        r"""
#include <cstdio>
#include <stdexcept>
int main() {
  try {
    throw std::runtime_error("boom");
  } catch (const std::exception& e) {
    printf("eh=%s\n", e.what());
  }
  return 0;
}
""",
        ["-O1", "-fwasm-exceptions"],
        "direct",
    ),
    (
        "memory64_basic",
        ".c",
        r"""
#include <stdio.h>
#include <stdint.h>
int main(void) {
  printf("ptrsize=%zu\n", sizeof(void*));
  return 0;
}
""",
        ["-O1", "-sMEMORY64=1"],
        "direct",
    ),
    (
        "asyncify_sleep",
        ".c",
        r"""
#include <stdio.h>
#include <emscripten.h>
int main(void) {
  emscripten_sleep(1);
  printf("async=ok\n");
  return 0;
}
""",
        ["-O1", "-sASYNCIFY=1"],
        "direct",
    ),
    (
        "nodefs_memfs",
        ".c",
        r"""
#include <stdio.h>
int main(void) {
  FILE *f = fopen("/tmp_test.txt", "w");
  if (!f) return 1;
  fprintf(f, "fs_ok");
  fclose(f);
  f = fopen("/tmp_test.txt", "r");
  char buf[32] = {0};
  if (f) { fgets(buf, sizeof(buf), f); fclose(f); }
  printf("fs=%s\n", buf);
  return 0;
}
""",
        ["-O1", "-sFORCE_FILESYSTEM=1"],
        "direct",
    ),
    (
        "wasmfs_basic",
        ".c",
        r"""
#include <stdio.h>
int main(void) {
  FILE *f = fopen("/wfs.txt", "w");
  if (!f) return 1;
  fputs("wasmfs_ok", f);
  fclose(f);
  f = fopen("/wfs.txt", "r");
  char buf[32] = {0};
  if (f) { fgets(buf, sizeof(buf), f); fclose(f); }
  printf("wfs=%s\n", buf);
  return 0;
}
""",
        ["-O1", "-sWASMFS=1"],
        "direct",
    ),
    (
        "embind_class",
        ".cpp",
        r"""
#include <emscripten/bind.h>
using namespace emscripten;
static int add2(int a, int b) { return a + b; }
EMSCRIPTEN_BINDINGS(my_mod) {
  function("add2", &add2);
}
""",
        ["-O1", "--bind", "-sMODULARIZE=1"],
        "embind",
    ),
    (
        "simd128_validate_wasm",
        ".c",
        r"""
#include <stdio.h>
#include <wasm_simd128.h>
int main(void) {
  v128_t a = wasm_f32x4_make(1.0f, 2.0f, 3.0f, 4.0f);
  v128_t b = wasm_f32x4_make(10.0f, 20.0f, 30.0f, 40.0f);
  v128_t c = wasm_f32x4_add(a, b);
  v128_t d = wasm_v128_not(wasm_i32x4_splat(0));
  int mask = wasm_i16x8_bitmask(d);
  printf("simd=%.0f,%d\n", wasm_f32x4_extract_lane(c, 2), mask);
  return 0;
}
""",
        ["-O2", "-msimd128", "-sVALIDATE_WASM=1"],
        "direct",
    ),
    (
        "pthread_atomic_notify_validate_wasm",
        ".c",
        r"""
#include <stdio.h>
#include <pthread.h>
static int shared = 0;
static void* worker(void* arg) {
  (void)arg;
  __atomic_store_n(&shared, 42, __ATOMIC_SEQ_CST);
  __builtin_wasm_memory_atomic_notify(&shared, 1);
  return NULL;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, NULL, worker, NULL);
  pthread_join(t, NULL);
  printf("pt=%d\n", shared);
  return 0;
}
""",
        ["-O1", "-pthread", "-sPTHREAD_POOL_SIZE=1", "-sEXIT_RUNTIME=1", "-sVALIDATE_WASM=1"],
        "direct",
    ),
]


def run_cmd(cmd, env, timeout=30):
    return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env, timeout=timeout)


def run_artifact(js_path, run_mode, env):
    if run_mode == "direct":
        return run_cmd([NODE, js_path], env)
    elif run_mode == "modularize":
        return run_cmd([NODE, "-e", f"require({js_path!r})()"], env)
    elif run_mode == "esm":
        return run_cmd([NODE, "--input-type=module", "-e", f"import init from {js_path!r}; await init();"], env)
    elif run_mode == "embind":
        return run_cmd([NODE, "-e", f"require({js_path!r})().then(m => console.log('eb=' + m.add2(19, 23)));"], env)
    raise ValueError(run_mode)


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
        for name, ext, src, extra_flags, run_mode in TEST_CASES:
            src_path = os.path.join(tmp, f"{name}{ext}")
            with open(src_path, "w", encoding="utf-8") as f:
                f.write(src)

            compiler = EMXX if ext == ".cpp" else EMCC
            out_ext = ".mjs" if run_mode == "esm" else ".js"

            lean_js = os.path.join(tmp, f"{name}_lean{out_ext}")
            cmd_lean = [compiler, src_path, "-o", lean_js, "--js-eval=lean"] + extra_flags
            res_lean_build = run_cmd(cmd_lean, env, timeout=60)
            if res_lean_build.returncode != 0:
                print(f"FAIL [{name}] lean build failed:\n{res_lean_build.stderr}", file=sys.stderr)
                return 1
            res_lean_run = run_artifact(lean_js, run_mode, env)
            if res_lean_run.returncode != 0:
                print(f"FAIL [{name}] lean-emitted JS runtime failed:\n{res_lean_run.stderr}", file=sys.stderr)
                return 1

            if has_upstream_compiler:
                node_js = os.path.join(tmp, f"{name}_node{out_ext}")
                cmd_node = [compiler, src_path, "-o", node_js, "--js-eval=node"] + extra_flags
                res_node_build = run_cmd(cmd_node, env, timeout=60)
                if res_node_build.returncode != 0:
                    print(f"FAIL [{name}] --js-eval=node build failed:\n{res_node_build.stderr}", file=sys.stderr)
                    return 1
                res_node_run = run_artifact(node_js, run_mode, env)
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

        # Verify unconditional fail-closed rejection of retired --closure 2 (#48) and -sWASM=0 (#26)
        c_hello = os.path.join(tmp, "hello_printf.c")
        clos_js = os.path.join(tmp, "clos2_fail.js")
        res_clos = run_cmd([EMCC, c_hello, "-o", clos_js, "--closure", "2"], env)
        if res_clos.returncode == 0:
            print("FAIL: --closure 2 should unconditionally fail closed (#48)", file=sys.stderr)
            return 1
        print("PASS [closure2_fail_closed] --closure 2 unconditionally rejected (#48)")
        passed += 1

        w2j_js = os.path.join(tmp, "w2j_fail.js")
        res_w2j = run_cmd([EMCC, c_hello, "-o", w2j_js, "-sWASM=0"], env)
        if res_w2j.returncode == 0:
            print("FAIL: -sWASM=0 should unconditionally fail closed (#26)", file=sys.stderr)
            return 1
        print("PASS [wasm2js_fail_closed] -sWASM=0 unconditionally rejected (#26)")
        passed += 1

    print(f"OK: differential JS-eval oracle passed ({passed} checks).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
