#!/usr/bin/env bash
set -uo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BIN="$REPO_ROOT/bin"
EMSDK_DIR="${EMSDK:-/home/antigravity/.emsdk}"
EMSCRIPTEN_DIR="${EMSCRIPTEN_ROOT:-$EMSDK_DIR/upstream/emscripten}"
UPSTREAM_EMCC="$EMSCRIPTEN_DIR/emcc"
UPSTREAM_EMXX="$EMSCRIPTEN_DIR/em++"
LLVM_BIN="${EM_LLVM_ROOT:-$EMSDK_DIR/upstream/bin}"
if [[ -n "${EMSDK_NODE:-}" && -x "${EMSDK_NODE}" ]]; then
  NODE_BIN="$EMSDK_NODE"
elif [[ -x "$EMSDK_DIR/node/24.19.0_64bit/bin/node" ]]; then
  NODE_BIN="$EMSDK_DIR/node/24.19.0_64bit/bin/node"
else
  NODE_BIN="$(command -v node)"
fi
WASM_VALIDATE="$(command -v wasm-validate)"

WORKDIR="$(mktemp -d /tmp/lean-emscripten-e2e.XXXXXX)"
trap 'rm -rf "$WORKDIR"' EXIT

PASS=0
FAIL=0
FAILED_TESTS=()

pass() {
  PASS=$((PASS + 1))
  printf '  \033[32mPASS\033[0m %s\n' "$1"
}

fail() {
  FAIL=$((FAIL + 1))
  FAILED_TESTS+=("$1: $2")
  printf '  \033[31mFAIL\033[0m %s (%s)\n' "$1" "$2"
}

run_check() {
  local name="$1"
  shift
  local out
  if out=$("$@" 2>&1); then
    pass "$name"
  else
    fail "$name" "$(printf '%s' "$out" | tail -n 8 | tr '\n' ' ')"
  fi
}

check_eq() {
  local name="$1"
  local actual="$2"
  local expected="$3"
  if [[ "$actual" == "$expected" ]]; then
    pass "$name"
  else
    fail "$name" "expected=[$expected] actual=[$actual]"
  fi
}

echo "=== Lean-Emscripten Exhaustive E2E Verification Suite ==="
echo "Repo: $REPO_ROOT"
echo "Workdir: $WORKDIR"

# ---------------------------------------------------------------------------
# 1. C & C++ Optimization Ladder + Differential Verification vs Upstream 7.0.3
# ---------------------------------------------------------------------------
echo ""
echo "[1/11] C & C++ Optimization Ladder + Differential Check vs Upstream Emscripten 7.0.3"
T1="$WORKDIR/t1"
mkdir -p "$T1"

cat > "$T1/bench.c" <<'EOF'
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <emscripten.h>

EM_JS(int, js_triple, (int x), { return x * 3; });

static int cmp_int(const void* a, const void* b) {
  return (*(const int*)a) - (*(const int*)b);
}

EMSCRIPTEN_KEEPALIVE int compute(int n) {
  int* arr = (int*)malloc(sizeof(int) * n);
  for (int i = 0; i < n; i++) arr[i] = (n - i) * 7;
  qsort(arr, n, sizeof(int), cmp_int);
  int sum = 0;
  for (int i = 0; i < n; i++) sum += arr[i];
  free(arr);
  return sum;
}

int main(int argc, char** argv) {
  int c = compute(6);
  int j = js_triple(c);
  int a = EM_ASM_INT({ return $0 + $1; }, j, argc);
  printf("c=%d j=%d a=%d argc=%d arg1=%s\n", c, j, a, argc, argc > 1 ? argv[1] : "none");
  return 0;
}
EOF

# Reference output from upstream Emscripten 7.0.3
if "$UPSTREAM_EMCC" -O2 "$T1/bench.c" -o "$T1/ref_c.js" 2>"$T1/ref_c.err"; then
  REF_C_OUT="$("$NODE_BIN" "$T1/ref_c.js" hello 2>&1)"
  pass "upstream reference C compile"
else
  REF_C_OUT="c=147 j=441 a=443 argc=2 arg1=hello"
  fail "upstream reference C compile" "$(cat "$T1/ref_c.err")"
fi

for OPT in -O0 -O1 -O2 -O3 -Os -Oz; do
  OUT_JS="$T1/lean_c_${OPT#-}.js"
  OUT_WASM="$T1/lean_c_${OPT#-}.wasm"
  if "$BIN/emcc" "$OPT" "$T1/bench.c" -o "$OUT_JS" >"$T1/c_${OPT#-}.log" 2>&1; then
    run_check "C $OPT wasm-validate" "$WASM_VALIDATE" "$OUT_WASM"
    LEAN_OUT="$("$NODE_BIN" "$OUT_JS" hello 2>&1)"
    check_eq "C $OPT matches upstream stdout" "$LEAN_OUT" "$REF_C_OUT"
  else
    fail "C $OPT compile" "$(tail -n 6 "$T1/c_${OPT#-}.log" | tr '\n' ' ')"
  fi
done

cat > "$T1/bench.cpp" <<'EOF'
#include <iostream>
#include <vector>
#include <map>
#include <string>
#include <numeric>

int main() {
  std::vector<int> v = {10, 20, 30, 40};
  int sum = std::accumulate(v.begin(), v.end(), 0);
  std::map<std::string, int> m;
  m["alpha"] = sum;
  m["beta"] = sum * 2;
  std::cout << "sum=" << m["alpha"] << " beta=" << m["beta"] << std::endl;
  return 0;
}
EOF

if "$UPSTREAM_EMXX" -O2 "$T1/bench.cpp" -o "$T1/ref_cpp.js" 2>"$T1/ref_cpp.err"; then
  REF_CPP_OUT="$("$NODE_BIN" "$T1/ref_cpp.js" 2>&1)"
  pass "upstream reference C++ compile"
else
  REF_CPP_OUT="sum=100 beta=200"
  fail "upstream reference C++ compile" "$(cat "$T1/ref_cpp.err")"
fi

for OPT in -O0 -O2; do
  OUT_JS="$T1/lean_cpp_${OPT#-}.js"
  OUT_WASM="$T1/lean_cpp_${OPT#-}.wasm"
  if "$BIN/em++" "$OPT" "$T1/bench.cpp" -o "$OUT_JS" >"$T1/cpp_${OPT#-}.log" 2>&1; then
    run_check "C++ $OPT wasm-validate" "$WASM_VALIDATE" "$OUT_WASM"
    LEAN_OUT="$("$NODE_BIN" "$OUT_JS" 2>&1)"
    check_eq "C++ $OPT matches upstream stdout" "$LEAN_OUT" "$REF_CPP_OUT"
  else
    fail "C++ $OPT compile" "$(tail -n 6 "$T1/cpp_${OPT#-}.log" | tr '\n' ' ')"
  fi
done

# ---------------------------------------------------------------------------
# 2. Multi-file Compilation + Static Archives (emar, emranlib, emnm, emsize, emstrip)
# ---------------------------------------------------------------------------
echo ""
echo "[2/11] Multi-file Compilation & Static Archives"
T2="$WORKDIR/t2"
mkdir -p "$T2"
cat > "$T2/a.c" <<'EOF'
int add_pair(int x, int y) { return x + y; }
EOF
cat > "$T2/b.c" <<'EOF'
int mul_pair(int x, int y) { return x * y; }
EOF
cat > "$T2/main.c" <<'EOF'
#include <stdio.h>
extern int add_pair(int, int);
extern int mul_pair(int, int);
int main() {
  printf("res=%d\n", add_pair(6, mul_pair(7, 5)));
  return 0;
}
EOF

run_check "emcc -c a.c" "$BIN/emcc" -O2 -c "$T2/a.c" -o "$T2/a.o"
run_check "emcc -c b.c" "$BIN/emcc" -O2 -c "$T2/b.c" -o "$T2/b.o"
run_check "emar rcs libmymath.a" "$BIN/emar" rcs "$T2/libmymath.a" "$T2/a.o" "$T2/b.o"
run_check "emranlib libmymath.a" "$BIN/emranlib" "$T2/libmymath.a"
NM_OUT="$("$BIN/emnm" "$T2/libmymath.a" 2>&1)"
if grep -q "add_pair" <<<"$NM_OUT" && grep -q "mul_pair" <<<"$NM_OUT"; then
  pass "emnm lists archive symbols"
else
  fail "emnm lists archive symbols" "$NM_OUT"
fi
run_check "emsize a.o" "$BIN/emsize" "$T2/a.o"
cp "$T2/a.o" "$T2/a_stripped.o"
run_check "emstrip a_stripped.o" "$BIN/emstrip" "$T2/a_stripped.o"
if "$BIN/emcc" -O2 "$T2/main.c" -L"$T2" -lmymath -o "$T2/app.js" >"$T2/link.log" 2>&1; then
  run_check "multi-file wasm-validate" "$WASM_VALIDATE" "$T2/app.wasm"
  check_eq "multi-file archive output" "$("$NODE_BIN" "$T2/app.js" 2>&1)" "res=41"
else
  fail "multi-file archive link" "$(tail -n 6 "$T2/link.log" | tr '\n' ' ')"
fi

# ---------------------------------------------------------------------------
# 3. Exceptions (-fwasm-exceptions, -fexceptions) & setjmp/longjmp
# ---------------------------------------------------------------------------
echo ""
echo "[3/11] Exceptions & Setjmp/Longjmp"
T3="$WORKDIR/t3"
mkdir -p "$T3"
cat > "$T3/eh.cpp" <<'EOF'
#include <iostream>
#include <stdexcept>
void boom(int x) {
  if (x > 0) throw std::runtime_error("boom_err");
}
int main() {
  try {
    boom(1);
    std::cout << "missed" << std::endl;
  } catch (const std::exception& e) {
    std::cout << "caught:" << e.what() << std::endl;
  }
  return 0;
}
EOF

if "$BIN/em++" -O2 -fwasm-exceptions "$T3/eh.cpp" -o "$T3/eh_wasm.js" >"$T3/eh_wasm.log" 2>&1; then
  run_check "wasm-exceptions wasm-validate" "$WASM_VALIDATE" --enable-exceptions "$T3/eh_wasm.wasm"
  check_eq "wasm-exceptions output" "$("$NODE_BIN" "$T3/eh_wasm.js" 2>&1)" "caught:boom_err"
else
  fail "wasm-exceptions compile" "$(tail -n 6 "$T3/eh_wasm.log" | tr '\n' ' ')"
fi

if "$BIN/em++" -O1 -fexceptions "$T3/eh.cpp" -o "$T3/eh_js.js" >"$T3/eh_js.log" 2>&1; then
  run_check "js-exceptions wasm-validate" "$WASM_VALIDATE" "$T3/eh_js.wasm"
  check_eq "js-exceptions output" "$("$NODE_BIN" "$T3/eh_js.js" 2>&1)" "caught:boom_err"
else
  fail "js-exceptions compile" "$(tail -n 6 "$T3/eh_js.log" | tr '\n' ' ')"
fi

cat > "$T3/sjlj.c" <<'EOF'
#include <stdio.h>
#include <setjmp.h>
static jmp_buf env;
void jump_back(int v) { longjmp(env, v); }
int main() {
  int r = setjmp(env);
  if (r == 0) {
    jump_back(77);
  } else {
    printf("jumped=%d\n", r);
  }
  return 0;
}
EOF

if "$BIN/emcc" -O1 -sSUPPORT_LONGJMP=emscripten "$T3/sjlj.c" -o "$T3/sjlj_em.js" >"$T3/sjlj_em.log" 2>&1; then
  run_check "sjlj=emscripten wasm-validate" "$WASM_VALIDATE" "$T3/sjlj_em.wasm"
  check_eq "sjlj=emscripten output" "$("$NODE_BIN" "$T3/sjlj_em.js" 2>&1)" "jumped=77"
else
  fail "sjlj=emscripten compile" "$(tail -n 6 "$T3/sjlj_em.log" | tr '\n' ' ')"
fi

if "$BIN/emcc" -O1 -sSUPPORT_LONGJMP=wasm "$T3/sjlj.c" -o "$T3/sjlj_wasm.js" >"$T3/sjlj_wasm.log" 2>&1; then
  run_check "sjlj=wasm wasm-validate" "$WASM_VALIDATE" --enable-exceptions "$T3/sjlj_wasm.wasm"
  check_eq "sjlj=wasm output" "$("$NODE_BIN" "$T3/sjlj_wasm.js" 2>&1)" "jumped=77"
else
  fail "sjlj=wasm compile" "$(tail -n 6 "$T3/sjlj_wasm.log" | tr '\n' ' ')"
fi

# ---------------------------------------------------------------------------
# 4. JS Interop, Custom --js-library, --pre-js/--post-js/--extern-pre/post-js
# ---------------------------------------------------------------------------
echo ""
echo "[4/11] JS Interop & Custom Hooks"
T4="$WORKDIR/t4"
mkdir -p "$T4"
cat > "$T4/lib_custom.js" <<'EOF'
addToLibrary({
  my_custom_add: function(a, b) {
    return a + b + 100;
  }
});
EOF
cat > "$T4/ext_pre.js" <<'EOF'
globalThis.__HOOK_LOG = ['ext_pre'];
EOF
cat > "$T4/pre.js" <<'EOF'
globalThis.__HOOK_LOG.push('pre');
EOF
cat > "$T4/post.js" <<'EOF'
globalThis.__HOOK_LOG.push('post');
EOF
cat > "$T4/ext_post.js" <<'EOF'
globalThis.__HOOK_LOG.push('ext_post');
EOF
cat > "$T4/interop.c" <<'EOF'
#include <stdio.h>
#include <emscripten.h>
extern int my_custom_add(int a, int b);
EMSCRIPTEN_KEEPALIVE int square(int x) { return x * x; }
int main() {
  printf("lib=%d\n", my_custom_add(5, 6));
  return 0;
}
EOF

if "$BIN/emcc" -O1 "$T4/interop.c" \
    --js-library "$T4/lib_custom.js" \
    --extern-pre-js "$T4/ext_pre.js" \
    --pre-js "$T4/pre.js" \
    --post-js "$T4/post.js" \
    --extern-post-js "$T4/ext_post.js" \
    -sEXPORTED_FUNCTIONS=_main,_square \
    -sEXPORTED_RUNTIME_METHODS=ccall,cwrap \
    -sMODULARIZE=1 \
    -o "$T4/interop.js" >"$T4/interop.log" 2>&1; then
  INTEROP_OUT="$("$NODE_BIN" -e "
    const createMod = require('$T4/interop.js');
    createMod().then(m => {
      const sq = m.cwrap('square', 'number', ['number']);
      console.log('ccall=' + m.ccall('square', 'number', ['number'], [9]) + ' cwrap=' + sq(7) + ' hooks=' + globalThis.__HOOK_LOG.join(','));
    });
  " 2>&1)"
  EXPECTED_INTEROP=$'lib=111\nccall=81 cwrap=49 hooks=ext_pre,ext_post,pre,post'
  if grep -q "lib=111" <<<"$INTEROP_OUT" && grep -q "ccall=81 cwrap=49" <<<"$INTEROP_OUT" && grep -q "ext_pre" <<<"$INTEROP_OUT" && grep -q "ext_post" <<<"$INTEROP_OUT"; then
    pass "JS interop (js-library + ccall/cwrap + pre/post/extern hooks)"
  else
    fail "JS interop output" "$INTEROP_OUT"
  fi
else
  fail "JS interop compile" "$(tail -n 6 "$T4/interop.log" | tr '\n' ' ')"
fi

# ---------------------------------------------------------------------------
# 5. Output Formats (.mjs, .html, MINIMAL_RUNTIME, STANDALONE_WASM, SINGLE_FILE)
# ---------------------------------------------------------------------------
echo ""
echo "[5/11] Output Formats (.mjs, .html, MINIMAL_RUNTIME, STANDALONE_WASM, SINGLE_FILE)"
T5="$WORKDIR/t5"
mkdir -p "$T5"
cat > "$T5/hello.c" <<'EOF'
#include <stdio.h>
#include <emscripten.h>
EMSCRIPTEN_KEEPALIVE int add10(int x) { return x + 10; }
int main() {
  printf("hi=%d\n", add10(32));
  return 0;
}
EOF

# 5a. ESM .mjs
if "$BIN/emcc" -O1 "$T5/hello.c" -sEXPORT_ES6=1 -sMODULARIZE=1 -sEXPORTED_FUNCTIONS=_main,_add10 -o "$T5/hello.mjs" >"$T5/mjs.log" 2>&1; then
  MJS_OUT="$("$NODE_BIN" --input-type=module -e "
    import factory from '$T5/hello.mjs';
    const m = await factory();
    console.log('add10=' + m._add10(5));
  " 2>&1)"
  if grep -q "hi=42" <<<"$MJS_OUT" && grep -q "add10=15" <<<"$MJS_OUT"; then
    pass ".mjs ES6 module dynamic import & call"
  else
    fail ".mjs ES6 module run" "$MJS_OUT"
  fi
else
  fail ".mjs compile" "$(tail -n 6 "$T5/mjs.log" | tr '\n' ' ')"
fi

# 5b. .html (default shell + custom --shell-file + MINIMAL_RUNTIME)
if "$BIN/emcc" -O1 "$T5/hello.c" -o "$T5/page.html" >"$T5/html.log" 2>&1; then
  if [[ -f "$T5/page.html" && -f "$T5/page.js" && -f "$T5/page.wasm" ]] && grep -q "page.js" "$T5/page.html"; then
    pass ".html traditional shell emission"
  else
    fail ".html traditional shell emission" "missing files or script tag"
  fi
else
  fail ".html compile" "$(tail -n 6 "$T5/html.log" | tr '\n' ' ')"
fi

cat > "$T5/custom_shell.html" <<'EOF'
<!doctype html><html><body><h1>CUSTOM_SHELL</h1>{{{ SCRIPT }}}</body></html>
EOF
if "$BIN/emcc" -O1 "$T5/hello.c" --shell-file "$T5/custom_shell.html" -o "$T5/custom.html" >"$T5/chtml.log" 2>&1; then
  if grep -q "CUSTOM_SHELL" "$T5/custom.html" && grep -q "custom.js" "$T5/custom.html"; then
    pass ".html custom --shell-file emission"
  else
    fail ".html custom --shell-file emission" "marker missing"
  fi
else
  fail ".html custom --shell-file compile" "$(tail -n 6 "$T5/chtml.log" | tr '\n' ' ')"
fi

if "$BIN/emcc" -O1 "$T5/hello.c" -sMINIMAL_RUNTIME=1 -o "$T5/minimal.html" >"$T5/mhtml.log" 2>&1; then
  if [[ -f "$T5/minimal.html" && -f "$T5/minimal.js" && -f "$T5/minimal.wasm" ]]; then
    pass ".html MINIMAL_RUNTIME emission"
  else
    fail ".html MINIMAL_RUNTIME emission" "missing output files"
  fi
else
  fail ".html MINIMAL_RUNTIME compile" "$(tail -n 6 "$T5/mhtml.log" | tr '\n' ' ')"
fi

# 5c. STANDALONE_WASM (.wasm command & --no-entry reactor)
cat > "$T5/reactor.c" <<'EOF'
#include <emscripten.h>
EMSCRIPTEN_KEEPALIVE int fib(int n) {
  int a = 0, b = 1;
  for (int i = 0; i < n; i++) { int t = a + b; a = b; b = t; }
  return a;
}
EOF
if "$BIN/emcc" -O2 "$T5/reactor.c" --no-entry -sSTANDALONE_WASM=1 -o "$T5/reactor.wasm" >"$T5/reactor.log" 2>&1; then
  run_check "STANDALONE_WASM reactor wasm-validate" "$WASM_VALIDATE" "$T5/reactor.wasm"
  REACT_OUT="$("$NODE_BIN" -e "
    const fs = require('fs');
    const buf = fs.readFileSync('$T5/reactor.wasm');
    WebAssembly.instantiate(buf, { wasi_snapshot_preview1: { proc_exit: ()=>{}, fd_write: ()=>0, fd_close: ()=>0, fd_seek: ()=>0 } }).then(({instance}) => {
      if (instance.exports._initialize) instance.exports._initialize();
      console.log('fib10=' + instance.exports.fib(10));
    });
  " 2>&1)"
  check_eq "STANDALONE_WASM reactor fib(10)=55" "$REACT_OUT" "fib10=55"
else
  fail "STANDALONE_WASM reactor compile" "$(tail -n 6 "$T5/reactor.log" | tr '\n' ' ')"
fi

# 5d. SINGLE_FILE=1
if "$BIN/emcc" -O1 "$T5/hello.c" -sSINGLE_FILE=1 -o "$T5/single.js" >"$T5/single.log" 2>&1; then
  if [[ ! -f "$T5/single.wasm" && -f "$T5/single.js" ]]; then
    check_eq "SINGLE_FILE=1 runs without .wasm" "$("$NODE_BIN" "$T5/single.js" 2>&1)" "hi=42"
  else
    fail "SINGLE_FILE=1" ".wasm still present or .js missing"
  fi
else
  fail "SINGLE_FILE=1 compile" "$(tail -n 6 "$T5/single.log" | tr '\n' ' ')"
fi

# ---------------------------------------------------------------------------
# 6. Memory & ABI Modes (ALLOW_MEMORY_GROWTH, INITIAL_MEMORY, MEMORY64, WASM_BIGINT=0, EVAL_CTORS, SAFE_HEAP)
# ---------------------------------------------------------------------------
echo ""
echo "[6/11] Memory & ABI Modes"
T6="$WORKDIR/t6"
mkdir -p "$T6"
cat > "$T6/grow.c" <<'EOF'
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main() {
  size_t sz = 24 * 1024 * 1024;
  unsigned char* p = (unsigned char*)malloc(sz);
  if (!p) { printf("OOM\n"); return 1; }
  p[0] = 11;
  p[sz - 1] = 22;
  printf("grown=%d,%d\n", p[0], p[sz - 1]);
  free(p);
  return 0;
}
EOF
if "$BIN/emcc" -O1 "$T6/grow.c" -sALLOW_MEMORY_GROWTH=1 -o "$T6/grow.js" >"$T6/grow.log" 2>&1; then
  run_check "ALLOW_MEMORY_GROWTH wasm-validate" "$WASM_VALIDATE" "$T6/grow.wasm"
  check_eq "ALLOW_MEMORY_GROWTH 24MB alloc" "$("$NODE_BIN" "$T6/grow.js" 2>&1)" "grown=11,22"
else
  fail "ALLOW_MEMORY_GROWTH compile" "$(tail -n 6 "$T6/grow.log" | tr '\n' ' ')"
fi

if "$BIN/emcc" -O1 "$T6/grow.c" -sINITIAL_MEMORY=32MB -o "$T6/init32.js" >"$T6/init32.log" 2>&1; then
  check_eq "INITIAL_MEMORY=32MB run" "$("$NODE_BIN" "$T6/init32.js" 2>&1)" "grown=11,22"
else
  fail "INITIAL_MEMORY=32MB compile" "$(tail -n 6 "$T6/init32.log" | tr '\n' ' ')"
fi

cat > "$T6/m64.c" <<'EOF'
#include <stdio.h>
int main() { printf("ptr_size=%zu\n", sizeof(void*)); return 0; }
EOF
if "$BIN/emcc" -O1 "$T6/m64.c" -sMEMORY64=1 -o "$T6/m64.js" >"$T6/m64.log" 2>&1; then
  run_check "MEMORY64 WebAssembly.validate (Node 24)" "$NODE_BIN" -e "const fs=require('fs'); if (!WebAssembly.validate(fs.readFileSync('$T6/m64.wasm'))) process.exit(1);"
  M64_OUT="$("$NODE_BIN" "$T6/m64.js" 2>&1)"
  check_eq "MEMORY64 sizeof(void*)=8" "$M64_OUT" "ptr_size=8"
else
  fail "MEMORY64 compile" "$(tail -n 6 "$T6/m64.log" | tr '\n' ' ')"
fi

cat > "$T6/i64.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
#include <emscripten.h>
EMSCRIPTEN_KEEPALIVE int64_t add64(int64_t a, int64_t b) { return a + b; }
int main() {
  printf("i64=%lld\n", (long long)add64(10000000000LL, 2345678901LL));
  return 0;
}
EOF
if "$BIN/emcc" -O1 "$T6/i64.c" -sWASM_BIGINT=0 -sEXPORTED_FUNCTIONS=_main,_add64 -o "$T6/i64.js" >"$T6/i64.log" 2>&1; then
  run_check "WASM_BIGINT=0 wasm-validate" "$WASM_VALIDATE" "$T6/i64.wasm"
  check_eq "WASM_BIGINT=0 legalized i64 output" "$("$NODE_BIN" "$T6/i64.js" 2>&1)" "i64=12345678901"
else
  fail "WASM_BIGINT=0 compile" "$(tail -n 6 "$T6/i64.log" | tr '\n' ' ')"
fi

cat > "$T6/ctor.cpp" <<'EOF'
#include <stdio.h>
static int g_val = 0;
struct Init { Init() { g_val = 1234; } };
static Init g_init;
int main() { printf("ctor=%d\n", g_val); return 0; }
EOF
if "$BIN/em++" -O2 "$T6/ctor.cpp" -sEVAL_CTORS=1 -o "$T6/ctor.js" >"$T6/ctor.log" 2>&1; then
  run_check "EVAL_CTORS=1 wasm-validate" "$WASM_VALIDATE" "$T6/ctor.wasm"
  check_eq "EVAL_CTORS=1 output" "$("$NODE_BIN" "$T6/ctor.js" 2>&1)" "ctor=1234"
else
  fail "EVAL_CTORS=1 compile" "$(tail -n 6 "$T6/ctor.log" | tr '\n' ' ')"
fi

if "$BIN/emcc" -O0 "$T5/hello.c" -sSAFE_HEAP=1 -o "$T6/safe.js" >"$T6/safe.log" 2>&1; then
  run_check "SAFE_HEAP=1 wasm-validate" "$WASM_VALIDATE" "$T6/safe.wasm"
  check_eq "SAFE_HEAP=1 run" "$("$NODE_BIN" "$T6/safe.js" 2>&1)" "hi=42"
else
  fail "SAFE_HEAP=1 compile" "$(tail -n 6 "$T6/safe.log" | tr '\n' ' ')"
fi

# ---------------------------------------------------------------------------
# 7. Virtual Filesystem (--preload-file, --embed-file, file_packager --lz4)
# ---------------------------------------------------------------------------
echo ""
echo "[7/11] Virtual Filesystem (Pure Lean file_packager)"
T7="$WORKDIR/t7"
mkdir -p "$T7/assets"
printf "Hello from Lean Virtual FS!" > "$T7/assets/msg.txt"
cat > "$T7/readfs.c" <<'EOF'
#include <stdio.h>
int main() {
  FILE* f = fopen("/data/msg.txt", "rb");
  if (!f) { printf("OPEN_FAIL\n"); return 1; }
  char buf[128] = {0};
  size_t n = fread(buf, 1, sizeof(buf) - 1, f);
  fclose(f);
  printf("read(%zu):%s\n", n, buf);
  return 0;
}
EOF

if "$BIN/emcc" -O1 "$T7/readfs.c" --preload-file "$T7/assets@/data" -o "$T7/preloaded.js" >"$T7/pre.log" 2>&1; then
  if [[ -f "$T7/preloaded.data" ]]; then
    check_eq "--preload-file reads VFS in Node" "$("$NODE_BIN" "$T7/preloaded.js" 2>&1)" "read(27):Hello from Lean Virtual FS!"
  else
    fail "--preload-file" "preloaded.data not created"
  fi
else
  fail "--preload-file compile" "$(tail -n 6 "$T7/pre.log" | tr '\n' ' ')"
fi

if "$BIN/emcc" -O1 "$T7/readfs.c" --embed-file "$T7/assets@/data" -o "$T7/embedded.js" >"$T7/emb.log" 2>&1; then
  if [[ ! -f "$T7/embedded.data" ]]; then
    check_eq "--embed-file reads VFS without .data" "$("$NODE_BIN" "$T7/embedded.js" 2>&1)" "read(27):Hello from Lean Virtual FS!"
  else
    fail "--embed-file" "unexpected .data file"
  fi
else
  fail "--embed-file compile" "$(tail -n 6 "$T7/emb.log" | tr '\n' ' ')"
fi

# Direct file_packager --lz4
printf "LZ4-COMPRESSED-VFS-PAYLOAD-%.0s" {1..40} > "$T7/assets/big.txt"
EXPECTED_BIG_LEN=$(wc -c < "$T7/assets/big.txt")
if "$BIN/file_packager" "$T7/lz4.data" --preload "$T7/assets/big.txt@/data/msg.txt" --js-output="$T7/lz4_pre.js" --lz4 >"$T7/lz4_fp.log" 2>&1; then
  if "$BIN/emcc" -O1 "$T7/readfs.c" --pre-js "$T7/lz4_pre.js" -sFORCE_FILESYSTEM=1 -o "$T7/lz4_app.js" >"$T7/lz4_cc.log" 2>&1; then
    LZ4_OUT="$("$NODE_BIN" "$T7/lz4_app.js" 2>&1)"
    if grep -q "LZ4-COMPRESSED-VFS-PAYLOAD-" <<<"$LZ4_OUT"; then
      pass "file_packager --lz4 roundtrip decompression in Node"
    else
      fail "file_packager --lz4 run" "$LZ4_OUT"
    fi
  else
    fail "file_packager --lz4 link" "$(tail -n 6 "$T7/lz4_cc.log" | tr '\n' ' ')"
  fi
else
  fail "file_packager --lz4 CLI" "$(cat "$T7/lz4_fp.log")"
fi

# ---------------------------------------------------------------------------
# 8. Dynamic Linking, Asyncify, Wasm2Js, Pthreads, Embind
# ---------------------------------------------------------------------------
echo ""
echo "[8/11] Dynamic Linking, Asyncify, Wasm2Js, Pthreads, Embind"
T8="$WORKDIR/t8"
mkdir -p "$T8"

cat > "$T8/side.c" <<'EOF'
#include <emscripten.h>
EMSCRIPTEN_KEEPALIVE int side_add(int a, int b) { return a + b + 1000; }
EOF
cat > "$T8/main_dl.c" <<'EOF'
#include <stdio.h>
#include <dlfcn.h>
int main(void) {
  void *h = dlopen("side.wasm", RTLD_NOW);
  if (!h) { printf("dlopen_err=%s\n", dlerror()); return 1; }
  int (*fn)(int, int) = (int(*)(int,int))dlsym(h, "side_add");
  if (!fn) { printf("dlsym_err=%s\n", dlerror()); return 1; }
  printf("dl=%d\n", fn(15, 27));
  return 0;
}
EOF
if "$BIN/emcc" -O1 "$T8/side.c" -sSIDE_MODULE=1 -o "$T8/side.wasm" >"$T8/side.log" 2>&1; then
  if grep -a -q "dylink.0" "$T8/side.wasm"; then
    pass "SIDE_MODULE=1 emits valid dylink.0 custom section"
  else
    fail "SIDE_MODULE=1" "dylink.0 section missing"
  fi
  if "$BIN/emcc" -O1 -sMAIN_MODULE=1 "$T8/main_dl.c" --preload-file "$T8/side.wasm@/side.wasm" -o "$T8/main_dl.js" >"$T8/main_dl.log" 2>&1; then
    check_eq "MAIN_MODULE+SIDE_MODULE live dlopen/dlsym in Node" "$("$NODE_BIN" "$T8/main_dl.js" 2>&1)" "dl=1042"
  else
    fail "MAIN_MODULE compile" "$(tail -n 6 "$T8/main_dl.log" | tr '\n' ' ')"
  fi
else
  fail "SIDE_MODULE=1 compile" "$(tail -n 6 "$T8/side.log" | tr '\n' ' ')"
fi

if "$BIN/emcc" -O1 "$T5/hello.c" -sASYNCIFY=1 -o "$T8/async.js" >"$T8/async.log" 2>&1; then
  run_check "ASYNCIFY=1 wasm-validate" "$WASM_VALIDATE" "$T8/async.wasm"
  check_eq "ASYNCIFY=1 runs in Node" "$("$NODE_BIN" "$T8/async.js" 2>&1)" "hi=42"
else
  fail "ASYNCIFY=1 compile" "$(tail -n 6 "$T8/async.log" | tr '\n' ' ')"
fi

cat > "$T8/rich_w2j.c" <<'EOF'
#include <stdio.h>
#include <stdlib.h>
int fact(int n) { return n <= 1 ? 1 : n * fact(n - 1); }
int dispatch(int k) {
  switch (k) {
    case 0: return 10;
    case 1: return 20;
    case 2: return 30;
    case 3: return 40;
    case 4: return 50;
    default: return -1;
  }
}
int main(void) {
  int *arr = (int*)malloc(5 * sizeof(int));
  int sum = 0;
  for (int i = 0; i < 5; i++) { arr[i] = dispatch(i); sum += arr[i]; }
  free(arr);
  printf("w2j_rich=%d,%d\n", fact(5), sum);
  return 0;
}
EOF
if ! "$BIN/emcc" -O1 "$T8/rich_w2j.c" -sWASM=0 -o "$T8/w2j_blocked.js" >"$T8/w2j_blocked.log" 2>&1 \
    && grep -q "ALLOW_UNVERIFIED_WASM2JS" "$T8/w2j_blocked.log"; then
  pass "Track B+ bare -sWASM=0 fails closed without -sALLOW_UNVERIFIED_WASM2JS=1"
else
  fail "Track B+ bare -sWASM=0 fail-closed" "$(tail -n 4 "$T8/w2j_blocked.log" | tr '\n' ' ')"
fi
if "$BIN/emcc" -O1 "$T8/rich_w2j.c" -sWASM=0 -sALLOW_UNVERIFIED_WASM2JS=1 -o "$T8/w2j.js" >"$T8/w2j.log" 2>&1; then
  if [[ ! -f "$T8/w2j.wasm" && -f "$T8/w2j.js" ]]; then
    check_eq "WASM=0 (Wasm2Js) rich printf+malloc+switch+recursion without .wasm" "$("$NODE_BIN" "$T8/w2j.js" 2>&1)" "w2j_rich=120,150"
  else
    fail "WASM=0" ".wasm still present or .js missing"
  fi
else
  fail "WASM=0 compile" "$(tail -n 6 "$T8/w2j.log" | tr '\n' ' ')"
fi

cat > "$T8/pt.c" <<'EOF'
#include <stdio.h>
#include <pthread.h>
void* worker(void* arg) { return (void*)((long)arg + 1); }
int main() {
  pthread_t t;
  pthread_create(&t, NULL, worker, (void*)41);
  void* res = NULL;
  pthread_join(t, &res);
  printf("pt=%ld\n", (long)res);
  return 0;
}
EOF
if "$BIN/emcc" -O1 -pthread -sPTHREAD_POOL_SIZE=2 -sEXIT_RUNTIME=1 "$T8/pt.c" -o "$T8/pt.js" >"$T8/pt.log" 2>&1; then
  run_check "pthreads wasm-validate --enable-threads" "$WASM_VALIDATE" --enable-threads "$T8/pt.wasm"
  check_eq "pthreads live pthread_create+pthread_join in Node 24" "$(timeout 15 "$NODE_BIN" "$T8/pt.js" 2>&1)" "pt=42"
else
  fail "pthreads compile" "$(tail -n 6 "$T8/pt.log" | tr '\n' ' ')"
fi

cat > "$T8/embind_test.cpp" <<'EOF'
#include <emscripten/bind.h>
using namespace emscripten;
int lerp_int(int a, int b) { return (a + b) / 2; }
class Box {
  int val_;
public:
  Box(int v) : val_(v) {}
  int getVal() const { return val_; }
  void setVal(int v) { val_ = v; }
  int scale(int k) const { return val_ * k; }
  static int magic() { return 7; }
};
EMSCRIPTEN_BINDINGS(my_module) {
  function("lerpInt", &lerp_int);
  class_<Box>("Box")
    .constructor<int>()
    .property("val", &Box::getVal, &Box::setVal)
    .function("scale", &Box::scale)
    .class_function("magic", &Box::magic);
}
EOF
if "$BIN/em++" -O1 --bind "$T8/embind_test.cpp" -sMODULARIZE=1 -o "$T8/embind.js" >"$T8/embind.log" 2>&1; then
  run_check "embind wasm-validate" "$WASM_VALIDATE" "$T8/embind.wasm"
  EMB_OUT="$("$NODE_BIN" -e "
    const mod = require('$T8/embind.js');
    mod().then(m => {
      const b = new m.Box(3);
      b.val = b.val + 3;
      const r = b.scale(m.Box.magic());
      b.delete();
      console.log('lerp=' + m.lerpInt(10, 30) + ',box=' + r);
    });
  " 2>&1)"
  check_eq "embind function + C++ class (ctor/prop/method/static/delete)" "$EMB_OUT" "lerp=20,box=42"
else
  fail "embind compile" "$(tail -n 6 "$T8/embind.log" | tr '\n' ' ')"
fi

# 8b. MEMORY64=2 Pure Lean lowering -> wasm32 wasm-validate + Node run
cat > "$T8/m64_2.c" <<'EOF'
#include <stdio.h>
int main(void) { printf("m64_2_ptr=%zu\n", sizeof(void*)); return 0; }
EOF
if "$BIN/emcc" -O1 -sMEMORY64=2 "$T8/m64_2.c" -o "$T8/m64_2.js" >"$T8/m64_2.log" 2>&1; then
  run_check "MEMORY64=2 lowered module passes wasm32 wasm-validate" "$WASM_VALIDATE" "$T8/m64_2.wasm"
  check_eq "MEMORY64=2 lowered module executes in Node" "$("$NODE_BIN" "$T8/m64_2.js" 2>&1)" "m64_2_ptr=8"
else
  fail "MEMORY64=2 compile" "$(tail -n 6 "$T8/m64_2.log" | tr '\n' ' ')"
fi

# 8c. EMULATE_FUNCTION_POINTER_CASTS=1 (fpcast-emu) live mismatched casts
cat > "$T8/fpcast.c" <<'EOF'
#include <stdio.h>
int target(int a, int b, int c) { return a * 10 + b + c; }
typedef int (*one_arg_fn)(int);
typedef void (*void_fn)(int, int);
int main(void) {
  volatile one_arg_fn f1 = (one_arg_fn)(void*)target;
  int r = f1(4);
  volatile void_fn f2 = (void_fn)(void*)target;
  f2(3, 5);
  printf("fpcast=%d\n", r);
  return 0;
}
EOF
if "$BIN/emcc" -O1 -sEMULATE_FUNCTION_POINTER_CASTS=1 "$T8/fpcast.c" -o "$T8/fpcast.js" >"$T8/fpcast.log" 2>&1; then
  run_check "fpcast-emu wasm-validate" "$WASM_VALIDATE" "$T8/fpcast.wasm"
  check_eq "fpcast-emu mismatched fn ptr calls in Node" "$("$NODE_BIN" "$T8/fpcast.js" 2>&1)" "fpcast=40"
else
  fail "fpcast-emu compile" "$(tail -n 6 "$T8/fpcast.log" | tr '\n' ' ')"
fi

# 8d. --emit-minification-map + live execution
if "$BIN/emcc" -O2 "$T5/hello.c" --emit-minification-map "$T8/hello.min.map" -o "$T8/hello_min.js" >"$T8/min.log" 2>&1; then
  if [[ -s "$T8/hello.min.map" ]] && grep -q ":main" "$T8/hello.min.map"; then
    pass "--emit-minification-map generated non-empty mapping"
  else
    fail "--emit-minification-map" "missing :main entry"
  fi
  check_eq "minified Wasm+JS runs in Node" "$("$NODE_BIN" "$T8/hello_min.js" 2>&1)" "hi=42"
else
  fail "--emit-minification-map compile" "$(tail -n 6 "$T8/min.log" | tr '\n' ' ')"
fi

# 8e. MODULARIZE=instance ESM mode
cat > "$T8/inst.c" <<'EOF'
#include <emscripten.h>
EMSCRIPTEN_KEEPALIVE int triple(int x) { return x * 3; }
EOF
if "$BIN/emcc" -O1 "$T8/inst.c" --no-entry -sMODULARIZE=instance -sEXPORTED_FUNCTIONS=_triple -o "$T8/inst.mjs" >"$T8/inst.log" 2>&1; then
  cat > "$T8/run_inst.mjs" <<EOF
import init, { _triple } from '$T8/inst.mjs';
await init();
console.log('inst=' + _triple(14));
EOF
  check_eq "MODULARIZE=instance ESM import & call" "$("$NODE_BIN" "$T8/run_inst.mjs" 2>&1)" "inst=42"
else
  fail "MODULARIZE=instance compile" "$(tail -n 6 "$T8/inst.log" | tr '\n' ' ')"
fi

# 8f. -flto=thin and -flto=full
cat > "$T8/lto_a.c" <<'EOF'
int lto_helper(int x) { return x * 2 + 1; }
EOF
cat > "$T8/lto_b.c" <<'EOF'
#include <stdio.h>
extern int lto_helper(int x);
int main(void) { printf("lto=%d\n", lto_helper(20)); return 0; }
EOF
if "$BIN/emcc" -O2 -flto=thin "$T8/lto_a.c" "$T8/lto_b.c" -o "$T8/lto_thin.js" >"$T8/lto_thin.log" 2>&1; then
  check_eq "-flto=thin live execution" "$("$NODE_BIN" "$T8/lto_thin.js" 2>&1)" "lto=41"
else
  fail "-flto=thin compile" "$(tail -n 6 "$T8/lto_thin.log" | tr '\n' ' ')"
fi
if "$BIN/emcc" -O2 -flto=full "$T8/lto_a.c" "$T8/lto_b.c" -o "$T8/lto_full.js" >"$T8/lto_full.log" 2>&1; then
  check_eq "-flto=full live execution" "$("$NODE_BIN" "$T8/lto_full.js" 2>&1)" "lto=41"
else
  fail "-flto=full compile" "$(tail -n 6 "$T8/lto_full.log" | tr '\n' ' ')"
fi

# 8g. SIMD (-msimd128 + -msse2 <emmintrin.h>)
cat > "$T8/simd.c" <<'EOF'
#include <stdio.h>
#include <emmintrin.h>
int main(void) {
  __m128i a = _mm_set_epi32(10, 20, 30, 40);
  __m128i b = _mm_set_epi32(1, 2, 3, 4);
  __m128i c = _mm_add_epi32(a, b);
  int out[4];
  _mm_storeu_si128((__m128i*)out, c);
  printf("simd=%d,%d,%d,%d\n", out[0], out[1], out[2], out[3]);
  return 0;
}
EOF
if "$BIN/emcc" -O2 -msimd128 -msse2 "$T8/simd.c" -o "$T8/simd.js" >"$T8/simd.log" 2>&1; then
  run_check "SIMD wasm-validate" "$WASM_VALIDATE" "$T8/simd.wasm"
  check_eq "SIMD -msimd128 -msse2 vector addition in Node" "$("$NODE_BIN" "$T8/simd.js" 2>&1)" "simd=44,33,22,11"
else
  fail "SIMD compile" "$(tail -n 6 "$T8/simd.log" | tr '\n' ' ')"
fi

# 8h. SAFE_HEAP live null-dereference trap (both Wasm + JS checks!)
cat > "$T8/null_deref.c" <<'EOF'
#include <stdio.h>
int main(void) {
  volatile int *p = (volatile int*)0;
  printf("%d\n", *p);
  return 0;
}
EOF
if "$BIN/emcc" -O0 -sSAFE_HEAP=1 "$T8/null_deref.c" -o "$T8/null_deref.js" >"$T8/null_deref.log" 2>&1; then
  ND_OUT="$("$NODE_BIN" "$T8/null_deref.js" 2>&1 || true)"
  if grep -qi "segmentation fault" <<<"$ND_OUT"; then
    pass "SAFE_HEAP=1 catches real null-pointer dereference live in Node"
  else
    fail "SAFE_HEAP null trap" "$ND_OUT"
  fi
else
  fail "SAFE_HEAP null_deref compile" "$(tail -n 6 "$T8/null_deref.log" | tr '\n' ' ')"
fi

# 8i. EMCC_LOCAL_PORTS build + link + run
mkdir -p "$T8/myport/include" "$T8/myport/src"
cat > "$T8/myport/include/myport.h" <<'EOF'
int myport_compute(int x);
EOF
cat > "$T8/myport/src/myport.c" <<'EOF'
#include "myport.h"
int myport_compute(int x) { return x * 6; }
EOF
cat > "$T8/use_port.c" <<'EOF'
#include <stdio.h>
#include <myport.h>
int main(void) { printf("port=%d\n", myport_compute(7)); return 0; }
EOF
if EMCC_LOCAL_PORTS="myport=$T8/myport" "$BIN/emcc" "$T8/use_port.c" --use-port=myport -o "$T8/use_port.js" >"$T8/port.log" 2>&1; then
  check_eq "EMCC_LOCAL_PORTS build+link+run in Node" "$("$NODE_BIN" "$T8/use_port.js" 2>&1)" "port=42"
else
  fail "EMCC_LOCAL_PORTS compile" "$(tail -n 6 "$T8/port.log" | tr '\n' ' ')"
fi

# ---------------------------------------------------------------------------
# 9. Debug, Symbols & All Companion CLI Tools
# ---------------------------------------------------------------------------
echo ""
echo "[9/11] Debug, Symbols & All Companion CLI Tools"
T9="$WORKDIR/t9"
mkdir -p "$T9"

# 9a. -gsource-map, --emit-symbol-map, --emit-tsd, emsymbolizer across ALL 4 modes verifying C symbol name!
cat > "$T9/sym.c" <<'EOF'
#include <stdio.h>
__attribute__((noinline)) int my_unique_target_fn(int x) { return x * 3 + 7; }
int main(void) { printf("%d\n", my_unique_target_fn(10)); return 0; }
EOF
if "$BIN/emcc" -g -gsource-map --emit-symbol-map --emit-tsd "$T9/dbg.d.ts" "$T9/sym.c" -o "$T9/dbg.js" >"$T9/dbg.log" 2>&1; then
  if [[ -f "$T9/dbg.wasm.map" && -f "$T9/dbg.js.symbols" && -f "$T9/dbg.d.ts" ]]; then
    pass "-gsource-map + --emit-symbol-map + --emit-tsd generated artifacts"
  else
    fail "debug artifacts" "missing .wasm.map, .symbols, or .d.ts"
  fi
  SYM_OFF="$("$LLVM_BIN/llvm-objdump" -d "$T9/dbg.wasm" | awk '/<my_unique_target_fn>:/{f=1; next} f && /^[[:space:]]*[0-9a-f]+:/{gsub(/:/, "", $1); print "0x"$1; exit}')"
  SYM_DWARF="$("$BIN/emsymbolizer" -s dwarf "$T9/dbg.wasm" "$SYM_OFF" 2>&1 || true)"
  SYM_SMAP="$("$BIN/emsymbolizer" -s sourcemap -f "$T9/dbg.wasm.map" "$T9/dbg.wasm" "$SYM_OFF" 2>&1 || true)"
  SYM_NAMES="$("$BIN/emsymbolizer" -s names "$T9/dbg.wasm" "$SYM_OFF" 2>&1 || true)"
  SYM_SYMM="$("$BIN/emsymbolizer" -s symbolmap -f "$T9/dbg.js.symbols" "$T9/dbg.wasm" "$SYM_OFF" 2>&1 || true)"
  grep -q "my_unique_target_fn" <<<"$SYM_DWARF" && pass "emsymbolizer -s dwarf resolved my_unique_target_fn" || fail "emsymbolizer -s dwarf" "$SYM_DWARF"
  grep -q "my_unique_target_fn" <<<"$SYM_SMAP" && grep -q "sym.c:2" <<<"$SYM_SMAP" && pass "emsymbolizer -s sourcemap resolved my_unique_target_fn & sym.c:2" || fail "emsymbolizer -s sourcemap" "$SYM_SMAP"
  grep -q "my_unique_target_fn" <<<"$SYM_NAMES" && pass "emsymbolizer -s names resolved my_unique_target_fn" || fail "emsymbolizer -s names" "$SYM_NAMES"
  grep -q "my_unique_target_fn" <<<"$SYM_SYMM" && pass "emsymbolizer -s symbolmap resolved my_unique_target_fn" || fail "emsymbolizer -s symbolmap" "$SYM_SYMM"
else
  fail "-gsource-map compile" "$(tail -n 6 "$T9/dbg.log" | tr '\n' ' ')"
fi

# 9b. -gseparate-dwarf
if "$BIN/emcc" -g -gseparate-dwarf="$T9/sep.debug.wasm" "$T5/hello.c" -o "$T9/sep.js" >"$T9/sep.log" 2>&1; then
  if [[ -f "$T9/sep.debug.wasm" ]] && grep -a -q "external_debug_info" "$T9/sep.wasm"; then
    pass "-gseparate-dwarf emitted .debug.wasm & external_debug_info section"
  else
    fail "-gseparate-dwarf" "missing debug.wasm or external_debug_info"
  fi
else
  fail "-gseparate-dwarf compile" "$(tail -n 6 "$T9/sep.log" | tr '\n' ' ')"
fi

# 9c. em-config
EC_LLVM="$("$BIN/em-config" LLVM_ROOT 2>&1)"
if [[ -d "$EC_LLVM" ]]; then
  pass "em-config LLVM_ROOT -> $EC_LLVM"
else
  fail "em-config LLVM_ROOT" "$EC_LLVM"
fi

# 9d. emconfigure + emmake on a real Makefile project
mkdir -p "$T9/mkproj"
cat > "$T9/mkproj/configure" <<'EOF'
#!/usr/bin/env sh
echo "CC=$CC" > config.mk
echo "AR=$AR" >> config.mk
EOF
chmod +x "$T9/mkproj/configure"
cat > "$T9/mkproj/Makefile" <<'EOF'
include config.mk
all: app.js
app.js: main.c
	$(CC) -O1 main.c -o app.js
EOF
cat > "$T9/mkproj/main.c" <<'EOF'
#include <stdio.h>
int main() { printf("from-make=ok\n"); return 0; }
EOF
if (cd "$T9/mkproj" && "$BIN/emconfigure" ./configure && "$BIN/emmake" make) >"$T9/mk.log" 2>&1; then
  check_eq "emconfigure + emmake built working app" "$("$NODE_BIN" "$T9/mkproj/app.js" 2>&1)" "from-make=ok"
else
  fail "emconfigure + emmake" "$(tail -n 6 "$T9/mk.log" | tr '\n' ' ')"
fi

# 9e. emcmake on a real CMake project
mkdir -p "$T9/cmproj/build"
cat > "$T9/cmproj/CMakeLists.txt" <<'EOF'
cmake_minimum_required(VERSION 3.16)
project(cmtest C)
add_executable(cmapp main.c)
EOF
cat > "$T9/cmproj/main.c" <<'EOF'
#include <stdio.h>
int main() { printf("from-cmake=ok\n"); return 0; }
EOF
if (cd "$T9/cmproj/build" && "$BIN/emcmake" cmake .. && "$BIN/emmake" make) >"$T9/cm.log" 2>&1; then
  check_eq "emcmake + emmake built working CMake app" "$("$NODE_BIN" "$T9/cmproj/build/cmapp.js" 2>&1)" "from-cmake=ok"
else
  fail "emcmake + emmake" "$(tail -n 10 "$T9/cm.log" | tr '\n' ' ')"
fi

# 9f. embuilder in a fresh EM_CACHE
mkdir -p "$T9/fresh_cache"
if EM_CACHE="$T9/fresh_cache" "$BIN/embuilder" build libnoexit >"$T9/emb.log" 2>&1; then
  if find "$T9/fresh_cache" -name "libnoexit*.a" | grep -q .; then
    pass "embuilder built libnoexit in fresh EM_CACHE"
  else
    fail "embuilder" "libnoexit.a not created"
  fi
else
  fail "embuilder build libnoexit" "$(tail -n 6 "$T9/emb.log" | tr '\n' ' ')"
fi

# 9g. webidl_binder full C++ + JS compile & run
mkdir -p "$T9/idl"
cat > "$T9/idl/counter.h" <<'EOF'
class Counter {
public:
  int val;
  Counter(int init) : val(init) {}
  int inc(int delta) { val += delta; return val; }
};
EOF
cat > "$T9/idl/counter.idl" <<'EOF'
interface Counter {
  void Counter(long init);
  attribute long val;
  long inc(long delta);
};
EOF
cat > "$T9/idl/wrapper.cpp" <<'EOF'
#include "counter.h"
#include "glue.cpp"
EOF
if "$BIN/webidl_binder" "$T9/idl/counter.idl" "$T9/idl/glue" >"$T9/idl.log" 2>&1; then
  if "$BIN/em++" -O1 -I"$T9/idl" "$T9/idl/wrapper.cpp" --post-js "$T9/idl/glue.js" -sMODULARIZE=1 -sEXPORTED_RUNTIME_METHODS=UTF8ToString -o "$T9/idl/counter.js" >"$T9/idl_cc.log" 2>&1; then
    IDL_OUT="$("$NODE_BIN" -e "
      const mod = require('$T9/idl/counter.js');
      mod().then(m => {
        const c = new m.Counter(10);
        const r = c.inc(32);
        const v = c.get_val();
        m.destroy(c);
        console.log('idl=' + r + ',' + v);
      });
    " 2>&1)"
    check_eq "webidl_binder C++ class instantiate/call/destroy" "$IDL_OUT" "idl=42,42"
  else
    fail "webidl_binder compile" "$(tail -n 6 "$T9/idl_cc.log" | tr '\n' ' ')"
  fi
else
  fail "webidl_binder CLI" "$(cat "$T9/idl.log")"
fi

# 9h. emrun live HTTP server test (COOP/COEP headers, wasm MIME, /system_info, out-of-order POST, ^exit^0)
mkdir -p "$T9/www"
printf "<html>ok</html>" > "$T9/www/index.html"
printf "\x00asm\x01\x00\x00\x00" > "$T9/www/demo.wasm"
EMRUN_PORT=18765
"$BIN/emrun" --no_browser --port "$EMRUN_PORT" --serve_root "$T9/www" >"$T9/emrun.out" 2>"$T9/emrun.err" &
EMRUN_PID=$!
sleep 0.6
HDR_WASM="$(curl -sSI "http://127.0.0.1:$EMRUN_PORT/demo.wasm" 2>&1 || true)"
SYSINFO="$(curl -sS "http://127.0.0.1:$EMRUN_PORT/system_info" 2>&1 || true)"
curl -sS -X POST --data "^out^1^line-second" "http://127.0.0.1:$EMRUN_PORT/stdio.html" >/dev/null 2>&1 || true
curl -sS -X POST --data "^out^0^line-first" "http://127.0.0.1:$EMRUN_PORT/stdio.html" >/dev/null 2>&1 || true
curl -sS -X POST --data "^exit^0" "http://127.0.0.1:$EMRUN_PORT/stdio.html" >/dev/null 2>&1 || true
wait "$EMRUN_PID" 2>/dev/null
EMRUN_RC=$?
if grep -qi "application/wasm" <<<"$HDR_WASM" && grep -qi "Cross-Origin-Opener-Policy: same-origin" <<<"$HDR_WASM" && grep -qi "Cross-Origin-Embedder-Policy: require-corp" <<<"$HDR_WASM"; then
  pass "emrun HTTP serves application/wasm with COOP/COEP headers"
else
  fail "emrun HTTP headers" "$(tr '\r\n' ' ' <<<"$HDR_WASM")"
fi
if grep -q "os" <<<"$SYSINFO"; then
  pass "emrun /system_info JSON endpoint"
else
  fail "emrun /system_info" "$SYSINFO"
fi
EMRUN_LINES="$(grep "^line-" "$T9/emrun.out" | tr '\n' ',')"
if [[ "$EMRUN_RC" -eq 0 && "$EMRUN_LINES" == "line-first,line-second," ]]; then
  pass "emrun sequenced POST reordering + ^exit^0 shutdown"
else
  fail "emrun POST/exit" "rc=$EMRUN_RC lines=[$EMRUN_LINES]"
fi

# 9i. emprofile, real empath-split (BOTH modules wasm-validate!), real gen_struct_info LLVM probe!
mkdir -p "$T9/prof" "$T9/split" "$T9/si"
cat > "$T9/prof/toolchain_profiler.pid_1.json" <<'EOF'
[{"pid":1,"tid":1,"ts":1000,"ph":"B","name":"compile"},{"pid":1,"tid":1,"ts":5000,"ph":"E","name":"compile"}]
EOF
run_check "emprofile --outfile" "$BIN/emprofile" --outfile="$T9/prof/out.html" "$T9/prof"

cat > "$T9/split/hot.c" <<'EOF'
extern int cold_fn(int x);
int entry_fn(int x) { return cold_fn(x) + 1; }
EOF
cat > "$T9/split/cold.c" <<'EOF'
int cold_fn(int x) { return x * 2; }
EOF
cat > "$T9/split/manifest.json" <<'EOF'
{"cold_chunk": ["cold.c"]}
EOF
if "$BIN/emcc" -g -O1 "$T9/split/hot.c" "$T9/split/cold.c" --no-entry -sSTANDALONE_WASM=1 -sEXPORTED_FUNCTIONS=_entry_fn,_cold_fn -o "$T9/split/both.wasm" >"$T9/split/cc.log" 2>&1 \
   && "$BIN/empath-split" "$T9/split/both.wasm" "$T9/split/manifest.json" -o "$T9/split/primary.wasm" >"$T9/split/sp.log" 2>&1; then
  run_check "empath-split primary passes wasm-validate" "$WASM_VALIDATE" "$T9/split/primary.wasm"
  run_check "empath-split secondary passes wasm-validate" "$WASM_VALIDATE" "$T9/split/cold_chunk.wasm"
else
  fail "empath-split real split" "$(cat "$T9/split/sp.log" 2>/dev/null)"
fi

cat > "$T9/si/myhdr.h" <<'EOF'
#include <stdint.h>
#define MY_MAGIC 1337
#define MY_NEG -42
#define MY_RATIO 3.25
struct Inner { uint8_t a; uint32_t b; };
struct Outer { uint16_t tag; struct Inner sub; int64_t val; };
EOF
cat > "$T9/si/si.json" <<'EOF'
[
  // Custom struct probe
  {"file": "myhdr.h", "defines": ["MY_MAGIC", "MY_NEG", ["f", "MY_RATIO"]], "structs": {"Outer": ["tag", {"sub": ["a", "b"]}, "val"]}}
]
EOF
if "$BIN/gen_struct_info" -I "$T9/si" -o "$T9/si/out.json" "$T9/si/si.json" >"$T9/si/si.log" 2>&1; then
  SI_CHK="$("$NODE_BIN" -e "
    const j = require('$T9/si/out.json');
    const ok = j.defines.MY_MAGIC === 1337 && j.defines.MY_NEG === -42 && j.defines.MY_RATIO === 3.25 &&
               j.structs.Outer.__size__ === 24 && j.structs.Outer.val === 16 &&
               j.structs.Outer.sub.__size__ === 8 && j.structs.Outer.sub.a === 4 && j.structs.Outer.sub.b === 8;
    console.log(ok ? 'SI_OK' : JSON.stringify(j));
  " 2>&1)"
  check_eq "gen_struct_info real LLVM probe exact sizeof/offsetof/defines" "$SI_CHK" "SI_OK"
else
  fail "gen_struct_info real probe" "$(cat "$T9/si/si.log")"
fi

# 9j. Driver CLI modes (@args.rsp, -E, -S, -###, --check, --show-ports, --cflags, --js-transform)
mkdir -p "$T9/cli"
cat > "$T9/cli/hello.c" <<'EOF'
#include <stdio.h>
#define CLI_VAL 42
int main(void) { printf("cli=%d\n", CLI_VAL); return 0; }
EOF
echo "-O1 $T9/cli/hello.c -o $T9/cli/rsp.js" > "$T9/cli/args.rsp"
run_check "emcc @args.rsp response file" "$BIN/emcc" "@$T9/cli/args.rsp"
check_eq "emcc @args.rsp output" "$("$NODE_BIN" "$T9/cli/rsp.js" 2>&1)" "cli=42"
"$BIN/emcc" -E "$T9/cli/hello.c" | grep -q "printf.*42" && pass "emcc -E preprocessor mode" || fail "emcc -E" "macro not expanded"
run_check "emcc -S assembly output" "$BIN/emcc" -S "$T9/cli/hello.c" -o "$T9/cli/hello.s"
HASH_OUT="$("$BIN/emcc" -### "$T9/cli/hello.c" 2>&1)"
grep -qi "clang" <<<"$HASH_OUT" && grep -qi "wasm-ld" <<<"$HASH_OUT" && pass "emcc -### dry-run mode (clang + wasm-ld)" || fail "emcc -###" "$HASH_OUT"
run_check "emcc --check" "$BIN/emcc" --check
"$BIN/emcc" --show-ports | grep -q "zlib" && pass "emcc --show-ports" || fail "emcc --show-ports" "missing zlib"
"$BIN/emcc" --cflags | grep -q "wasm32" && pass "emcc --cflags" || fail "emcc --cflags" "missing wasm32"
cat > "$T9/cli/tx.sh" <<'EOF'
#!/usr/bin/env sh
printf '\nconsole.log("TX_OK");\n' >> "$1"
EOF
chmod +x "$T9/cli/tx.sh"
run_check "emcc --js-transform" "$BIN/emcc" -O1 "$T9/cli/hello.c" --js-transform "$T9/cli/tx.sh" -o "$T9/cli/tx.js"
TX_OUT="$("$NODE_BIN" "$T9/cli/tx.js" 2>&1 | tr '\n' ',')"
check_eq "emcc --js-transform ran in place" "$TX_OUT" "TX_OK,cli=42,"

# ---------------------------------------------------------------------------
# 10. STRICT LLVM-ONLY ISOLATION PROOF (ZERO Python, ZERO Binaryen, ZERO Node during build!)
# ---------------------------------------------------------------------------
echo ""
echo "[10/11] STRICT LLVM-ONLY ISOLATION PROOF (No Python, No Binaryen, No Node during compile/link!)"
T10="$WORKDIR/t10"
ISO_BIN="$T10/iso_bin"
mkdir -p "$ISO_BIN" "$T10/out"

# Populate ISO_BIN with ONLY LLVM binaries + minimal POSIX utils (explicitly NO python, NO node, NO binaryen!)
for tool in clang clang++ wasm-ld llvm-ar llvm-ranlib llvm-nm llvm-objcopy llvm-objdump llvm-size llvm-strip llvm-dwarfdump llvm-symbolizer llvm-dwp clang-scan-deps; do
  if [[ -x "$LLVM_BIN/$tool" ]]; then
    ln -sf "$LLVM_BIN/$tool" "$ISO_BIN/$tool"
  fi
done
for posix in sh env dirname basename; do
  P="$(command -v "$posix")"
  ln -sf "$P" "$ISO_BIN/$posix"
done

# Sanity verify forbidden tools are NOT on ISO_BIN PATH
for forbidden in python python3 node wasm-opt wasm-emscripten-finalize wasm-metadce wasm-ctor-eval wasm2js wasm-split; do
  if PATH="$ISO_BIN" command -v "$forbidden" >/dev/null 2>&1; then
    fail "isolation setup" "$forbidden unexpectedly visible on ISO_BIN"
  fi
done
pass "isolation PATH confirmed free of python, node, and all binaryen tools"

run_isolated() {
  env -i \
    HOME="$HOME" \
    PATH="$ISO_BIN" \
    EM_LLVM_ROOT="$ISO_BIN" \
    EM_BINARYEN_ROOT="/nonexistent/binaryen" \
    EMSDK_NODE="/nonexistent/node" \
    EMSDK_PYTHON="/nonexistent/python3" \
    EM_CACHE="${EM_CACHE:-$EMSCRIPTEN_DIR/cache}" \
    EMSCRIPTEN_ROOT="$EMSCRIPTEN_DIR" \
    "$@"
}

run_check "isolated emcc -O0" run_isolated "$BIN/emcc" -O0 "$T1/bench.c" -o "$T10/out/iso_o0.js"
run_check "isolated emcc -O2" run_isolated "$BIN/emcc" -O2 "$T1/bench.c" -o "$T10/out/iso_o2.js"
run_check "isolated emcc -O3 -gsource-map" run_isolated "$BIN/emcc" -O3 -g -gsource-map "$T1/bench.c" -o "$T10/out/iso_o3.js"
run_check "isolated emcc -sSINGLE_FILE=1" run_isolated "$BIN/emcc" -O1 -sSINGLE_FILE=1 "$T5/hello.c" -o "$T10/out/iso_single.js"
run_check "isolated emcc -sWASM=0 (rich Wasm2Js)" run_isolated "$BIN/emcc" -O1 -sWASM=0 -sALLOW_UNVERIFIED_WASM2JS=1 "$T8/rich_w2j.c" -o "$T10/out/iso_w2j.js"
run_check "isolated emcc --preload-file" run_isolated "$BIN/emcc" -O1 --preload-file "$T7/assets@/data" "$T7/readfs.c" -o "$T10/out/iso_pre.js"
run_check "isolated em++ -O2 -fwasm-exceptions" run_isolated "$BIN/em++" -O2 -fwasm-exceptions "$T3/eh.cpp" -o "$T10/out/iso_eh.js"
run_check "isolated emcc -sMEMORY64=2 lowering" run_isolated "$BIN/emcc" -O1 -sMEMORY64=2 "$T8/m64_2.c" -o "$T10/out/iso_m64_2.js"
run_check "isolated emcc -sEMULATE_FUNCTION_POINTER_CASTS=1" run_isolated "$BIN/emcc" -O1 -sEMULATE_FUNCTION_POINTER_CASTS=1 "$T8/fpcast.c" -o "$T10/out/iso_fpcast.js"
run_check "isolated emcc --emit-minification-map" run_isolated "$BIN/emcc" -O2 --emit-minification-map "$T10/out/iso.min.map" "$T5/hello.c" -o "$T10/out/iso_min.js"
run_check "isolated emcc -sSAFE_HEAP=1" run_isolated "$BIN/emcc" -O0 -sSAFE_HEAP=1 "$T8/null_deref.c" -o "$T10/out/iso_sh.js"
run_check "isolated emcc -O3 --closure 1" run_isolated "$BIN/emcc" -O3 --closure 1 -sALLOW_UNVERIFIED_CLOSURE=1 "$T1/bench.c" -o "$T10/out/iso_closure.js"
run_check "isolated emcc -O2 -sASYNCIFY=1" run_isolated "$BIN/emcc" -O2 -sASYNCIFY=1 "$T5/hello.c" -o "$T10/out/iso_async.js"
run_check "isolated emcc -sWASMFS=1" run_isolated "$BIN/emcc" -O1 -sWASMFS=1 "$T5/hello.c" -o "$T10/out/iso_wasmfs.js"
run_check "isolated emcoverage report" run_isolated env EMCOVERAGE_DIR="$T10/out/iso_cov" "$BIN/emcoverage" report
run_check "isolated file_packager --lz4" run_isolated "$BIN/file_packager" "$T10/out/iso_lz4.data" --preload "$T7/assets/big.txt@/big.txt" --js-output="$T10/out/iso_lz4.js" --lz4
run_check "isolated webidl_binder" run_isolated "$BIN/webidl_binder" "$T9/idl/counter.idl" "$T10/out/iso_glue"
run_check "isolated emsymbolizer -s dwarf" run_isolated "$BIN/emsymbolizer" -s dwarf "$T9/dbg.wasm" "$SYM_OFF"
run_check "isolated gen_struct_info real LLVM probe" run_isolated "$BIN/gen_struct_info" -I "$T9/si" -o "$T10/out/iso_si.json" "$T9/si/si.json"
run_check "isolated empath-split" run_isolated "$BIN/empath-split" "$T9/split/both.wasm" "$T9/split/manifest.json" -o "$T10/out/iso_primary.wasm"

# Verify isolated outputs execute accurately (outside isolated env)
check_eq "isolated emcc -O2 output matches upstream" "$("$NODE_BIN" "$T10/out/iso_o2.js" hello 2>&1)" "$REF_C_OUT"
check_eq "isolated emcc -O3 --closure 1 output matches upstream" "$("$NODE_BIN" "$T10/out/iso_closure.js" hello 2>&1)" "$REF_C_OUT"
check_eq "isolated emcc -O2 -sASYNCIFY=1 output" "$("$NODE_BIN" "$T10/out/iso_async.js" 2>&1)" "hi=42"
check_eq "isolated emcc -sWASMFS=1 output" "$("$NODE_BIN" "$T10/out/iso_wasmfs.js" 2>&1)" "hi=42"
check_eq "isolated emcc SINGLE_FILE=1 output" "$("$NODE_BIN" "$T10/out/iso_single.js" 2>&1)" "hi=42"
check_eq "isolated emcc WASM=0 rich output" "$("$NODE_BIN" "$T10/out/iso_w2j.js" 2>&1)" "w2j_rich=120,150"
check_eq "isolated emcc MEMORY64=2 output" "$("$NODE_BIN" "$T10/out/iso_m64_2.js" 2>&1)" "m64_2_ptr=8"
check_eq "isolated emcc fpcast-emu output" "$("$NODE_BIN" "$T10/out/iso_fpcast.js" 2>&1)" "fpcast=40"
check_eq "isolated emcc minified output" "$("$NODE_BIN" "$T10/out/iso_min.js" 2>&1)" "hi=42"
check_eq "isolated em++ -fwasm-exceptions output" "$("$NODE_BIN" "$T10/out/iso_eh.js" 2>&1)" "caught:boom_err"
check_eq "isolated --preload-file output" "$("$NODE_BIN" "$T10/out/iso_pre.js" 2>&1)" "read(27):Hello from Lean Virtual FS!"

# ---------------------------------------------------------------------------
# 11. Production Drop-In Parity (Phases P1-P6: Full-CFG Asyncify/JSPI, Deep Opt,
#     Official Ports, 13 Advanced Runtime Modes, --closure 1/2, emcoverage/EMPROFILE)
# ---------------------------------------------------------------------------
echo ""
echo "[11/11] Production Drop-In Parity (Phases P1-P6)"
T11="$WORKDIR/t11"
mkdir -p "$T11"

# 11a. Phase P1: Full-CFG Asyncify Torture (-O0/-O2/-O3) + Live JSPI (ASYNCIFY=2 / JSPI=1)
cat > "$T11/async_torture.c" <<'EOF'
#include <stdio.h>
#include <emscripten.h>

EM_ASYNC_JS(int, async_add, (int a, int b), {
  await new Promise(r => setTimeout(r, 1));
  return a + b;
});

__attribute__((noinline)) int rec_async(int n) {
  if (n <= 0) return 0;
  int sub = rec_async(n - 1);
  return async_add(sub, n);
}

int main(void) {
  int total = 0;
  for (int i = 1; i <= 4; i++) {
    int base = i * 10;
    int v = (i % 2 == 0) ? async_add(base, i) : async_add(base, i * 2);
    total += v;
  }
  int r = rec_async(4);
  int sw = 0;
  for (int k = 0; k < 3; k++) {
    switch (k) {
      case 0: sw += async_add(1, 2); break;
      case 1: sw += async_add(3, 4); break;
      default: sw += async_add(5, 6); break;
    }
  }
  printf("async_torture=%d,%d,%d\n", total, r, sw);
  return 0;
}
EOF

for OPT in -O0 -O2 -O3; do
  if "$BIN/emcc" "$OPT" -sASYNCIFY=1 "$T11/async_torture.c" -o "$T11/at_${OPT#-}.js" >"$T11/at_${OPT#-}.log" 2>&1; then
    run_check "P1 Asyncify torture $OPT wasm-validate" "$WASM_VALIDATE" "$T11/at_${OPT#-}.wasm"
    check_eq "P1 Asyncify torture $OPT live output" "$("$NODE_BIN" "$T11/at_${OPT#-}.js" 2>&1)" "async_torture=114,10,21"
  else
    fail "P1 Asyncify torture $OPT compile" "$(tail -n 6 "$T11/at_${OPT#-}.log" | tr '\n' ' ')"
  fi
done

if "$BIN/emcc" -O2 -sJSPI=1 "$T11/async_torture.c" -o "$T11/at_jspi.js" >"$T11/at_jspi.log" 2>&1; then
  check_eq "P1 Live JSPI (-sJSPI=1) in Node 24" "$("$NODE_BIN" --experimental-wasm-jspi "$T11/at_jspi.js" 2>&1)" "async_torture=114,10,21"
else
  fail "P1 JSPI compile" "$(tail -n 6 "$T11/at_jspi.log" | tr '\n' ' ')"
fi

# 11b. Phase P2: Loop-based C++ CtorEval, MEMORY64=2+SIMD, Wasm2Js+SIMD, Wasm -O0 -> -Oz Shrinkage
cat > "$T11/ctor_loop.cpp" <<'EOF'
#include <stdio.h>
static int tbl[6];
struct InitLoop {
  InitLoop() {
    int acc = 0;
    for (int i = 0; i < 6; i++) { acc += (i + 1) * 3; tbl[i] = acc; }
  }
};
static InitLoop g_loop;
int main() { printf("ctor_loop=%d,%d\n", tbl[0], tbl[5]); return 0; }
EOF
if "$BIN/em++" -O2 -sEVAL_CTORS=1 "$T11/ctor_loop.cpp" -o "$T11/ctor_loop.js" >"$T11/ctor_loop.log" 2>&1; then
  run_check "P2 CtorEval loop wasm-validate" "$WASM_VALIDATE" "$T11/ctor_loop.wasm"
  check_eq "P2 CtorEval loop output" "$("$NODE_BIN" "$T11/ctor_loop.js" 2>&1)" "ctor_loop=3,63"
else
  fail "P2 CtorEval loop compile" "$(tail -n 6 "$T11/ctor_loop.log" | tr '\n' ' ')"
fi

cat > "$T11/m64_simd.c" <<'EOF'
#include <stdio.h>
#include <wasm_simd128.h>
int main(void) {
  int a[4] = {10, 20, 30, 40};
  int b[4] = {1, 2, 3, 4};
  int c[4] = {0};
  v128_t va = wasm_v128_load(a);
  v128_t vb = wasm_v128_load(b);
  wasm_v128_store(c, wasm_i32x4_add(va, vb));
  printf("m64_simd=%zu:%d,%d,%d,%d\n", sizeof(void*), c[0], c[1], c[2], c[3]);
  return 0;
}
EOF
if "$BIN/emcc" -O2 -sMEMORY64=2 -msimd128 "$T11/m64_simd.c" -o "$T11/m64_simd.js" >"$T11/m64_simd.log" 2>&1; then
  run_check "P2 MEMORY64=2 + SIMD wasm32 validate" "$WASM_VALIDATE" "$T11/m64_simd.wasm"
  check_eq "P2 MEMORY64=2 + SIMD output" "$("$NODE_BIN" "$T11/m64_simd.js" 2>&1)" "m64_simd=8:11,22,33,44"
else
  fail "P2 MEMORY64=2 + SIMD compile" "$(tail -n 6 "$T11/m64_simd.log" | tr '\n' ' ')"
fi

cat > "$T11/w2js_simd.c" <<'EOF'
#include <stdio.h>
#include <wasm_simd128.h>
int main(void) {
  float a[4] = {1.0f, 2.0f, 3.0f, 4.0f};
  float c[4] = {0};
  v128_t va = wasm_v128_load(a);
  wasm_v128_store(c, wasm_f32x4_add(va, va));
  printf("w2js_simd=%.1f,%.1f,%.1f,%.1f\n", c[0], c[1], c[2], c[3]);
  return 0;
}
EOF
if "$BIN/emcc" -O1 -sWASM=0 -sALLOW_UNVERIFIED_WASM2JS=1 -msimd128 "$T11/w2js_simd.c" -o "$T11/w2js_simd.js" >"$T11/w2js_simd.log" 2>&1; then
  check_eq "P2 Wasm2Js scalarized SIMD output" "$("$NODE_BIN" "$T11/w2js_simd.js" 2>&1)" "w2js_simd=2.0,4.0,6.0,8.0"
else
  fail "P2 Wasm2Js SIMD compile" "$(tail -n 6 "$T11/w2js_simd.log" | tr '\n' ' ')"
fi

SZ_WASM_O0=$(wc -c < "$T1/lean_c_O0.wasm")
SZ_WASM_OZ=$(wc -c < "$T1/lean_c_Oz.wasm")
if [[ "$SZ_WASM_OZ" -lt "$SZ_WASM_O0" ]]; then
  pass "P2 Wasm -Oz shrinks binary vs -O0 (${SZ_WASM_O0}B -> ${SZ_WASM_OZ}B)"
else
  fail "P2 Wasm -Oz shrinkage" "O0=${SZ_WASM_O0}B Oz=${SZ_WASM_OZ}B"
fi

# 11c. Phase P3: Real Official Ports (zlib, bzip2, sqlite3, libpng+zlib)
cat > "$T11/port_zlib.c" <<'EOF'
#include <stdio.h>
#include <string.h>
#include <zlib.h>
int main(void) {
  const char *msg = "lean-emscripten-zlib-roundtrip-ok!";
  unsigned char comp[256], out[256];
  uLongf clen = sizeof(comp), olen = sizeof(out);
  if (compress2(comp, &clen, (const Bytef*)msg, strlen(msg)+1, 6) != Z_OK) return 1;
  if (uncompress(out, &olen, comp, clen) != Z_OK) return 2;
  printf("zlib=%s\n", (char*)out);
  return 0;
}
EOF
if "$BIN/emcc" -O2 -sUSE_ZLIB=1 "$T11/port_zlib.c" -o "$T11/port_zlib.js" >"$T11/port_zlib.log" 2>&1; then
  check_eq "P3 official port zlib roundtrip" "$("$NODE_BIN" "$T11/port_zlib.js" 2>&1)" "zlib=lean-emscripten-zlib-roundtrip-ok!"
else
  fail "P3 port zlib compile" "$(tail -n 6 "$T11/port_zlib.log" | tr '\n' ' ')"
fi

cat > "$T11/port_bz2.c" <<'EOF'
#include <stdio.h>
#include <string.h>
#include <bzlib.h>
int main(void) {
  const char *msg = "lean-emscripten-bzip2-ok";
  char comp[512], out[512];
  unsigned int clen = sizeof(comp), olen = sizeof(out);
  if (BZ2_bzBuffToBuffCompress(comp, &clen, (char*)msg, strlen(msg)+1, 1, 0, 0) != BZ_OK) return 1;
  if (BZ2_bzBuffToBuffDecompress(out, &olen, comp, clen, 0, 0) != BZ_OK) return 2;
  printf("bz2=%s\n", out);
  return 0;
}
EOF
if "$BIN/emcc" -O2 -sUSE_BZIP2=1 "$T11/port_bz2.c" -o "$T11/port_bz2.js" >"$T11/port_bz2.log" 2>&1; then
  check_eq "P3 official port bzip2 roundtrip" "$("$NODE_BIN" "$T11/port_bz2.js" 2>&1)" "bz2=lean-emscripten-bzip2-ok"
else
  fail "P3 port bzip2 compile" "$(tail -n 6 "$T11/port_bz2.log" | tr '\n' ' ')"
fi

cat > "$T11/port_sqlite.c" <<'EOF'
#include <stdio.h>
#include <sqlite3.h>
static int cb(void *u, int argc, char **argv, char **col) {
  (void)u; (void)col;
  if (argc >= 2) printf("sql=%s:%s\n", argv[0], argv[1]);
  return 0;
}
int main(void) {
  sqlite3 *db = NULL;
  if (sqlite3_open(":memory:", &db) != SQLITE_OK) return 1;
  sqlite3_exec(db, "CREATE TABLE t(k TEXT, v INT); INSERT INTO t VALUES('lean', 42); SELECT k, v FROM t;", cb, NULL, NULL);
  sqlite3_close(db);
  return 0;
}
EOF
if "$BIN/emcc" -O2 -sUSE_SQLITE3=1 "$T11/port_sqlite.c" -o "$T11/port_sqlite.js" >"$T11/port_sqlite.log" 2>&1; then
  check_eq "P3 official port sqlite3 in-memory SQL" "$("$NODE_BIN" "$T11/port_sqlite.js" 2>&1)" "sql=lean:42"
else
  fail "P3 port sqlite3 compile" "$(tail -n 6 "$T11/port_sqlite.log" | tr '\n' ' ')"
fi

cat > "$T11/port_png.c" <<'EOF'
#include <stdio.h>
#include <png.h>
int main(void) {
  png_structp p = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
  printf("png=%d\n", p != NULL ? 1 : 0);
  if (p) png_destroy_read_struct(&p, NULL, NULL);
  return 0;
}
EOF
if "$BIN/emcc" -O2 -sUSE_LIBPNG=1 "$T11/port_png.c" -o "$T11/port_png.js" >"$T11/port_png.log" 2>&1; then
  check_eq "P3 official port libpng (+ transitive zlib)" "$("$NODE_BIN" "$T11/port_png.js" 2>&1)" "png=1"
else
  fail "P3 port libpng compile" "$(tail -n 6 "$T11/port_png.log" | tr '\n' ' ')"
fi

# 11d. Phase P4: All 13 Advanced Runtime Modes
# 1) WASMFS=1
cat > "$T11/wfs.c" <<'EOF'
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
int main(void) {
  FILE *f = fopen("/tmp_wfs.txt", "wb");
  if (!f) return 1;
  fwrite("wasmfs_ok_42", 1, 12, f);
  fclose(f);
  struct stat st;
  stat("/tmp_wfs.txt", &st);
  char buf[32] = {0};
  f = fopen("/tmp_wfs.txt", "rb");
  fread(buf, 1, 12, f);
  fclose(f);
  unlink("/tmp_wfs.txt");
  int gone = (fopen("/tmp_wfs.txt", "rb") == NULL) ? 1 : 0;
  printf("wfs=%s:sz=%lld:gone=%d\n", buf, (long long)st.st_size, gone);
  return 0;
}
EOF
if "$BIN/emcc" -O1 -sWASMFS=1 "$T11/wfs.c" -o "$T11/wfs.js" >"$T11/wfs.log" 2>&1; then
  check_eq "P4 WASMFS=1 live FS operations" "$("$NODE_BIN" "$T11/wfs.js" 2>&1)" "wfs=wasmfs_ok_42:sz=12:gone=1"
else
  fail "P4 WASMFS=1 compile" "$(tail -n 6 "$T11/wfs.log" | tr '\n' ' ')"
fi

# 2) PROXY_TO_PTHREAD=1
cat > "$T11/proxy_pt.c" <<'EOF'
#include <stdio.h>
#include <emscripten/threading.h>
int main(void) {
  printf("proxy_to_pthread=%d\n", emscripten_is_main_runtime_thread() ? 0 : 1);
  return 0;
}
EOF
if "$BIN/emcc" -O1 -pthread -sPROXY_TO_PTHREAD=1 -sEXIT_RUNTIME=1 "$T11/proxy_pt.c" -o "$T11/proxy_pt.js" >"$T11/proxy_pt.log" 2>&1; then
  check_eq "P4 PROXY_TO_PTHREAD=1 runs main off main thread" "$(timeout 15 "$NODE_BIN" "$T11/proxy_pt.js" 2>&1)" "proxy_to_pthread=1"
else
  fail "P4 PROXY_TO_PTHREAD=1 compile" "$(tail -n 6 "$T11/proxy_pt.log" | tr '\n' ' ')"
fi

# 3) WASM_WORKERS=1
cat > "$T11/ww.c" <<'EOF'
#include <stdio.h>
#include <emscripten/wasm_worker.h>
int main(void) {
  printf("wasm_worker_main=%d\n", emscripten_current_thread_is_wasm_worker() ? 1 : 0);
  return 0;
}
EOF
if "$BIN/emcc" -O1 -sWASM_WORKERS=1 "$T11/ww.c" -o "$T11/ww.js" >"$T11/ww.log" 2>&1; then
  run_check "P4 WASM_WORKERS=1 wasm-validate --enable-threads" "$WASM_VALIDATE" --enable-threads "$T11/ww.wasm"
  check_eq "P4 WASM_WORKERS=1 live execution" "$("$NODE_BIN" "$T11/ww.js" 2>&1)" "wasm_worker_main=0"
else
  fail "P4 WASM_WORKERS=1 compile" "$(tail -n 6 "$T11/ww.log" | tr '\n' ' ')"
fi

# 4) SUPPORT_BIG_ENDIAN=1
cat > "$T11/be.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
int main(void) {
  uint32_t x = 0x12345678u;
  printf("be=%08x\n", x);
  return 0;
}
EOF
if "$BIN/emcc" -O1 -sSUPPORT_BIG_ENDIAN=1 "$T11/be.c" -o "$T11/be.js" >"$T11/be.log" 2>&1; then
  check_eq "P4 SUPPORT_BIG_ENDIAN=1 live execution" "$("$NODE_BIN" "$T11/be.js" 2>&1)" "be=12345678"
else
  fail "P4 SUPPORT_BIG_ENDIAN=1 compile" "$(tail -n 6 "$T11/be.log" | tr '\n' ' ')"
fi

# 5) STACK_OVERFLOW_CHECK=2 + ASSERTIONS=2
if "$BIN/emcc" -O1 -sSTACK_OVERFLOW_CHECK=2 -sASSERTIONS=2 "$T5/hello.c" -o "$T11/stk2.js" >"$T11/stk2.log" 2>&1; then
  run_check "P4 STACK_OVERFLOW_CHECK=2 wasm-validate" "$WASM_VALIDATE" "$T11/stk2.wasm"
  check_eq "P4 STACK_OVERFLOW_CHECK=2 + ASSERTIONS=2 execution" "$("$NODE_BIN" "$T11/stk2.js" 2>&1)" "hi=42"
else
  fail "P4 STACK_OVERFLOW_CHECK=2 compile" "$(tail -n 6 "$T11/stk2.log" | tr '\n' ' ')"
fi

# 6) DYNAMIC_EXECUTION=0 + STRICT=1
if "$BIN/emcc" -O2 -sDYNAMIC_EXECUTION=0 -sSTRICT=1 "$T5/hello.c" -o "$T11/strict.js" >"$T11/strict.log" 2>&1; then
  check_eq "P4 DYNAMIC_EXECUTION=0 + STRICT=1 execution" "$("$NODE_BIN" "$T11/strict.js" 2>&1)" "hi=42"
else
  fail "P4 DYNAMIC_EXECUTION=0 + STRICT=1 compile" "$(tail -n 6 "$T11/strict.log" | tr '\n' ' ')"
fi

# 7) FETCH=1
cat > "$T11/fetch_test.c" <<'EOF'
#include <stdio.h>
#include <emscripten/fetch.h>
int main(void) {
  emscripten_fetch_attr_t attr;
  attr.requestMethod[0] = 'X';
  emscripten_fetch_attr_init(&attr);
  printf("fetch_init=%d\n", attr.requestMethod[0] == 0 ? 1 : 0);
  return 0;
}
EOF
if "$BIN/emcc" -O1 -sFETCH=1 "$T11/fetch_test.c" -o "$T11/fetch_test.js" >"$T11/fetch_test.log" 2>&1; then
  check_eq "P4 FETCH=1 emscripten_fetch_attr_init" "$("$NODE_BIN" "$T11/fetch_test.js" 2>&1)" "fetch_init=1"
else
  fail "P4 FETCH=1 compile" "$(tail -n 6 "$T11/fetch_test.log" | tr '\n' ' ')"
fi

# 8) MAX_WEBGL_VERSION=2 + FULL_ES3=1
cat > "$T11/gl2.c" <<'EOF'
#include <stdio.h>
#include <emscripten/html5.h>
int main(void) {
  EmscriptenWebGLContextAttributes attrs;
  emscripten_webgl_init_context_attributes(&attrs);
  printf("gl2_init=%d\n", attrs.majorVersion >= 1 ? 1 : 0);
  return 0;
}
EOF
if "$BIN/emcc" -O1 -sMAX_WEBGL_VERSION=2 -sFULL_ES3=1 "$T11/gl2.c" -o "$T11/gl2.js" >"$T11/gl2.log" 2>&1; then
  check_eq "P4 MAX_WEBGL_VERSION=2 + FULL_ES3=1 init" "$("$NODE_BIN" "$T11/gl2.js" 2>&1)" "gl2_init=1"
else
  fail "P4 MAX_WEBGL_VERSION=2 compile" "$(tail -n 6 "$T11/gl2.log" | tr '\n' ' ')"
fi

# 9) AUDIO_WORKLET=1
cat > "$T11/aw.c" <<'EOF'
#include <stdio.h>
#include <emscripten/webaudio.h>
int main(void) { printf("aw_ok=1\n"); return 0; }
EOF
if "$BIN/emcc" -O1 -sAUDIO_WORKLET=1 -sWASM_WORKERS=1 "$T11/aw.c" -o "$T11/aw.js" >"$T11/aw.log" 2>&1; then
  run_check "P4 AUDIO_WORKLET=1 wasm-validate --enable-threads" "$WASM_VALIDATE" --enable-threads "$T11/aw.wasm"
  check_eq "P4 AUDIO_WORKLET=1 execution" "$("$NODE_BIN" "$T11/aw.js" 2>&1)" "aw_ok=1"
else
  fail "P4 AUDIO_WORKLET=1 compile" "$(tail -n 6 "$T11/aw.log" | tr '\n' ' ')"
fi

# 10) MAIN_MODULE=2 + SIDE_MODULE=2 + NODERAWFS=1
cat > "$T11/side2.c" <<'EOF'
#include <emscripten.h>
EMSCRIPTEN_KEEPALIVE int side2_fn(int x) { return x * 3 + 1; }
EOF
cat > "$T11/main2.c" <<EOF
#include <stdio.h>
#include <dlfcn.h>
int main(void) {
  void *h = dlopen("$T11/side2.wasm", RTLD_NOW);
  if (!h) { printf("err=%s\n", dlerror()); return 1; }
  int (*f)(int) = (int(*)(int))dlsym(h, "side2_fn");
  if (!f) { printf("sym_err\n"); return 1; }
  printf("mm2_res=%d\n", f(20));
  return 0;
}
EOF
if "$BIN/emcc" -O1 -sSIDE_MODULE=2 "$T11/side2.c" -o "$T11/side2.wasm" >"$T11/side2.log" 2>&1 \
   && "$BIN/emcc" -O1 -sMAIN_MODULE=2 -sNODERAWFS=1 "$T11/main2.c" -o "$T11/main2.js" >"$T11/main2.log" 2>&1; then
  check_eq "P4 MAIN_MODULE=2 + SIDE_MODULE=2 + NODERAWFS=1 dlopen" "$("$NODE_BIN" "$T11/main2.js" 2>&1)" "mm2_res=61"
else
  fail "P4 MAIN_MODULE=2 + NODERAWFS=1 compile" "$(tail -n 6 "$T11/main2.log" 2>/dev/null | tr '\n' ' ')"
fi

# 11) MEMORY64=1 + -pthread
cat > "$T11/m64_pt.c" <<'EOF'
#include <stdio.h>
#include <pthread.h>
static void* work(void* arg) { return (void*)((long)arg * 7 + (long)sizeof(void*)); }
int main(void) {
  pthread_t t;
  pthread_create(&t, NULL, work, (void*)42);
  void* r = NULL;
  pthread_join(t, &r);
  printf("m64_pt=%ld\n", (long)r);
  return 0;
}
EOF
if "$BIN/emcc" -O1 -sMEMORY64=1 -pthread -sPTHREAD_POOL_SIZE=2 -sEXIT_RUNTIME=1 "$T11/m64_pt.c" -o "$T11/m64_pt.js" >"$T11/m64_pt.log" 2>&1; then
  check_eq "P4 MEMORY64=1 + -pthread live in Node 24" "$(timeout 15 "$NODE_BIN" "$T11/m64_pt.js" 2>&1)" "m64_pt=302"
else
  fail "P4 MEMORY64=1 + -pthread compile" "$(tail -n 6 "$T11/m64_pt.log" | tr '\n' ' ')"
fi

# 12) -fsanitize=undefined (UBSan live signed integer overflow catch)
cat > "$T11/ubsan.c" <<'EOF'
#include <limits.h>
#include <stdio.h>
volatile int g_one = 1;
int main(void) {
  int x = INT_MAX;
  printf("%d\n", x + g_one);
  return 0;
}
EOF
if "$BIN/emcc" -O1 -fsanitize=undefined "$T11/ubsan.c" -o "$T11/ubsan.js" >"$T11/ubsan.log" 2>&1; then
  UB_OUT="$("$NODE_BIN" "$T11/ubsan.js" 2>&1 || true)"
  if grep -qi "signed integer overflow" <<<"$UB_OUT"; then
    pass "P4 -fsanitize=undefined catches live signed integer overflow"
  else
    fail "P4 UBSan live trap" "$UB_OUT"
  fi
else
  fail "P4 UBSan compile" "$(tail -n 6 "$T11/ubsan.log" | tr '\n' ' ')"
fi

# 13) -fsanitize=address (ASan live heap-buffer-overflow catch)
cat > "$T11/asan.c" <<'EOF'
#include <stdlib.h>
#include <stdio.h>
int main(void) {
  volatile int *p = (volatile int*)malloc(4 * sizeof(int));
  p[8] = 99;
  printf("%d\n", p[0]);
  free((void*)p);
  return 0;
}
EOF
if "$BIN/emcc" -O1 -fsanitize=address "$T11/asan.c" -o "$T11/asan.js" >"$T11/asan.log" 2>&1; then
  AS_OUT="$("$NODE_BIN" "$T11/asan.js" 2>&1 || true)"
  if grep -qi "AddressSanitizer: heap-buffer-overflow" <<<"$AS_OUT"; then
    pass "P4 -fsanitize=address catches live heap-buffer-overflow"
  else
    fail "P4 ASan live trap" "$AS_OUT"
  fi
else
  fail "P4 ASan compile" "$(tail -n 6 "$T11/asan.log" | tr '\n' ' ')"
fi

# 11e. Phase P5: Production Pure Lean JS Optimizer & --closure 1/2 Pipeline (fail-closed by default in Track B+)
if ! "$BIN/emcc" -O3 --closure 1 "$T1/bench.c" -o "$T11/clos1_blocked.js" >"$T11/clos1_blocked.log" 2>&1 \
    && grep -q "ALLOW_UNVERIFIED_CLOSURE" "$T11/clos1_blocked.log"; then
  pass "Track B+ bare --closure 1 fails closed without -sALLOW_UNVERIFIED_CLOSURE=1"
else
  fail "Track B+ bare --closure 1 fail-closed" "$(tail -n 4 "$T11/clos1_blocked.log" | tr '\n' ' ')"
fi
SZ_JS_O0=$(wc -c < "$T1/lean_c_O0.js")
if "$BIN/emcc" -O3 --closure 1 -sALLOW_UNVERIFIED_CLOSURE=1 "$T1/bench.c" -o "$T11/clos1.js" >"$T11/clos1.log" 2>&1; then
  SZ_JS_C1=$(wc -c < "$T11/clos1.js")
  check_eq "P5 --closure 1 matches upstream stdout" "$("$NODE_BIN" "$T11/clos1.js" hello 2>&1)" "$REF_C_OUT"
  if [[ "$((SZ_JS_C1 * 2))" -lt "$SZ_JS_O0" ]]; then
    pass "P5 --closure 1 shrinks JS >50% vs -O0 (${SZ_JS_O0}B -> ${SZ_JS_C1}B)"
  else
    fail "P5 --closure 1 shrinkage" "O0=${SZ_JS_O0}B closure1=${SZ_JS_C1}B"
  fi
else
  fail "P5 --closure 1 compile" "$(tail -n 6 "$T11/clos1.log" | tr '\n' ' ')"
fi

if "$BIN/emcc" -O3 --closure 2 -sALLOW_UNVERIFIED_CLOSURE=1 "$T1/bench.c" -o "$T11/clos2.js" >"$T11/clos2.log" 2>&1; then
  check_eq "P5 --closure 2 matches upstream stdout" "$("$NODE_BIN" "$T11/clos2.js" hello 2>&1)" "$REF_C_OUT"
else
  fail "P5 --closure 2 compile" "$(tail -n 6 "$T11/clos2.log" | tr '\n' ' ')"
fi

if "$BIN/emcc" -O3 --closure 1 -sALLOW_UNVERIFIED_CLOSURE=1 -sMODULARIZE=1 "$T5/hello.c" -o "$T11/clos_mod.js" >"$T11/clos_mod.log" 2>&1; then
  check_eq "P5 --closure 1 + MODULARIZE=1" "$("$NODE_BIN" -e "require('$T11/clos_mod.js')()" 2>&1)" "hi=42"
else
  fail "P5 --closure 1 + MODULARIZE=1 compile" "$(tail -n 6 "$T11/clos_mod.log" | tr '\n' ' ')"
fi

if "$BIN/emcc" -O3 --closure 1 -sALLOW_UNVERIFIED_CLOSURE=1 -sSINGLE_FILE=1 "$T5/hello.c" -o "$T11/clos_sf.js" >"$T11/clos_sf.log" 2>&1; then
  check_eq "P5 --closure 1 + SINGLE_FILE=1" "$("$NODE_BIN" "$T11/clos_sf.js" 2>&1)" "hi=42"
else
  fail "P5 --closure 1 + SINGLE_FILE=1 compile" "$(tail -n 6 "$T11/clos_sf.log" | tr '\n' ' ')"
fi

if "$BIN/emcc" -O3 --closure 1 -sALLOW_UNVERIFIED_CLOSURE=1 -sASYNCIFY=1 "$T11/async_torture.c" -o "$T11/clos_async.js" >"$T11/clos_async.log" 2>&1; then
  check_eq "P5 --closure 1 + ASYNCIFY=1 torture" "$("$NODE_BIN" "$T11/clos_async.js" 2>&1)" "async_torture=114,10,21"
else
  fail "P5 --closure 1 + ASYNCIFY=1 compile" "$(tail -n 6 "$T11/clos_async.log" | tr '\n' ' ')"
fi

if "$BIN/em++" -O3 --closure 1 -sALLOW_UNVERIFIED_CLOSURE=1 --bind -sMODULARIZE=1 "$T8/embind_test.cpp" -o "$T11/clos_embind.js" >"$T11/clos_embind.log" 2>&1; then
  CE_OUT="$("$NODE_BIN" -e "require('$T11/clos_embind.js')().then(m => { const b = new m.Box(5); console.log('ce=' + m.lerpInt(4, 16) + ',' + b.scale(m.Box.magic())); b.delete(); });" 2>&1)"
  check_eq "P5 --closure 1 + Embind" "$CE_OUT" "ce=10,35"
else
  fail "P5 --closure 1 + Embind compile" "$(tail -n 6 "$T11/clos_embind.log" | tr '\n' ' ')"
fi

if "$BIN/emcc" -O3 --closure 1 -sALLOW_UNVERIFIED_CLOSURE=1 -pthread -sPTHREAD_POOL_SIZE=2 -sEXIT_RUNTIME=1 "$T8/pt.c" -o "$T11/clos_pt.js" >"$T11/clos_pt.log" 2>&1; then
  check_eq "P5 --closure 1 + -pthread" "$(timeout 15 "$NODE_BIN" "$T11/clos_pt.js" 2>&1)" "pt=42"
else
  fail "P5 --closure 1 + -pthread compile" "$(tail -n 6 "$T11/clos_pt.log" | tr '\n' ' ')"
fi

# 11f. Phase P6: 23/23 CLI Tools (emcoverage + EMPROFILE=1/2)
mkdir -p "$T11/cov_work" "$T11/prof_dir"
if (cd "$T11/cov_work" && EMCOVERAGE_DIR="$T11/cov_store" "$BIN/emcoverage" reset \
    && EMCOVERAGE_DIR="$T11/cov_store" "$BIN/emcoverage" emcc -O1 "$T5/hello.c" -o "$T11/cov_work/c.js" \
    && EMCOVERAGE_DIR="$T11/cov_store" "$BIN/emcoverage" report > "$T11/cov_work/rep.txt" \
    && EMCOVERAGE_DIR="$T11/cov_store" "$BIN/emcoverage" html \
    && EMCOVERAGE_DIR="$T11/cov_store" "$BIN/emcoverage" xml) >"$T11/cov.log" 2>&1; then
  if grep -q "emcc" "$T11/cov_work/rep.txt" && [[ -f "$T11/cov_work/htmlcov/index.html" && -f "$T11/cov_work/coverage.xml" ]]; then
    pass "P6 emcoverage (23rd CLI tool: reset/run/report/html/xml)"
  else
    fail "P6 emcoverage outputs" "missing report/html/xml"
  fi
else
  fail "P6 emcoverage" "$(cat "$T11/cov.log")"
fi

if EMPROFILE=1 EMPROFILE_DIR="$T11/prof_dir" "$BIN/emcc" -O1 "$T5/hello.c" -o "$T11/prof_app.js" >"$T11/prof1.log" 2>&1; then
  TRACE_FILE="$(find "$T11/prof_dir" -name 'toolchain_profiler.pid_*.json' | head -n 1)"
  if [[ -n "$TRACE_FILE" ]] && "$BIN/emprofile" --outfile="$T11/prof_dir/report.html" "$TRACE_FILE" >/dev/null 2>&1 && [[ -s "$T11/prof_dir/report.html" ]]; then
    pass "P6 EMPROFILE=1 trace JSON -> emprofile HTML timeline"
  else
    fail "P6 EMPROFILE=1" "missing trace or HTML report"
  fi
else
  fail "P6 EMPROFILE=1 compile" "$(tail -n 6 "$T11/prof1.log" | tr '\n' ' ')"
fi

PROF2_ERR="$(EMPROFILE=2 "$BIN/emcc" -O1 "$T5/hello.c" -o "$T11/prof2_app.js" 2>&1)"
if grep -q "profiler:INFO:" <<<"$PROF2_ERR" && grep -q "took" <<<"$PROF2_ERR"; then
  pass "P6 EMPROFILE=2 live stderr block profiling"
else
  fail "P6 EMPROFILE=2" "$PROF2_ERR"
fi

# 11g. QED64 / lean4@qed64-wasm64 Drop-in Equivalence Regression (wasm64 + mimalloc + pthreads + legacy EH + NODEFS/WORKERFS + PROXY_TO_PTHREAD)
cat > "$T11/qed64_equiv.cpp" <<'EOF'
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <pthread.h>
#include <stdexcept>
#include <emscripten.h>

extern "C" {
  EMSCRIPTEN_KEEPALIVE int keep_entry(int x) { return x * 3 + 1; }
}

static void* worker_fn(void* arg) {
  int* p = (int*)arg;
  *p = keep_entry(*p);
  return nullptr;
}

int main(int argc, char** argv) {
  int caught = 0;
  try { throw std::runtime_error("qed64-eh"); } catch (const std::exception&) { caught = 1; }
  int val = 14;
  pthread_t th;
  if (pthread_create(&th, nullptr, worker_fn, &val) != 0) return 2;
  pthread_join(th, nullptr);
  FILE* f = fopen("/etc/hostname", "rb");
  int read_ok = 0;
  if (f) {
    char buf[16];
    size_t n = fread(buf, 1, sizeof(buf), f);
    read_ok = (n >= 0) ? 1 : 0;
    fclose(f);
  }
  printf("QED64_EQUIV bits=%zu caught=%d worker=%d arg=%s\n",
         sizeof(void*) * 8, caught, val, argc > 1 ? argv[1] : "none");
  fflush(stdout);
  return 0;
}
EOF
cat > "$T11/qed64_exports.txt" <<'EOF'
# QED64 export list with inline comments
_main # entry point
_keep_entry # kept out of line
_malloc
_free
EOF
if "$BIN/emcc" -O3 "$T11/qed64_equiv.cpp" \
    -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1 -pthread -m64 \
    -sALLOW_MEMORY_GROWTH=1 -sMALLOC=mimalloc -sDEFAULT_TO_CXX=1 \
    -lnodefs.js -lworkerfs.js -sEXIT_RUNTIME=1 -sERROR_ON_UNDEFINED_SYMBOLS=0 \
    -sALLOW_TABLE_GROWTH=1 --emit-symbol-map \
    -sEXPORTED_FUNCTIONS=@"$T11/qed64_exports.txt" \
    -sEXPORTED_RUNTIME_METHODS=ccall,callMain,FS,ENV,getValue,setValue,stringToNewUTF8,UTF8ToString,NODEFS,WORKERFS \
    -sSTACK_SIZE=16777216 -sINITIAL_MEMORY=134217728 -sMAXIMUM_MEMORY=17179869184 \
    -sDEFAULT_PTHREAD_STACK_SIZE=8388608 -sPROXY_TO_PTHREAD=1 -sPTHREAD_POOL_SIZE=24 \
    -o "$T11/qed64_equiv.js" >"$T11/qed64.log" 2>&1; then
  if grep -q "pthreadPoolSize = 24" "$T11/qed64_equiv.js" || grep -q "pthreadPoolSize=24" "$T11/qed64_equiv.js"; then
    pass "QED64 wasm64: PTHREAD_POOL_SIZE=24 emitted"
  else
    fail "QED64 wasm64: PTHREAD_POOL_SIZE=24" "missing pthreadPoolSize=24"
  fi
  if grep -q ":keep_entry$" "$T11/qed64_equiv.js.symbols" && grep -q ":__lockfile$" "$T11/qed64_equiv.js.symbols"; then
    pass "QED64 wasm64: --emit-symbol-map keeps exported fn out-of-line & __lockfile real"
  else
    fail "QED64 wasm64: symbol map" "missing keep_entry or __lockfile"
  fi
  if grep -q "doChunkedIO" "$T11/qed64_equiv.js" && grep -q "HEAPU64" "$T11/qed64_equiv.js" && ! grep -q "Cannot enlarge memory arrays" "$T11/qed64_equiv.js"; then
    pass "QED64 wasm64: NODEFS chunked IO, HEAPU64 SIZE_TYPE, ABORTING_MALLOC=0"
  else
    fail "QED64 wasm64: glue invariants" "missing doChunkedIO/HEAPU64 or unexpected aborting malloc"
  fi
  QED_OUT="$(timeout 10 "$NODE_BIN" "$T11/qed64_equiv.js" ok-arg 2>&1 || true)"
  if grep -q "QED64_EQUIV bits=64 caught=1 worker=43 arg=ok-arg" <<<"$QED_OUT"; then
    pass "QED64 wasm64: live execution (64-bit, mimalloc, pthreads, legacy EH, PROXY_TO_PTHREAD)"
  else
    fail "QED64 wasm64: live execution" "$QED_OUT"
  fi
else
  fail "QED64 wasm64 compile" "$(tail -n 10 "$T11/qed64.log" | tr '\n' ' ')"
fi

# 11h. Phase G2: Asyncify Wasm EH (modern try_table & legacy try/catch), Wasm2Js (SIMD/EH/Memory64), Live SPLIT_MODULE
cat > "$T11/g2_async_eh.cpp" <<'EOF'
#include <cstdio>
#include <stdexcept>
#include <emscripten.h>
__attribute__((noinline)) void sleep_then_throw(int x) {
  emscripten_sleep(5);
  if (x > 0) throw std::runtime_error("after-sleep");
}
int main() {
  int stage = 0;
  try {
    stage = 1;
    sleep_then_throw(42);
    stage = 99;
  } catch (const std::runtime_error& e) {
    emscripten_sleep(5);
    stage = 2;
    printf("ASYNC_EH=%s,stage=%d\n", e.what(), stage);
  }
  return 0;
}
EOF
if "$BIN/em++" -O1 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0 -sASYNCIFY=1 "$T11/g2_async_eh.cpp" -o "$T11/g2_async_eh_mod.js" >"$T11/g2_aeh_mod.log" 2>&1; then
  check_eq "G2 ASYNCIFY=1 + modern exnref try_table Wasm EH" "$("$NODE_BIN" "$T11/g2_async_eh_mod.js" 2>&1)" "ASYNC_EH=after-sleep,stage=2"
else
  fail "G2 ASYNCIFY=1 + modern Wasm EH compile" "$(tail -n 6 "$T11/g2_aeh_mod.log" | tr '\n' ' ')"
fi
if "$BIN/em++" -O1 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1 -sASYNCIFY=1 "$T11/g2_async_eh.cpp" -o "$T11/g2_async_eh_leg.js" >"$T11/g2_aeh_leg.log" 2>&1; then
  check_eq "G2 ASYNCIFY=1 + legacy try/catch Wasm EH" "$("$NODE_BIN" "$T11/g2_async_eh_leg.js" 2>&1)" "ASYNC_EH=after-sleep,stage=2"
else
  fail "G2 ASYNCIFY=1 + legacy Wasm EH compile" "$(tail -n 6 "$T11/g2_aeh_leg.log" | tr '\n' ' ')"
fi

cat > "$T11/g2_w2j_simd.c" <<'EOF'
#include <stdio.h>
#include <wasm_simd128.h>
__attribute__((noinline)) int simd_work(int a, int b) {
  v128_t va = wasm_i32x4_make(a, a+1, a+2, a+3);
  v128_t vb = wasm_i32x4_make(b, b*2, b*3, b*4);
  v128_t vc = wasm_i32x4_add(va, vb);
  v128_t vd = wasm_i32x4_shl(vc, 1);
  v128_t cmp = wasm_i32x4_gt(vd, wasm_i32x4_splat(10));
  int bm = wasm_i32x4_bitmask(cmp);
  v128_t fa = wasm_f32x4_make(1.5f, 2.5f, 3.5f, 4.5f);
  v128_t fb = wasm_f32x4_mul(fa, wasm_f32x4_splat(2.0f));
  int fsum = (int)(wasm_f32x4_extract_lane(fb, 0) + wasm_f32x4_extract_lane(fb, 3));
  return wasm_i32x4_extract_lane(vd, 2) + bm * 100 + fsum * 1000;
}
int main(void) { printf("W2J_SIMD=%d\n", simd_work(3, 4)); return 0; }
EOF
if "$BIN/emcc" -O1 -msimd128 -sWASM=0 -sALLOW_UNVERIFIED_WASM2JS=1 "$T11/g2_w2j_simd.c" -o "$T11/g2_w2j_simd.js" >"$T11/g2_w2j_simd.log" 2>&1; then
  check_eq "G2 Wasm2Js + SIMD128 (i32x4/shl/gt/bitmask/f32x4)" "$("$NODE_BIN" "$T11/g2_w2j_simd.js" 2>&1)" "W2J_SIMD=13534"
else
  fail "G2 Wasm2Js + SIMD128 compile" "$(tail -n 6 "$T11/g2_w2j_simd.log" | tr '\n' ' ')"
fi

cat > "$T11/g2_w2j_eh.cpp" <<'EOF'
#include <cstdio>
#include <stdexcept>
__attribute__((noinline)) void boom(int x) { if (x == 7) throw std::runtime_error("w2j-boom"); }
int main() {
  try { boom(7); } catch (const std::runtime_error& e) { printf("W2J_EH=%s\n", e.what()); }
  return 0;
}
EOF
if "$BIN/em++" -O1 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0 -sWASM=0 -sALLOW_UNVERIFIED_WASM2JS=1 "$T11/g2_w2j_eh.cpp" -o "$T11/g2_w2j_eh.js" >"$T11/g2_w2j_eh.log" 2>&1; then
  check_eq "G2 Wasm2Js + modern try_table Wasm EH" "$("$NODE_BIN" "$T11/g2_w2j_eh.js" 2>&1)" "W2J_EH=w2j-boom"
else
  fail "G2 Wasm2Js + modern Wasm EH compile" "$(tail -n 6 "$T11/g2_w2j_eh.log" | tr '\n' ' ')"
fi
if "$BIN/em++" -O1 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1 -sWASM=0 -sALLOW_UNVERIFIED_WASM2JS=1 "$T11/g2_w2j_eh.cpp" -o "$T11/g2_w2j_eh_leg.js" >"$T11/g2_w2j_eh_leg.log" 2>&1; then
  check_eq "G2 Wasm2Js + legacy try/catch Wasm EH" "$("$NODE_BIN" "$T11/g2_w2j_eh_leg.js" 2>&1)" "W2J_EH=w2j-boom"
else
  fail "G2 Wasm2Js + legacy Wasm EH compile" "$(tail -n 6 "$T11/g2_w2j_eh_leg.log" | tr '\n' ' ')"
fi

cat > "$T11/g2_w2j_m64.c" <<'EOF'
#include <stdio.h>
#include <stdlib.h>
int main(void) {
  int *p = (int*)malloc(4 * sizeof(int));
  for (int i = 0; i < 4; i++) p[i] = (i + 1) * 10;
  printf("W2J_M64=bits:%zu,sum:%d\n", sizeof(void*) * 8, p[0]+p[1]+p[2]+p[3]);
  free(p);
  return 0;
}
EOF
if ! "$BIN/emcc" -O1 -sMEMORY64=1 -sWASM=0 -sALLOW_UNVERIFIED_WASM2JS=1 "$T11/g2_w2j_m64.c" -o "$T11/g2_w2j_m64.js" >"$T11/g2_w2j_m64.log" 2>&1 \
    && grep -q "WASM2JS is not compatible with MEMORY64" "$T11/g2_w2j_m64.log"; then
  pass "Track B+ #54 INCOMPATIBLE_SETTINGS rejects WASM2JS + MEMORY64 (matches upstream Emscripten 7.0.3)"
else
  fail "Track B+ #54 WASM2JS + MEMORY64 incompatible check" "$(tail -n 6 "$T11/g2_w2j_m64.log" | tr '\n' ' ')"
fi

cat > "$T11/g2_split.c" <<'EOF'
#include <emscripten.h>
static int g_factor = 7;
EMSCRIPTEN_KEEPALIVE int deferred_compute(int x) { return x * g_factor + 3; }
EMSCRIPTEN_KEEPALIVE int entry_call(int x) { return deferred_compute(x) + 1; }
EOF
if "$BIN/emcc" -O1 -g "$T11/g2_split.c" --no-entry -sSTANDALONE_WASM=1 -sEXPORTED_FUNCTIONS=_entry_call,_deferred_compute -o "$T11/g2_split.wasm" >"$T11/g2_split.log" 2>&1 \
    && echo '{"deferred_chunk": ["deferred_compute"]}' > "$T11/g2_manifest.json" \
    && "$BIN/empath-split" "$T11/g2_split.wasm" "$T11/g2_manifest.json" -o "$T11/g2_primary.wasm" >>"$T11/g2_split.log" 2>&1; then
  run_check "G2 SPLIT_MODULE primary passes wasm-validate" "$WASM_VALIDATE" "$T11/g2_primary.wasm"
  run_check "G2 SPLIT_MODULE deferred chunk passes wasm-validate" "$WASM_VALIDATE" "$T11/deferred_chunk.wasm"
  SPLIT_OUT="$("$NODE_BIN" -e "
    const fs = require('fs');
    (async () => {
      const { instance: prim } = await WebAssembly.instantiate(fs.readFileSync('$T11/g2_primary.wasm'), {
        wasi_snapshot_preview1: { proc_exit(){}, fd_write(){return 0;}, fd_close(){return 0;}, fd_seek(){return 0;} }
      });
      const { instance: sec } = await WebAssembly.instantiate(fs.readFileSync('$T11/deferred_chunk.wasm'), { primary: prim.exports });
      console.log('SPLIT_LIVE=' + prim.exports.entry_call(5) + ',direct=' + sec.exports.deferred_compute(5));
    })();
  " 2>&1)"
  check_eq "G2 SPLIT_MODULE deferred chunk hot-patches primary table at runtime" "$SPLIT_OUT" "SPLIT_LIVE=39,direct=38"
else
  fail "G2 SPLIT_MODULE / empath-split" "$(tail -n 6 "$T11/g2_split.log" | tr '\n' ' ')"
fi

# 11i. Phase G3 & G5: MINIMAL_RUNTIME=1 live, --closure 2 + --externs, Pure Lean Embind --emit-tsd, live WASM_WORKERS=1
cat > "$T11/g3_min.c" <<'EOF'
#include <emscripten.h>
EMSCRIPTEN_KEEPALIVE int add_min(int a, int b) { return a + b; }
EOF
cat > "$T11/g3_min_pre.js" <<'EOF'
function ready() { console.log("MIN_READY=" + _add_min(19, 23)); }
EOF
if "$BIN/emcc" -O1 -sMINIMAL_RUNTIME=1 --no-entry --pre-js "$T11/g3_min_pre.js" -sEXPORTED_FUNCTIONS=_add_min "$T11/g3_min.c" -o "$T11/g3_min.js" >"$T11/g3_min.log" 2>&1; then
  check_eq "G3 MINIMAL_RUNTIME=1 live execution in Node" "$("$NODE_BIN" "$T11/g3_min.js" 2>&1)" "MIN_READY=42"
else
  fail "G3 MINIMAL_RUNTIME=1 compile" "$(tail -n 6 "$T11/g3_min.log" | tr '\n' ' ')"
fi

cat > "$T11/g3_ext.js" <<'EOF'
var obj = { __externKeepProp: 1 };
EOF
cat > "$T11/g3_clos_pre.js" <<'EOF'
function myTinyAdd(a, b) { return a + b; }
var __c2obj = { __internalCounterProp: 10, __externKeepProp: 7 };
__c2obj.__internalCounterProp += 5;
Module["c2check"] = function() { return myTinyAdd(10, __c2obj.__internalCounterProp) + __c2obj.__externKeepProp; };
EOF
if "$BIN/emcc" -O3 --closure 2 -sALLOW_UNVERIFIED_CLOSURE=1 --closure-args="--externs=$T11/g3_ext.js" --pre-js "$T11/g3_clos_pre.js" -sMODULARIZE=1 --no-entry -sEXPORTED_FUNCTIONS=_add_min "$T11/g3_min.c" -o "$T11/g3_clos2.js" >"$T11/g3_clos2.log" 2>&1; then
  C2_OUT="$("$NODE_BIN" -e "require('$T11/g3_clos2.js')().then(m => console.log('CLOS2=' + m.c2check() + ',add=' + m._add_min(1,2)))" 2>&1)"
  check_eq "G3 --closure 2 + --closure-args=--externs live execution" "$C2_OUT" "CLOS2=32,add=3"
  if grep -q "__externKeepProp" "$T11/g3_clos2.js" && ! grep -q "__internalCounterProp" "$T11/g3_clos2.js" && ! grep -q "function myTinyAdd" "$T11/g3_clos2.js"; then
    pass "G3 --closure 2 preserves extern prop, mangles internal prop, inlines small helper"
  else
    fail "G3 --closure 2 AST invariants" "extern/mangle/inline check failed"
  fi
else
  fail "G3 --closure 2 compile" "$(tail -n 6 "$T11/g3_clos2.log" | tr '\n' ' ')"
fi

cat > "$T11/g5_emb.cpp" <<'EOF'
#include <emscripten/bind.h>
using namespace emscripten;
enum class Color { Red = 0, Green = 1, Blue = 2 };
struct Vec2 { double x; double y; };
int lerp_int(int a, int b) { return (a + b) / 2; }
class Box {
  int val_;
public:
  Box(int v) : val_(v) {}
  int getVal() const { return val_; }
  void setVal(int v) { val_ = v; }
  int scale(int k) const { return val_ * k; }
  static int magic() { return 7; }
};
EMSCRIPTEN_BINDINGS(my_mod) {
  function("lerpInt", &lerp_int);
  enum_<Color>("Color").value("Red", Color::Red).value("Green", Color::Green).value("Blue", Color::Blue);
  value_object<Vec2>("Vec2").field("x", &Vec2::x).field("y", &Vec2::y);
  class_<Box>("Box").constructor<int>().property("val", &Box::getVal, &Box::setVal).function("scale", &Box::scale).class_function("magic", &Box::magic);
}
EOF
if "$BIN/em++" -O1 --bind -sMODULARIZE=1 --emit-tsd "$T11/g5_emb.d.ts" "$T11/g5_emb.cpp" -o "$T11/g5_emb.js" >"$T11/g5_emb.log" 2>&1; then
  if grep -q "export interface ClassHandle" "$T11/g5_emb.d.ts" \
     && grep -q "export interface Box extends ClassHandle" "$T11/g5_emb.d.ts" \
     && grep -q "scale(_a0: number): number;" "$T11/g5_emb.d.ts" \
     && grep -q "magic(): number;" "$T11/g5_emb.d.ts" \
     && grep -q "export interface ColorEnum" "$T11/g5_emb.d.ts" \
     && grep -q "export interface Vec2" "$T11/g5_emb.d.ts" \
     && grep -q "lerpInt(_a0: number, _a1: number): number;" "$T11/g5_emb.d.ts"; then
    pass "G5 Pure Lean Embind --emit-tsd emits classes, ctors, props, methods, statics, enums, value_objects & fns"
  else
    fail "G5 Embind --emit-tsd contents" "$(cat "$T11/g5_emb.d.ts" | tr '\n' ' ')"
  fi
else
  fail "G5 Embind --emit-tsd compile" "$(tail -n 6 "$T11/g5_emb.log" | tr '\n' ' ')"
fi

cat > "$T11/g5_ww.c" <<'EOF'
#include <stdio.h>
#include <emscripten.h>
#include <emscripten/wasm_worker.h>
void back_on_main(int val) {
  printf("WW_LIVE=%d\n", val);
  fflush(stdout);
  emscripten_terminate_all_wasm_workers();
  emscripten_force_exit(0);
}
void worker_func(int a, int b) {
  emscripten_wasm_worker_post_function_vi(EMSCRIPTEN_WASM_WORKER_ID_PARENT, back_on_main, a * b + 2);
}
int main(void) {
  emscripten_wasm_worker_t w = emscripten_malloc_wasm_worker(16384);
  emscripten_wasm_worker_post_function_vii(w, worker_func, 8, 5);
  emscripten_exit_with_live_runtime();
  return 0;
}
EOF
if "$BIN/emcc" -O1 -sWASM_WORKERS=1 -sEXIT_RUNTIME=1 "$T11/g5_ww.c" -o "$T11/g5_ww.js" >"$T11/g5_ww.log" 2>&1; then
  check_eq "G5 live multi-threaded WASM_WORKERS=1 spawn + post_function round-trip" "$(timeout 10 "$NODE_BIN" "$T11/g5_ww.js" 2>&1)" "WW_LIVE=42"
else
  fail "G5 WASM_WORKERS=1 compile" "$(tail -n 6 "$T11/g5_ww.log" | tr '\n' ' ')"
fi

# 11j. Phase G4: All 29 Official + Contrib Ports & Option Wiring (contrib.lua, contrib.libwebp, libjpeg, giflib, boost_headers, sdl2_image:formats=png,jpg)
cat > "$T11/g4_lua.c" <<'EOF'
#include <stdio.h>
#include <lua.h>
#include <lauxlib.h>
#include <lualib.h>
int main(void) {
  lua_State *L = luaL_newstate();
  luaL_openlibs(L);
  luaL_dostring(L, "ans = 6 * 7");
  lua_getglobal(L, "ans");
  printf("PORT_LUA=%d\n", (int)lua_tointeger(L, -1));
  lua_close(L);
  return 0;
}
EOF
if "$BIN/emcc" -O1 --use-port=contrib.lua "$T11/g4_lua.c" -o "$T11/g4_lua.js" >"$T11/g4_lua.log" 2>&1; then
  check_eq "G4 contrib.lua (Lua 5.5.0 VM in Wasm)" "$("$NODE_BIN" "$T11/g4_lua.js" 2>&1)" "PORT_LUA=42"
else
  fail "G4 contrib.lua compile" "$(tail -n 6 "$T11/g4_lua.log" | tr '\n' ' ')"
fi

cat > "$T11/g4_webp.c" <<'EOF'
#include <stdio.h>
#include <webp/decode.h>
int main(void) { printf("PORT_WEBP=%x\n", WebPGetDecoderVersion() >> 8); return 0; }
EOF
if "$BIN/emcc" -O1 --use-port=contrib.libwebp "$T11/g4_webp.c" -o "$T11/g4_webp.js" >"$T11/g4_webp.log" 2>&1; then
  check_eq "G4 contrib.libwebp (libwebp 1.6.0 + sharpyuv)" "$("$NODE_BIN" "$T11/g4_webp.js" 2>&1)" "PORT_WEBP=106"
else
  fail "G4 contrib.libwebp compile" "$(tail -n 6 "$T11/g4_webp.log" | tr '\n' ' ')"
fi

cat > "$T11/g4_jpeg.c" <<'EOF'
#include <stdio.h>
#include <jpeglib.h>
int main(void) {
  struct jpeg_compress_struct cinfo;
  struct jpeg_error_mgr jerr;
  cinfo.err = jpeg_std_error(&jerr);
  jpeg_create_compress(&cinfo);
  printf("PORT_JPEG=%d\n", JPEG_LIB_VERSION);
  jpeg_destroy_compress(&cinfo);
  return 0;
}
EOF
if "$BIN/emcc" -O1 -sUSE_LIBJPEG=1 "$T11/g4_jpeg.c" -o "$T11/g4_jpeg.js" >"$T11/g4_jpeg.log" 2>&1; then
  check_eq "G4 official port libjpeg" "$("$NODE_BIN" "$T11/g4_jpeg.js" 2>&1)" "PORT_JPEG=90"
else
  fail "G4 libjpeg compile" "$(tail -n 6 "$T11/g4_jpeg.log" | tr '\n' ' ')"
fi

cat > "$T11/g4_gif.c" <<'EOF'
#include <stdio.h>
#include <gif_lib.h>
int main(void) {
  ColorMapObject *cm = GifMakeMapObject(4, NULL);
  printf("PORT_GIF=%d\n", cm ? cm->ColorCount : -1);
  GifFreeMapObject(cm);
  return 0;
}
EOF
if "$BIN/emcc" -O1 -sUSE_GIFLIB=1 "$T11/g4_gif.c" -o "$T11/g4_gif.js" >"$T11/g4_gif.log" 2>&1; then
  check_eq "G4 official port giflib" "$("$NODE_BIN" "$T11/g4_gif.js" 2>&1)" "PORT_GIF=4"
else
  fail "G4 giflib compile" "$(tail -n 6 "$T11/g4_gif.log" | tr '\n' ' ')"
fi

cat > "$T11/g4_boost.cpp" <<'EOF'
#include <cstdio>
#include <boost/version.hpp>
#include <boost/algorithm/string.hpp>
#include <string>
int main() {
  std::string s = "lean_emscripten";
  boost::to_upper(s);
  printf("PORT_BOOST=%d,%s\n", BOOST_VERSION, s.c_str());
  return 0;
}
EOF
if "$BIN/em++" -O1 -sUSE_BOOST_HEADERS=1 "$T11/g4_boost.cpp" -o "$T11/g4_boost.js" >"$T11/g4_boost.log" 2>&1; then
  check_eq "G4 official port boost_headers" "$("$NODE_BIN" "$T11/g4_boost.js" 2>&1)" "PORT_BOOST=108300,LEAN_EMSCRIPTEN"
else
  fail "G4 boost_headers compile" "$(tail -n 6 "$T11/g4_boost.log" | tr '\n' ' ')"
fi

cat > "$T11/g4_sdl2img.c" <<'EOF'
#include <stdio.h>
#include <SDL2/SDL.h>
#include <SDL2/SDL_image.h>
int main(void) {
  SDL_version v;
  SDL_GetVersion(&v);
  const SDL_version *iv = IMG_Linked_Version();
  printf("PORT_SDL2=%d.%d.%d,IMG=%d.%d.%d\n", v.major, v.minor, v.patch, iv->major, iv->minor, iv->patch);
  return 0;
}
EOF
if "$BIN/emcc" -O1 --use-port=sdl2_image:formats=png,jpg "$T11/g4_sdl2img.c" -o "$T11/g4_sdl2img.js" >"$T11/g4_sdl2img.log" 2>&1; then
  check_eq "G4 sdl2 + sdl2_image:formats=png,jpg option-wired port variant" "$("$NODE_BIN" "$T11/g4_sdl2img.js" 2>&1)" "PORT_SDL2=2.32.10,IMG=2.6.0"
else
  fail "G4 sdl2_image:formats=png,jpg compile" "$(tail -n 6 "$T11/g4_sdl2img.log" | tr '\n' ' ')"
fi

# 11k. Phase G7: Standalone Zero-emsdk Distribution Bundle & Windows .cmd Wrappers
DIST_TEST="$T11/dist_prefix"
if bash "$REPO_ROOT/scripts/bundle-dist.sh" "$DIST_TEST" --with-cache >"$T11/bundle.log" 2>&1; then
  POSIX_CNT=$(find "$DIST_TEST/bin" -maxdepth 1 -type f ! -name "*.cmd" ! -name "lean-emscripten" | wc -l)
  WIN_CNT=$(find "$DIST_TEST/bin" -maxdepth 1 -type f -name "*.cmd" | wc -l)
  if [[ "$POSIX_CNT" -eq 23 && "$WIN_CNT" -eq 23 ]]; then
    pass "G7 bundle-dist.sh packaged 23 POSIX + 23 Windows (.cmd) standalone wrappers"
  else
    fail "G7 bundle-dist wrapper counts" "posix=$POSIX_CNT win=$WIN_CNT"
  fi
  if [[ -f "$DIST_TEST/cmake/Modules/Platform/Emscripten.cmake" && -f "$DIST_TEST/share/emscripten/src/settings.js" ]]; then
    pass "G7 bundle-dist.sh packaged self-contained cmake/ and share/emscripten/ assets"
  else
    fail "G7 bundle-dist layout" "missing cmake or share/emscripten"
  fi
  # Prove zero-emsdk auto-discovery with HOME=/nonexistent, EMSDK=, EMSCRIPTEN_ROOT=, EM_CACHE=
  cat > "$T11/g7_standalone.c" <<'EOF'
#include <stdio.h>
#include <sys/utsname.h>
int main(void) {
  struct utsname u;
  uname(&u);
  printf("STANDALONE=%s:%d\n", u.release, 6 * 7);
  return 0;
}
EOF
  if env -i HOME="/nonexistent" PATH="$ISO_BIN:/usr/bin:/bin" \
       "$DIST_TEST/bin/emcc" -O2 "$T11/g7_standalone.c" -o "$T11/g7_standalone.js" >"$T11/g7_std.log" 2>&1; then
    DIST_ROOT="$(env -i HOME="/nonexistent" PATH="$ISO_BIN:/usr/bin:/bin" "$DIST_TEST/bin/em-config" EMSCRIPTEN_ROOT 2>&1)"
    if [[ "$DIST_ROOT" == "$DIST_TEST/share/emscripten" ]]; then
      pass "G7 standalone zero-emsdk auto-discovered $DIST_ROOT"
    else
      fail "G7 standalone EMSCRIPTEN_ROOT discovery" "got=$DIST_ROOT expected=$DIST_TEST/share/emscripten"
    fi
    check_eq "G7 standalone zero-emsdk compile+run in Node" "$("$NODE_BIN" "$T11/g7_standalone.js" 2>&1)" "STANDALONE=7.0.3:42"
  else
    fail "G7 standalone zero-emsdk compile" "$(tail -n 6 "$T11/g7_std.log" | tr '\n' ' ')"
  fi
else
  fail "G7 bundle-dist.sh" "$(tail -n 6 "$T11/bundle.log" | tr '\n' ' ')"
fi

# ---------------------------------------------------------------------------
# 12. GitHub Issues #1-#7 Regression Suite (Browser, HTML, Numeric, Fail-Closed, Compile Parity, Opt, Version)
# ---------------------------------------------------------------------------
echo ""
echo "[12/12] Issues #1-#7 Regression Suite (Browser NODEFS, HTML Shell, 0o022, Fail-Closed, .o Parity, CFG Inline, Version)"
T12="$WORKDIR/t12"
mkdir -p "$T12"

# Issue #1: `-lnodefs.js` must NOT pull in `libnodepath.js` / `require('node:path')` in browser/Web Worker!
cat > "$T12/i1.c" <<'EOF'
#include <stdio.h>
int main(void) {
  puts("HELLO_BROWSER_NODEFS");
  return 0;
}
EOF
if "$BIN/emcc" -O2 "$T12/i1.c" -lnodefs.js -sEXPORTED_RUNTIME_METHODS=FS,NODEFS -o "$T12/i1.js" >"$T12/i1.log" 2>&1; then
  if grep -q "require('node:path')" "$T12/i1.js" || grep -q 'require("node:path")' "$T12/i1.js"; then
    fail "Issue #1: -lnodefs.js avoids node:path require" "found require('node:path') in output JS"
  else
    pass "Issue #1: -lnodefs.js does not emit require('node:path')"
  fi
  # Execute in a clean browser-like VM context with NO `require` and NO `process`!
  I1_VM_OUT="$("$NODE_BIN" -e "
    const fs = require('fs');
    const vm = require('vm');
    const code = fs.readFileSync(process.argv[1], 'utf8');
    const wasmBytes = fs.readFileSync(process.argv[2]);
    const logs = [];
    const ctx = {
      console, setTimeout, clearTimeout, URL, TextDecoder, TextEncoder,
      Uint8Array, Int8Array, Uint16Array, Int16Array, Uint32Array, Int32Array,
      Float32Array, Float64Array, BigInt64Array, BigUint64Array, ArrayBuffer, DataView,
      WebAssembly, Math, Number, String, Boolean, Object, Array, Error, TypeError, RangeError,
      Promise, Map, Set, Symbol, RegExp, Date, JSON, parseInt, parseFloat, isNaN, isFinite,
      performance: { now: () => 0 },
      crypto: { getRandomValues: (a) => a },
      fetch: async () => new Response(wasmBytes, { status: 200, headers: { 'content-type': 'application/wasm' } }),
      Module: {
        print: (s) => logs.push(s),
        printErr: (s) => logs.push('ERR:' + s),
        postRun: [() => { console.log(logs.join('|')); }]
      }
    };
    ctx.self = ctx;
    ctx.window = ctx;
    ctx.globalThis = ctx;
    vm.runInNewContext(code, ctx);
  " "$T12/i1.js" "$T12/i1.wasm" 2>&1)"
  check_eq "Issue #1: -lnodefs.js runs cleanly in browser-like VM without require/process" "$I1_VM_OUT" "HELLO_BROWSER_NODEFS"
else
  fail "Issue #1: -lnodefs.js compile" "$(tail -n 6 "$T12/i1.log" | tr '\n' ' ')"
fi

if "$BIN/emcc" -O2 "$T12/i1.c" -lnodefs.js -sENVIRONMENT=web -o "$T12/i1_web.js" >"$T12/i1_web.log" 2>&1; then
  if grep -q "require('node:path')" "$T12/i1_web.js" || grep -q 'require("node:path")' "$T12/i1_web.js"; then
    fail "Issue #1: -lnodefs.js -sENVIRONMENT=web avoids node:path" "found require('node:path')"
  else
    pass "Issue #1: -lnodefs.js -sENVIRONMENT=web clean"
  fi
else
  fail "Issue #1: -lnodefs.js -sENVIRONMENT=web compile" "$(tail -n 6 "$T12/i1_web.log" | tr '\n' ' ')"
fi

# Issue #2: HTML shell preprocessing (`#if`/`#else`/`#endif`, `{{{ EXPORT_NAME }}}`, `{{{ SHELL_CSS }}}`, `{{{ SHELL_LOGO }}}`)
if "$BIN/emcc" -O1 "$T12/i1.c" -o "$T12/page.html" >"$T12/i2_html.log" 2>&1; then
  if grep -Eq '^[[:space:]]*#(if|else|endif)\b|\{\{\{' "$T12/page.html"; then
    fail "Issue #2: default shell.html has no raw #if or {{{ placeholders" "$(grep -En '^[[:space:]]*#(if|else|endif)\b|\{\{\{' "$T12/page.html" | head -n 3)"
  else
    pass "Issue #2: default shell.html preprocessed with zero raw #if or {{{ placeholders"
  fi
  if grep -q "data:image/png;base64," "$T12/page.html"; then
    pass "Issue #2: default shell.html embeds base64 SHELL_LOGO PNG"
  else
    fail "Issue #2: default shell.html embeds base64 SHELL_LOGO PNG" "missing data:image/png;base64,"
  fi
  I2_JS_CHECK="$("$NODE_BIN" -e "
    const fs = require('fs');
    const html = fs.readFileSync(process.argv[1], 'utf8');
    let count = 0;
    for (const m of html.matchAll(/<script\b[^>]*>([\s\S]*?)<\/script>/gi)) {
      if (m[1].trim().length > 0) { new Function(m[1]); count++; }
    }
    console.log('PARSED_' + count);
  " "$T12/page.html" 2>&1)"
  if [[ "$I2_JS_CHECK" == PARSED_* && "$I2_JS_CHECK" != "PARSED_0" ]]; then
    pass "Issue #2: all inline <script> blocks in page.html parse cleanly ($I2_JS_CHECK)"
  else
    fail "Issue #2: page.html inline <script> parse" "$I2_JS_CHECK"
  fi
else
  fail "Issue #2: default page.html compile" "$(tail -n 6 "$T12/i2_html.log" | tr '\n' ' ')"
fi

if "$BIN/emcc" -O1 -sMODULARIZE=1 -sEXPORT_NAME=MyCustomMod "$T12/i1.c" -o "$T12/mod.html" >"$T12/i2_mod.log" 2>&1; then
  if ! grep -Eq '^[[:space:]]*#(if|else|endif)\b|\{\{\{' "$T12/mod.html" && grep -q "MyCustomMod" "$T12/mod.html"; then
    pass "Issue #2: MODULARIZE HTML expands EXPORT_NAME=MyCustomMod with zero raw directives"
  else
    fail "Issue #2: MODULARIZE HTML" "raw directives or missing MyCustomMod"
  fi
else
  fail "Issue #2: MODULARIZE HTML compile" "$(tail -n 6 "$T12/i2_mod.log" | tr '\n' ' ')"
fi

# Real headless Chromium smoke check for Issue #1 and Issue #2 when Chrome is available
if [[ -x "/usr/bin/google-chrome" ]]; then
  cat > "$T12/chrome_nodefs.html" <<'EOF'
<!doctype html><html><body><div id="out">PENDING</div>
<script>
var Module = {
  print: function(s) { document.getElementById('out').textContent = s; }
};
</script>
<script src="i1.js"></script>
</body></html>
EOF
  python3 -u -m http.server 0 --directory "$T12" >"$T12/http.log" 2>&1 &
  HTTP_PID=$!
  sleep 0.5
  HTTP_PORT=$(python3 -c '
import re, sys
s = open(sys.argv[1]).read()
m = re.search(r"port (\d+)", s)
print(m.group(1) if m else "")
' "$T12/http.log" 2>/dev/null || true)
  if [[ -n "$HTTP_PORT" ]]; then
    DOM_I1="$(timeout 15 /usr/bin/google-chrome --headless=new --no-sandbox --disable-gpu --virtual-time-budget=3000 --dump-dom "http://127.0.0.1:$HTTP_PORT/chrome_nodefs.html" 2>"$T12/chrome1.err" || true)"
    if grep -q "HELLO_BROWSER_NODEFS" <<<"$DOM_I1"; then
      pass "Issue #1: real headless Chromium executed -lnodefs.js build cleanly"
    else
      fail "Issue #1: headless Chromium -lnodefs.js" "$(tail -n 5 "$T12/chrome1.err" | tr '\n' ' ')"
    fi
    DOM_I2="$(timeout 15 /usr/bin/google-chrome --headless=new --no-sandbox --disable-gpu --enable-logging=stderr --v=0 --virtual-time-budget=3000 --dump-dom "http://127.0.0.1:$HTTP_PORT/page.html" 2>"$T12/chrome2.err" || true)"
    if grep -q "HELLO_BROWSER_NODEFS" "$T12/chrome2.err" && ! grep -Eq "Uncaught|SyntaxError|ReferenceError" "$T12/chrome2.err"; then
      pass "Issue #2: real headless Chromium executed default page.html shell cleanly with zero JS errors"
    else
      fail "Issue #2: headless Chromium page.html" "$(grep -E 'CONSOLE|Error' "$T12/chrome2.err" | tail -n 5 | tr '\n' ' ')"
    fi
  fi
  kill "$HTTP_PID" 2>/dev/null || true
  wait "$HTTP_PID" 2>/dev/null || true
fi

# Issue #3: JS numeric literals (`0o022` umask, `0b101`, `.5`, `5.`) preserved end-to-end
cat > "$T12/i3_umask.c" <<'EOF'
#include <stdio.h>
#include <fcntl.h>
#include <unistd.h>
#include <sys/stat.h>
#include <emscripten.h>
int main(void) {
  mode_t old = umask(0022);
  umask(old);
  EM_ASM({
    FS.mkdir('/host');
    FS.mount(NODEFS, { root: UTF8ToString($0) }, '/host');
  }, "/tmp");
  printf("UMASK=%03o\n", (unsigned)old);
  return 0;
}
EOF
cat > "$T12/i3_pre.js" <<'EOF'
var _i3_oct = 0o022;
var _i3_bin = 0b101010;
var _i3_f1 = .5;
var _i3_f2 = 5.;
Module['i3Check'] = function() { return [_i3_oct, _i3_bin, _i3_f1, _i3_f2].join(','); };
EOF
if "$BIN/emcc" -O2 "$T12/i3_umask.c" -lnodefs.js --pre-js "$T12/i3_pre.js" \
    -sEXPORTED_RUNTIME_METHODS=FS,NODEFS,UTF8ToString -o "$T12/i3_umask.js" >"$T12/i3.log" 2>&1; then
  I3_RUN="$("$NODE_BIN" "$T12/i3_umask.js" 2>&1)"
  check_eq "Issue #3: default FS umask is 0o022 (not 000!)" "$I3_RUN" "UMASK=022"
  I3_NODEFS_DIR="$T12/nodefs_host"
  mkdir -p "$I3_NODEFS_DIR"
  cat > "$T12/i3_file.c" <<'EOF'
#include <stdio.h>
#include <fcntl.h>
#include <unistd.h>
#include <emscripten.h>
int main(int argc, char** argv) {
  EM_ASM({
    FS.mkdir('/m');
    FS.mount(NODEFS, { root: UTF8ToString($0) }, '/m');
  }, argv[1]);
  int fd = open("/m/created.txt", O_CREAT | O_WRONLY | O_TRUNC, 0666);
  if (fd >= 0) { write(fd, "ok", 2); close(fd); }
  return 0;
}
EOF
  if "$BIN/emcc" -O2 "$T12/i3_file.c" -lnodefs.js -sEXPORTED_RUNTIME_METHODS=FS,NODEFS,UTF8ToString -o "$T12/i3_file.js" >"$T12/i3f.log" 2>&1; then
    (umask 0000 && "$NODE_BIN" "$T12/i3_file.js" "$I3_NODEFS_DIR") >/dev/null 2>&1 || true
    FILE_MODE="$(stat -c '%a' "$I3_NODEFS_DIR/created.txt" 2>/dev/null || echo missing)"
    check_eq "Issue #3: NODEFS created file respects 0o022 umask under host umask 0000 (mode 644, not 666)" "$FILE_MODE" "644"
  else
    fail "Issue #3: NODEFS file mode compile" "$(tail -n 6 "$T12/i3f.log" | tr '\n' ' ')"
  fi
  # Verify 0o022, 0b101010, .5, 5. survive -O2 JS AST optimizer intact
  if "$BIN/emcc" -O2 -sMODULARIZE=1 "$T12/i1.c" --pre-js "$T12/i3_pre.js" -o "$T12/i3_lits.js" >"$T12/i3l.log" 2>&1; then
    I3_LIT="$("$NODE_BIN" -e "require(process.argv[1])().then(m => console.log(m.i3Check()))" "$T12/i3_lits.js" 2>&1 | tail -n 1)"
    check_eq "Issue #3: 0o022, 0b101010, .5, 5. preserved through -O2 JS optimizer" "$I3_LIT" "18,42,0.5,5"
  else
    fail "Issue #3: JS numeric literals -O2 compile" "$(tail -n 6 "$T12/i3l.log" | tr '\n' ' ')"
  fi
else
  fail "Issue #3: umask compile" "$(tail -n 6 "$T12/i3.log" | tr '\n' ' ')"
fi

# Issue #4: Fail closed on missing JS lib, bad JS syntax at -O2, unknown EXPORTED_RUNTIME_METHODS, undefined data symbol
if "$BIN/emcc" -O1 "$T12/i1.c" --js-library "$T12/no_such_library.js" -o "$T12/i4_a.js" >"$T12/i4_a.log" 2>&1; then
  fail "Issue #4a: missing --js-library must fail closed" "exited 0 unexpectedly"
else
  pass "Issue #4a: missing --js-library fails closed"
fi

echo "function broken( { return 1;" > "$T12/bad_pre.js"
if "$BIN/emcc" -O2 "$T12/i1.c" --pre-js "$T12/bad_pre.js" -o "$T12/i4_b.js" >"$T12/i4_b.log" 2>&1; then
  fail "Issue #4b: malformed --pre-js at -O2 must fail closed" "exited 0 unexpectedly"
else
  pass "Issue #4b: malformed --pre-js at -O2 fails closed"
fi

if "$BIN/emcc" -O1 "$T12/i1.c" -sEXPORTED_RUNTIME_METHODS=noSuchMethod -o "$T12/i4_c.js" >"$T12/i4_c.log" 2>&1; then
  fail "Issue #4c: unknown EXPORTED_RUNTIME_METHODS must fail closed" "exited 0 unexpectedly"
else
  if grep -q "undefined exported symbol" "$T12/i4_c.log"; then
    pass "Issue #4c: unknown EXPORTED_RUNTIME_METHODS fails closed with upstream diagnostic"
  else
    fail "Issue #4c: unknown EXPORTED_RUNTIME_METHODS diagnostic" "$(cat "$T12/i4_c.log")"
  fi
fi

cat > "$T12/i4_undef_data.c" <<'EOF'
#include <stdio.h>
extern int missing_global_data;
int main(void) { printf("%d\n", missing_global_data); return 0; }
EOF
if "$BIN/emcc" -O1 -sERROR_ON_UNDEFINED_SYMBOLS=0 "$T12/i4_undef_data.c" -o "$T12/i4_d.js" >"$T12/i4_d.log" 2>&1; then
  fail "Issue #4d: undefined data symbol under ERROR_ON_UNDEFINED_SYMBOLS=0 must fail (--import-undefined, not --allow-undefined)" "exited 0 unexpectedly"
else
  pass "Issue #4d: undefined data symbol fails closed under ERROR_ON_UNDEFINED_SYMBOLS=0 (--import-undefined)"
fi

cat > "$T12/i4_undef_fn.c" <<'EOF'
extern int js_future_fn(int);
int main(void) { return js_future_fn(1); }
EOF
if "$BIN/emcc" -O1 -sERROR_ON_UNDEFINED_SYMBOLS=0 -sWARN_ON_UNDEFINED_SYMBOLS=0 "$T12/i4_undef_fn.c" -o "$T12/i4_e.js" >"$T12/i4_e.log" 2>&1; then
  pass "Issue #4e: undefined function symbol allowed under ERROR_ON_UNDEFINED_SYMBOLS=0 (--import-undefined)"
else
  fail "Issue #4e: undefined function symbol under ERROR_ON_UNDEFINED_SYMBOLS=0" "$(tail -n 6 "$T12/i4_e.log" | tr '\n' ' ')"
fi

# Issue #5: Compile flag parity & byte-for-byte identical `.o` vs upstream Emscripten 7.0.3!
cat > "$T12/i5_loop.c" <<'EOF'
#include <stdint.h>
uint64_t sum_strides(const uint64_t* arr, int n, int stride) {
  uint64_t acc = 0;
  for (int i = 0; i < n; i++) {
    acc = acc * 1315423911ULL + arr[i * stride];
  }
  return acc;
}
EOF
cat > "$T12/i5_cxx.cpp" <<'EOF'
#include <vector>
#include <numeric>
int cxx_sum(int n) {
  std::vector<int> v(n);
  std::iota(v.begin(), v.end(), 1);
  return std::accumulate(v.begin(), v.end(), 0);
}
EOF
if "$BIN/emcc" -O2 -c "$T12/i5_loop.c" -o "$T12/i5_lean.o" >"$T12/i5_lc.log" 2>&1 && \
   "$UPSTREAM_EMCC" -O2 -c "$T12/i5_loop.c" -o "$T12/i5_up.o" >"$T12/i5_uc.log" 2>&1; then
  if cmp -s "$T12/i5_lean.o" "$T12/i5_up.o"; then
    pass "Issue #5: C -O2 .o is byte-for-byte identical to upstream Emscripten 7.0.3"
  else
    fail "Issue #5: C -O2 .o parity" "bytes differ between lean-emscripten and stock 7.0.3"
  fi
else
  fail "Issue #5: C -O2 compile" "$(tail -n 4 "$T12/i5_lc.log" "$T12/i5_uc.log" | tr '\n' ' ')"
fi

if "$BIN/em++" -O2 -c "$T12/i5_cxx.cpp" -o "$T12/i5_lean_cxx.o" >"$T12/i5_lcxx.log" 2>&1 && \
   "$UPSTREAM_EMXX" -O2 -c "$T12/i5_cxx.cpp" -o "$T12/i5_up_cxx.o" >"$T12/i5_ucxx.log" 2>&1; then
  if cmp -s "$T12/i5_lean_cxx.o" "$T12/i5_up_cxx.o"; then
    pass "Issue #5: C++ -O2 .o is byte-for-byte identical to upstream Emscripten 7.0.3"
  else
    fail "Issue #5: C++ -O2 .o parity" "bytes differ between lean-emscripten and stock 7.0.3"
  fi
else
  fail "Issue #5: C++ -O2 compile" "$(tail -n 4 "$T12/i5_lcxx.log" "$T12/i5_ucxx.log" | tr '\n' ' ')"
fi

# Issue #6: Recursive function with single-caller structured-CFG helper chain executes accurately & passes wasm-validate
cat > "$T12/i6_cfg.c" <<'EOF'
#include <stdio.h>
__attribute__((noinline))
static int helper_leaf(int x) {
  if (x <= 1) return x + 3;
  if (x % 2 == 0) return x / 2 + 1;
  return x * 3 - 1;
}
__attribute__((noinline))
static int helper_mid(int x) {
  if (x < 0) return -helper_leaf(-x);
  return helper_leaf(x) + (x & 7);
}
static int rec_eval(int depth, int acc) {
  if (depth == 0) return acc;
  return rec_eval(depth - 1, (acc + helper_mid(depth)) & 0x7fffffff);
}
int main(void) {
  printf("CFG_REC=%d\n", rec_eval(100, 7));
  return 0;
}
EOF
if "$BIN/emcc" -O3 "$T12/i6_cfg.c" -o "$T12/i6_cfg.js" >"$T12/i6.log" 2>&1; then
  run_check "Issue #6: structured-CFG inlined wasm passes wasm-validate" "$WASM_VALIDATE" "$T12/i6_cfg.wasm"
  if "$UPSTREAM_EMCC" -O3 "$T12/i6_cfg.c" -o "$T12/i6_ref.js" >"$T12/i6_ref.log" 2>&1; then
    check_eq "Issue #6: structured-CFG inlined recursion matches upstream stdout" \
      "$("$NODE_BIN" "$T12/i6_cfg.js" 2>&1)" "$("$NODE_BIN" "$T12/i6_ref.js" 2>&1)"
  fi
else
  fail "Issue #6: structured-CFG compile" "$(tail -n 6 "$T12/i6.log" | tr '\n' ' ')"
fi

# Issue #7: Check Emscripten runtime assets version (`emscripten-version.txt`)
BAD_ASSETS="$T12/bad_assets"
mkdir -p "$BAD_ASSETS"
ln -s "$EMSCRIPTEN_DIR/src" "$BAD_ASSETS/src"
ln -s "$EMSCRIPTEN_DIR/system" "$BAD_ASSETS/system"
ln -s "$EMSCRIPTEN_DIR/html" "$BAD_ASSETS/html"
ln -s "$EMSCRIPTEN_DIR/media" "$BAD_ASSETS/media"
printf '"6.9.9"\n' > "$BAD_ASSETS/emscripten-version.txt"
if EMSCRIPTEN_ROOT="$BAD_ASSETS" EM_CACHE="${EM_CACHE:-$EMSCRIPTEN_DIR/cache}" "$BIN/emcc" -O0 "$T12/i1.c" -o "$T12/i7_bad.js" >"$T12/i7_bad.log" 2>&1; then
  fail "Issue #7: mismatched emscripten-version.txt must fail closed" "exited 0 unexpectedly"
else
  if grep -q "version mismatch" "$T12/i7_bad.log"; then
    pass "Issue #7: mismatched emscripten-version.txt fails closed"
  else
    fail "Issue #7: mismatched version error text" "$(cat "$T12/i7_bad.log")"
  fi
fi
if EMSCRIPTEN_ROOT="$BAD_ASSETS" EM_CACHE="${EM_CACHE:-$EMSCRIPTEN_DIR/cache}" EMCC_IGNORE_VERSION_MISMATCH=1 "$BIN/emcc" -O0 "$T12/i1.c" -o "$T12/i7_ok.js" >"$T12/i7_ok.log" 2>&1; then
  if grep -q "warning:" "$T12/i7_ok.log"; then
    pass "Issue #7: EMCC_IGNORE_VERSION_MISMATCH=1 overrides with explicit warning"
  else
    fail "Issue #7: EMCC_IGNORE_VERSION_MISMATCH=1 warning" "$(cat "$T12/i7_ok.log")"
  fi
else
  fail "Issue #7: EMCC_IGNORE_VERSION_MISMATCH=1 override" "$(tail -n 6 "$T12/i7_ok.log" | tr '\n' ' ')"
fi
rm -f "$BAD_ASSETS/emscripten-version.txt"
if EMSCRIPTEN_ROOT="$BAD_ASSETS" EM_CACHE="${EM_CACHE:-$EMSCRIPTEN_DIR/cache}" "$BIN/emcc" --check >"$T12/i7_miss.log" 2>&1; then
  fail "Issue #7: missing emscripten-version.txt must fail closed" "exited 0 unexpectedly"
else
  pass "Issue #7: missing emscripten-version.txt fails closed"
fi

echo ""
echo "=================================================================="
echo "E2E SUMMARY: $PASS passed, $FAIL failed"
if [[ "$FAIL" -gt 0 ]]; then
  echo "Failed checks:"
  for f in "${FAILED_TESTS[@]}"; do
    echo "  - $f"
  done
  exit 1
fi
echo "ALL E2E CHECKS PASSED!"
exit 0
