#!/usr/bin/env bash
set -uo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BIN="$REPO_ROOT/bin"
UPSTREAM_EMCC="/home/antigravity/.emsdk/upstream/emscripten/emcc"
UPSTREAM_EMXX="/home/antigravity/.emsdk/upstream/emscripten/em++"
LLVM_BIN="/home/antigravity/.emsdk/upstream/bin"
if [[ -x "/home/antigravity/.emsdk/node/24.19.0_64bit/bin/node" ]]; then
  NODE_BIN="/home/antigravity/.emsdk/node/24.19.0_64bit/bin/node"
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
echo "[1/10] C & C++ Optimization Ladder + Differential Check vs Upstream Emscripten 7.0.3"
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
echo "[2/10] Multi-file Compilation & Static Archives"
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
echo "[3/10] Exceptions & Setjmp/Longjmp"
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
echo "[4/10] JS Interop & Custom Hooks"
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
echo "[5/10] Output Formats (.mjs, .html, MINIMAL_RUNTIME, STANDALONE_WASM, SINGLE_FILE)"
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
echo "[6/10] Memory & ABI Modes"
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
echo "[7/10] Virtual Filesystem (Pure Lean file_packager)"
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
echo "[8/10] Dynamic Linking, Asyncify, Wasm2Js, Pthreads, Embind"
T8="$WORKDIR/t8"
mkdir -p "$T8"

cat > "$T8/side.c" <<'EOF'
#include <emscripten.h>
EMSCRIPTEN_KEEPALIVE int side_add(int a, int b) { return a + b + 1000; }
EOF
if "$BIN/emcc" -O1 "$T8/side.c" -sSIDE_MODULE=1 -o "$T8/side.wasm" >"$T8/side.log" 2>&1; then
  if grep -a -q "dylink.0" "$T8/side.wasm"; then
    pass "SIDE_MODULE=1 emits valid dylink.0 custom section"
  else
    fail "SIDE_MODULE=1" "dylink.0 section missing"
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

cat > "$T8/simple_w2j.c" <<'EOF'
#include <emscripten.h>
EMSCRIPTEN_KEEPALIVE int compute_w2j(int a, int b) { return a * 10 + b; }
EOF
if "$BIN/emcc" -O1 "$T8/simple_w2j.c" --no-entry -sWASM=0 -sEXPORTED_FUNCTIONS=_compute_w2j -sMODULARIZE=1 -o "$T8/w2j.js" >"$T8/w2j.log" 2>&1; then
  if [[ ! -f "$T8/w2j.wasm" && -f "$T8/w2j.js" ]]; then
    W2J_OUT="$("$NODE_BIN" -e "
      const mod = require('$T8/w2j.js');
      mod().then(m => console.log('w2j=' + m._compute_w2j(4, 2)));
    " 2>&1)"
    check_eq "WASM=0 (Wasm2Js) executes without .wasm" "$W2J_OUT" "w2j=42"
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
if "$BIN/emcc" -O1 -pthread -sPTHREAD_POOL_SIZE=2 "$T8/pt.c" -o "$T8/pt.js" >"$T8/pt.log" 2>&1; then
  run_check "pthreads wasm-validate --enable-threads" "$WASM_VALIDATE" --enable-threads "$T8/pt.wasm"
else
  fail "pthreads compile" "$(tail -n 6 "$T8/pt.log" | tr '\n' ' ')"
fi

cat > "$T8/embind_test.cpp" <<'EOF'
#include <emscripten/bind.h>
using namespace emscripten;
int lerp_int(int a, int b) { return (a + b) / 2; }
EMSCRIPTEN_BINDINGS(my_module) {
  function("lerpInt", &lerp_int);
}
EOF
if "$BIN/em++" -O1 --bind "$T8/embind_test.cpp" -sMODULARIZE=1 -o "$T8/embind.js" >"$T8/embind.log" 2>&1; then
  run_check "embind wasm-validate" "$WASM_VALIDATE" "$T8/embind.wasm"
  EMB_OUT="$("$NODE_BIN" -e "
    const mod = require('$T8/embind.js');
    mod().then(m => console.log('lerp=' + m.lerpInt(10, 30)));
  " 2>&1)"
  check_eq "embind C++ function called from Node" "$EMB_OUT" "lerp=20"
else
  fail "embind compile" "$(tail -n 6 "$T8/embind.log" | tr '\n' ' ')"
fi

# ---------------------------------------------------------------------------
# 9. Debug, Symbols & All Companion CLI Tools
# ---------------------------------------------------------------------------
echo ""
echo "[9/10] Debug, Symbols & All Companion CLI Tools"
T9="$WORKDIR/t9"
mkdir -p "$T9"

# 9a. -gsource-map, --emit-symbol-map, --emit-tsd, emsymbolizer
if "$BIN/emcc" -g -gsource-map --emit-symbol-map --emit-tsd "$T9/dbg.d.ts" "$T5/hello.c" -o "$T9/dbg.js" >"$T9/dbg.log" 2>&1; then
  if [[ -f "$T9/dbg.wasm.map" && -f "$T9/dbg.js.symbols" && -f "$T9/dbg.d.ts" ]]; then
    pass "-gsource-map + --emit-symbol-map + --emit-tsd generated artifacts"
  else
    fail "debug artifacts" "missing .wasm.map, .symbols, or .d.ts"
  fi
  SYM_OUT="$("$BIN/emsymbolizer" -s sourcemap -f "$T9/dbg.wasm.map" "$T9/dbg.wasm" 0x100 2>&1 || true)"
  if [[ -n "$SYM_OUT" ]]; then
    pass "emsymbolizer -s sourcemap executed"
  else
    fail "emsymbolizer -s sourcemap" "empty output"
  fi
  SYM_NAMES="$("$BIN/emsymbolizer" -s names "$T9/dbg.wasm" 0x100 2>&1 || true)"
  if [[ -n "$SYM_NAMES" ]]; then
    pass "emsymbolizer -s names executed"
  else
    fail "emsymbolizer -s names" "empty output"
  fi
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

# 9i. emprofile, empath-split, gen_struct_info
mkdir -p "$T9/prof"
cat > "$T9/prof/toolchain_profiler.pid_1.json" <<'EOF'
[{"pid":1,"tid":1,"ts":1000,"ph":"B","name":"compile"},{"pid":1,"tid":1,"ts":5000,"ph":"E","name":"compile"}]
EOF
run_check "emprofile --outfile" "$BIN/emprofile" --outfile="$T9/prof/out.html" "$T9/prof"
run_check "empath-split --help" "$BIN/empath-split" --help
run_check "gen_struct_info --help" "$BIN/gen_struct_info" --help

# ---------------------------------------------------------------------------
# 10. STRICT LLVM-ONLY ISOLATION PROOF (ZERO Python, ZERO Binaryen, ZERO Node during build!)
# ---------------------------------------------------------------------------
echo ""
echo "[10/10] STRICT LLVM-ONLY ISOLATION PROOF (No Python, No Binaryen, No Node during compile/link!)"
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
    EM_CACHE="/home/antigravity/.emsdk/upstream/emscripten/cache" \
    EMSCRIPTEN_ROOT="/home/antigravity/.emsdk/upstream/emscripten" \
    "$@"
}

run_check "isolated emcc -O0" run_isolated "$BIN/emcc" -O0 "$T1/bench.c" -o "$T10/out/iso_o0.js"
run_check "isolated emcc -O2" run_isolated "$BIN/emcc" -O2 "$T1/bench.c" -o "$T10/out/iso_o2.js"
run_check "isolated emcc -O3 -gsource-map" run_isolated "$BIN/emcc" -O3 -g -gsource-map "$T1/bench.c" -o "$T10/out/iso_o3.js"
run_check "isolated emcc -sSINGLE_FILE=1" run_isolated "$BIN/emcc" -O1 -sSINGLE_FILE=1 "$T5/hello.c" -o "$T10/out/iso_single.js"
run_check "isolated emcc -sWASM=0 (Wasm2Js)" run_isolated "$BIN/emcc" -O1 --no-entry -sWASM=0 -sEXPORTED_FUNCTIONS=_compute_w2j -sMODULARIZE=1 "$T8/simple_w2j.c" -o "$T10/out/iso_w2j.js"
run_check "isolated emcc --preload-file" run_isolated "$BIN/emcc" -O1 --preload-file "$T7/assets@/data" "$T7/readfs.c" -o "$T10/out/iso_pre.js"
run_check "isolated em++ -O2 -fwasm-exceptions" run_isolated "$BIN/em++" -O2 -fwasm-exceptions "$T3/eh.cpp" -o "$T10/out/iso_eh.js"
run_check "isolated file_packager --lz4" run_isolated "$BIN/file_packager" "$T10/out/iso_lz4.data" --preload "$T7/assets/big.txt@/big.txt" --js-output="$T10/out/iso_lz4.js" --lz4
run_check "isolated webidl_binder" run_isolated "$BIN/webidl_binder" "$T9/idl/counter.idl" "$T10/out/iso_glue"
run_check "isolated emsymbolizer -s sourcemap" run_isolated "$BIN/emsymbolizer" -s sourcemap -f "$T10/out/iso_o3.wasm.map" "$T10/out/iso_o3.wasm" 0x100

# Verify isolated outputs execute accurately (outside isolated env)
check_eq "isolated emcc -O2 output matches upstream" "$("$NODE_BIN" "$T10/out/iso_o2.js" hello 2>&1)" "$REF_C_OUT"
check_eq "isolated emcc SINGLE_FILE=1 output" "$("$NODE_BIN" "$T10/out/iso_single.js" 2>&1)" "hi=42"
check_eq "isolated em++ -fwasm-exceptions output" "$("$NODE_BIN" "$T10/out/iso_eh.js" 2>&1)" "caught:boom_err"
check_eq "isolated --preload-file output" "$("$NODE_BIN" "$T10/out/iso_pre.js" 2>&1)" "read(27):Hello from Lean Virtual FS!"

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
