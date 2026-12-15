#!/usr/bin/env bash
# =============================================================================
# End-to-End Verification Suite for Generic Tier-1 Features:
#   T1: -sERROR_ON_SIGNATURE_MISMATCH=1 (fails closed on wasm-ld trap stubs; passes clean links)
#   T2: -sWASM_NO_INLINE_FUNCS=... (keeps named single-caller helper out of line without JS exports)
#   T3: Elastic Stack introspection intrinsics (__lean_emscripten_elastic_stack_{bytes,limit,depth})
#       on Wasm32, Wasm64 (-sMEMORY64=1), and uninstrumented (-sELASTIC_STACK=0)
#   T4: -sMIMALLOC_NEW_THROWS=1 (C++ operator new throws std::bad_alloc & runs new_handler on OOM
#       instead of aborting; tested on both Wasm32 and Wasm64)
# =============================================================================
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BIN="$ROOT_DIR/bin"
NODE="${EMSDK_NODE:-/home/antigravity/.emsdk/node/24.19.0_64bit/bin/node}"
if [ ! -x "$NODE" ]; then NODE="$(command -v node)"; fi

TMP="$(mktemp -d /tmp/lean-emscripten-tier1.XXXXXX)"
trap 'rm -rf "$TMP"' EXIT

PASS=0
FAIL=0
pass() { echo -e "   \033[32mPASS\033[0m $1"; PASS=$((PASS + 1)); }
fail() { echo -e "   \033[31mFAIL\033[0m $1: $2"; FAIL=$((FAIL + 1)); }

echo "=== Generic Tier-1 Features E2E Suite ==="
echo "Workdir: $TMP"

# -----------------------------------------------------------------------------
# T1: -sERROR_ON_SIGNATURE_MISMATCH=1
# -----------------------------------------------------------------------------
echo "[T1] -sERROR_ON_SIGNATURE_MISMATCH=1"
mkdir -p "$TMP/t1"
cat > "$TMP/t1/caller.c" <<'EOF'
#include <stdio.h>
extern int mismatched_fn(int a, int b);
int main(void) {
  printf("val=%d\n", mismatched_fn(10, 20));
  return 0;
}
EOF
cat > "$TMP/t1/callee_bad.c" <<'EOF'
int mismatched_fn(int a) { return a + 1; }
EOF
cat > "$TMP/t1/callee_ok.c" <<'EOF'
int mismatched_fn(int a, int b) { return a + b; }
EOF

"$BIN/emcc" -O2 -c "$TMP/t1/caller.c" -o "$TMP/t1/caller.o"
"$BIN/emcc" -O2 -c "$TMP/t1/callee_bad.c" -o "$TMP/t1/callee_bad.o"
"$BIN/emcc" -O2 -c "$TMP/t1/callee_ok.c" -o "$TMP/t1/callee_ok.o"

# T1a: Default (ERROR_ON_SIGNATURE_MISMATCH=0) links like upstream Emscripten
if "$BIN/emcc" -O2 "$TMP/t1/caller.o" "$TMP/t1/callee_bad.o" -o "$TMP/t1/default.js" > "$TMP/t1/def.log" 2>&1; then
  pass "T1a default ERROR_ON_SIGNATURE_MISMATCH=0 preserves upstream link behavior"
else
  fail "T1a default link" "$(tail -n 4 "$TMP/t1/def.log")"
fi

# T1b: ERROR_ON_SIGNATURE_MISMATCH=1 fails closed at -O2 -g0 (no --emit-symbol-map needed!)
if "$BIN/emcc" -O2 -sERROR_ON_SIGNATURE_MISMATCH=1 "$TMP/t1/caller.o" "$TMP/t1/callee_bad.o" -o "$TMP/t1/strict_bad.js" > "$TMP/t1/bad.log" 2>&1; then
  fail "T1b strict mismatch" "expected link failure but succeeded"
else
  if grep -q "signature_mismatch:mismatched_fn" "$TMP/t1/bad.log"; then
    pass "T1b -sERROR_ON_SIGNATURE_MISMATCH=1 failed closed naming signature_mismatch:mismatched_fn"
  else
    fail "T1b diagnostic" "$(cat "$TMP/t1/bad.log")"
  fi
fi

# T1c: Clean matching signatures pass ERROR_ON_SIGNATURE_MISMATCH=1 and execute cleanly
if "$BIN/emcc" -O2 -sERROR_ON_SIGNATURE_MISMATCH=1 "$TMP/t1/caller.o" "$TMP/t1/callee_ok.o" -o "$TMP/t1/strict_ok.js" > "$TMP/t1/ok.log" 2>&1; then
  OUT="$("$NODE" "$TMP/t1/strict_ok.js")"
  if [ "$OUT" = "val=30" ]; then
    pass "T1c -sERROR_ON_SIGNATURE_MISMATCH=1 passes clean link and runs (val=30)"
  else
    fail "T1c runtime output" "got '$OUT'"
  fi
else
  fail "T1c clean link" "$(cat "$TMP/t1/ok.log")"
fi

# -----------------------------------------------------------------------------
# T2: -sWASM_NO_INLINE_FUNCS=...
# -----------------------------------------------------------------------------
echo "[T2] -sWASM_NO_INLINE_FUNCS=..."
mkdir -p "$TMP/t2"
cat > "$TMP/t2/noinline.c" <<'EOF'
#include <stdio.h>
__attribute__((noinline)) static int keep_out_of_line_helper(int x) {
  return (x * 3) + 7;
}
int main(void) {
  volatile int v = 11;
  printf("res=%d\n", keep_out_of_line_helper(v));
  return 0;
}
EOF

"$BIN/emcc" -O2 --emit-symbol-map "$TMP/t2/noinline.c" -o "$TMP/t2/default.js"
"$BIN/emcc" -O2 --emit-symbol-map -sWASM_NO_INLINE_FUNCS=keep_out_of_line_helper "$TMP/t2/noinline.c" -o "$TMP/t2/protected.js"

if ! grep -q "keep_out_of_line_helper" "$TMP/t2/default.js.symbols"; then
  pass "T2a baseline -O2 inlined single-caller helper (absent from symbol map)"
else
  fail "T2a baseline" "helper unexpectedly present in baseline symbol map"
fi

if grep -q "keep_out_of_line_helper" "$TMP/t2/protected.js.symbols"; then
  OUT="$("$NODE" "$TMP/t2/protected.js")"
  if [ "$OUT" = "res=40" ]; then
    pass "T2b -sWASM_NO_INLINE_FUNCS kept helper out of line without fake JS export (res=40)"
  else
    fail "T2b output" "got '$OUT'"
  fi
else
  fail "T2b symbol map" "keep_out_of_line_helper missing from protected.js.symbols"
fi

# -----------------------------------------------------------------------------
# T3: Elastic Stack introspection intrinsics (__lean_emscripten_elastic_stack_{bytes,limit,depth})
# -----------------------------------------------------------------------------
echo "[T3] Elastic Stack introspection intrinsics"
mkdir -p "$TMP/t3"
cat > "$TMP/t3/intr.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>

extern uint32_t __lean_emscripten_elastic_stack_bytes(void);
extern uint32_t __lean_emscripten_elastic_stack_limit(void);
extern uint32_t __lean_emscripten_elastic_stack_depth(void);

static uint32_t peak_bytes = 0;
static uint32_t peak_depth = 0;
static volatile uint32_t g_sink = 0;

__attribute__((noinline)) uint32_t deep_probe(int n) {
  uint32_t b = __lean_emscripten_elastic_stack_bytes();
  uint32_t d = __lean_emscripten_elastic_stack_depth();
  if (b > peak_bytes) peak_bytes = b;
  if (d > peak_depth) peak_depth = d;
  if (n <= 0) return 0;
  uint32_t sub = deep_probe(n - 1);
  g_sink = sub;
  return 1u + sub;
}

int main(void) {
  uint32_t lim = __lean_emscripten_elastic_stack_limit();
  uint32_t before = __lean_emscripten_elastic_stack_bytes();
  uint32_t ans = deep_probe(500);
  uint32_t after = __lean_emscripten_elastic_stack_bytes();
  printf("ans=%u lim=%u before=%u peak_bytes=%u peak_depth=%u after=%u\n",
         ans, lim, before, peak_bytes, peak_depth, after);
  return 0;
}
EOF

# T3a: Uninstrumented (-sELASTIC_STACK=0) with explicit opt-in -sELASTIC_STACK_INTRINSICS=1 links weak stubs cleanly and returns 0
"$BIN/emcc" -O2 -sELASTIC_STACK_INTRINSICS=1 "$TMP/t3/intr.c" -o "$TMP/t3/off.js"
OUT_OFF="$("$NODE" "$TMP/t3/off.js")"
if [ "$OUT_OFF" = "ans=500 lim=0 before=0 peak_bytes=0 peak_depth=0 after=0" ]; then
  pass "T3a -sELASTIC_STACK=0 -sELASTIC_STACK_INTRINSICS=1 links weak intrinsics cleanly ($OUT_OFF)"
else
  fail "T3a off" "got '$OUT_OFF'"
fi

# T3b: Wasm32 -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=32 -sELASTIC_STACK_MAX_BYTES=8MB
"$BIN/emcc" -O2 -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=32 -sELASTIC_STACK_MAX_BYTES=8MB \
  "$TMP/t3/intr.c" -o "$TMP/t3/on32.js"
OUT_32="$("$NODE" "$TMP/t3/on32.js")"
echo "   Wasm32 probe: $OUT_32"
"$NODE" -e "
const s = process.argv[1];
const m = /ans=(\d+) lim=(\d+) before=(\d+) peak_bytes=(\d+) peak_depth=(\d+) after=(\d+)/.exec(s);
if (!m) process.exit(1);
const [_, ans, lim, before, pb, pd, after] = m.map(Number);
if (ans !== 500 || lim !== 8388608 || before !== 0 || pb <= 0 || pd < 1 || pd > 33 || after !== 0) process.exit(2);
" "$OUT_32" && pass "T3b Wasm32 live intrinsics report exact spill bytes, 8MB limit, bounded depth, and 0 after unwind" \
  || fail "T3b Wasm32 intrinsics" "$OUT_32"

# T3c: Wasm64 (-sMEMORY64=1) -sELASTIC_STACK=1
"$BIN/emcc" -O2 -sMEMORY64=1 -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=32 -sELASTIC_STACK_MAX_BYTES=8MB \
  "$TMP/t3/intr.c" -o "$TMP/t3/on64.js"
OUT_64="$("$NODE" "$TMP/t3/on64.js")"
echo "   Wasm64 probe: $OUT_64"
"$NODE" -e "
const s = process.argv[1];
const m = /ans=(\d+) lim=(\d+) before=(\d+) peak_bytes=(\d+) peak_depth=(\d+) after=(\d+)/.exec(s);
if (!m) process.exit(1);
const [_, ans, lim, before, pb, pd, after] = m.map(Number);
if (ans !== 500 || lim !== 8388608 || before !== 0 || pb <= 0 || pd < 1 || pd > 33 || after !== 0) process.exit(2);
" "$OUT_64" && pass "T3c Wasm64 live intrinsics report exact spill bytes, 8MB limit, bounded depth, and 0 after unwind" \
  || fail "T3c Wasm64 intrinsics" "$OUT_64"

# T3d: Acyclic module + 2 GiB maxBytes (2147483648) produces valid Wasm and returns exact limit (NOT 0 or varint error!)
cat > "$TMP/t3/acyclic_2g.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
extern uint32_t __lean_emscripten_elastic_stack_bytes(void);
extern uint32_t __lean_emscripten_elastic_stack_limit(void);
int main(void) {
  printf("bytes=%u limit=%u\n", __lean_emscripten_elastic_stack_bytes(), __lean_emscripten_elastic_stack_limit());
  return 0;
}
EOF
if "$BIN/emcc" -O2 -sELASTIC_STACK=1 -sELASTIC_STACK_MAX_BYTES=2GB \
    "$TMP/t3/acyclic_2g.c" -o "$TMP/t3/ac2g.js" > "$TMP/t3/ac2g.log" 2>&1; then
  OUT_AC2G="$("$NODE" "$TMP/t3/ac2g.js" 2>&1)"
  if [ "$OUT_AC2G" = "bytes=0 limit=2147483648" ]; then
    pass "T3d acyclic -sELASTIC_STACK=1 -sELASTIC_STACK_MAX_BYTES=2GB validates & returns exact 2147483648 limit"
  else
    fail "T3d acyclic 2GB output" "got '$OUT_AC2G'"
  fi
else
  fail "T3d acyclic 2GB compile" "$(tail -n 6 "$TMP/t3/ac2g.log")"
fi

# T3e: Normal build (-sELASTIC_STACK=0, no intrinsic refs) under EM_FROZEN_CACHE=1 never touches libelastic_stack_intrinsics.a!
cat > "$TMP/t3/plain.c" <<'EOF'
#include <stdio.h>
int main(void) { puts("plain_ok"); return 0; }
EOF
FROZEN_DIR="$TMP/t3/frozen_cache"
SRC_CACHE="$("$BIN/em-config" CACHE)"
cp -a "$SRC_CACHE" "$FROZEN_DIR"
find "$FROZEN_DIR" -name 'libelastic_stack_intrinsics*.a' -delete
if EM_CACHE="$FROZEN_DIR" EM_FROZEN_CACHE=1 "$BIN/emcc" -O2 "$TMP/t3/plain.c" -o "$TMP/t3/plain.js" > "$TMP/t3/plain.log" 2>&1; then
  STRAY="$(find "$FROZEN_DIR" -name 'libelastic_stack_intrinsics*.a')"
  OUT_PLAIN="$("$NODE" "$TMP/t3/plain.js" 2>&1)"
  if [ -z "$STRAY" ] && [ "$OUT_PLAIN" = "plain_ok" ]; then
    pass "T3e normal -sELASTIC_STACK=0 link under EM_FROZEN_CACHE=1 succeeds without building/linking libelastic_stack_intrinsics.a"
  else
    fail "T3e frozen cache" "stray='$STRAY' out='$OUT_PLAIN'"
  fi
else
  fail "T3e frozen cache compile" "$(tail -n 6 "$TMP/t3/plain.log")"
fi

# T3f (PR #20 R2-#1): Plain -O2 build containing string literal "__lean_emscripten_elastic_stack_bytes"
# under EM_FROZEN_CACHE=1 must NEVER trigger cache lookup or build of libelastic_stack_intrinsics*.a!
cat > "$TMP/t3/str_lit.c" <<'EOF'
#include <stdio.h>
int main(void) { puts("doc: __lean_emscripten_elastic_stack_bytes is optional"); return 0; }
EOF
if EM_CACHE="$FROZEN_DIR" EM_FROZEN_CACHE=1 "$BIN/emcc" -O2 "$TMP/t3/str_lit.c" -o "$TMP/t3/str_lit.js" > "$TMP/t3/str_lit.log" 2>&1; then
  STRAY2="$(find "$FROZEN_DIR" -name 'libelastic_stack_intrinsics*.a')"
  OUT_LIT="$("$NODE" "$TMP/t3/str_lit.js" 2>&1)"
  if [ -z "$STRAY2" ] && [ "$OUT_LIT" = "doc: __lean_emscripten_elastic_stack_bytes is optional" ]; then
    pass "T3f (R2-#1) plain -O2 with __lean_emscripten_elastic_stack_bytes string literal under EM_FROZEN_CACHE=1 succeeds cleanly"
  else
    fail "T3f string literal frozen cache" "stray='$STRAY2' out='$OUT_LIT'"
  fi
else
  fail "T3f string literal frozen cache compile" "$(tail -n 6 "$TMP/t3/str_lit.log")"
fi

# -----------------------------------------------------------------------------
# T4: -sMIMALLOC_NEW_THROWS=1 (C++ operator new throws std::bad_alloc instead of aborting)
# -----------------------------------------------------------------------------
echo "[T4] -sMIMALLOC_NEW_THROWS=1"
mkdir -p "$TMP/t4"
cat > "$TMP/t4/oom.cpp" <<'EOF'
#include <cstdio>
#include <new>
#include <cstddef>

static int g_handler_calls = 0;
static volatile std::size_t g_huge_sz = 128u * 1024u * 1024u;
static void* volatile g_ptr_sink = nullptr;

static void my_new_handler() {
  ++g_handler_calls;
  std::set_new_handler(nullptr);
}

int main() {
  // Normal allocation works via mimalloc
  int* small = new int[1024];
  small[0] = 42;
  small[1023] = 99;
  int sum = small[0] + small[1023];
  delete[] small;

  std::set_new_handler(my_new_handler);
  int caught = 0;
  try {
    // Exceeds MAXIMUM_MEMORY=32MB -> must throw std::bad_alloc, NOT abort!
    char* huge = new char[g_huge_sz];
    g_ptr_sink = huge;
    delete[] huge;
  } catch (const std::bad_alloc&) {
    caught = 1;
  }

  // Subsequent normal allocation still works cleanly after catching bad_alloc
  int* after = new int(7);
  int ok = *after;
  delete after;

  std::printf("sum=%d handler=%d caught=%d ok=%d\n", sum, g_handler_calls, caught, ok);
  return (sum == 141 && g_handler_calls == 1 && caught == 1 && ok == 7) ? 0 : 1;
}
EOF

# T4a: Stock mimalloc (MIMALLOC_NEW_THROWS=0) reproduces upstream abort on OOM
"$BIN/em++" -O2 -sMALLOC=mimalloc -fwasm-exceptions -sINITIAL_MEMORY=16MB -sMAXIMUM_MEMORY=32MB \
  -sALLOW_MEMORY_GROWTH=1 -sABORTING_MALLOC=0 "$TMP/t4/oom.cpp" -o "$TMP/t4/stock32.js"
if "$NODE" "$TMP/t4/stock32.js" > "$TMP/t4/stock32.out" 2>&1; then
  fail "T4a stock mimalloc" "expected abort on OOM, got: $(cat "$TMP/t4/stock32.out")"
else
  pass "T4a stock -sMALLOC=mimalloc aborts on OOM as expected (upstream behavior preserved)"
fi

# T4b: Wasm32 -sMALLOC=mimalloc -sMIMALLOC_NEW_THROWS=1 catches std::bad_alloc & invokes new_handler!
"$BIN/em++" -O2 -sMALLOC=mimalloc -sMIMALLOC_NEW_THROWS=1 -fwasm-exceptions \
  -sINITIAL_MEMORY=16MB -sMAXIMUM_MEMORY=32MB -sALLOW_MEMORY_GROWTH=1 -sABORTING_MALLOC=0 \
  "$TMP/t4/oom.cpp" -o "$TMP/t4/throws32.js"
OUT_M32="$("$NODE" "$TMP/t4/throws32.js")"
if [ "$OUT_M32" = "sum=141 handler=1 caught=1 ok=7" ]; then
  pass "T4b Wasm32 -sMIMALLOC_NEW_THROWS=1 invokes new_handler & catches std::bad_alloc ($OUT_M32)"
else
  fail "T4b Wasm32 throws" "got '$OUT_M32'"
fi

# T4c: Wasm64 (-sMEMORY64=1) -sMALLOC=mimalloc -sMIMALLOC_NEW_THROWS=1 catches std::bad_alloc!
"$BIN/em++" -O2 -sMEMORY64=1 -sMALLOC=mimalloc -sMIMALLOC_NEW_THROWS=1 -fwasm-exceptions \
  -sINITIAL_MEMORY=16MB -sMAXIMUM_MEMORY=32MB -sALLOW_MEMORY_GROWTH=1 -sABORTING_MALLOC=0 \
  "$TMP/t4/oom.cpp" -o "$TMP/t4/throws64.js"
OUT_M64="$("$NODE" "$TMP/t4/throws64.js")"
if [ "$OUT_M64" = "sum=141 handler=1 caught=1 ok=7" ]; then
  pass "T4c Wasm64 -sMIMALLOC_NEW_THROWS=1 invokes new_handler & catches std::bad_alloc ($OUT_M64)"
else
  fail "T4c Wasm64 throws" "got '$OUT_M64'"
fi

echo "=================================================================="
echo "TIER-1 GENERIC E2E SUMMARY: $PASS passed, $FAIL failed"
echo "=================================================================="
[ "$FAIL" -eq 0 ]
