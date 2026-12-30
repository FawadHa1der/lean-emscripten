#!/usr/bin/env bash
# Exhaustive End-to-End Verification Suite for lean-emscripten Stack-Safety Passes:
# - Pillar 1: Liveness-based Wasm Local Graph Coloring (`-sWASM_LOCAL_COLORING=1`)
# - Pillar 2: Tail-Call Promotion & Shadow-Stack Hoisting (`-mtail-call` / `-sWASM_TAIL_CALL=1`)
# - Pillar 3: Pure-Wasm Pthread-Safe Elastic Linear Stack (`-sELASTIC_STACK=1`)
#
# Tests Wasm32, Wasm64 (`-sMEMORY64=1`), Pthreads (`-pthread`), Legacy Wasm EH
# (`-fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1`), Modern Exnref EH (`-sWASM_LEGACY_EXCEPTIONS=0`),
# C++ shadow-stack `&local` pinning, RAII destructors across spilled segments, Wasm->JS->Wasm
# re-entrancy, surgical `-sELASTIC_STACK_ONLY`, and differential equivalence!

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BIN="$REPO_ROOT/bin"
NODE_BIN="${EMSDK_NODE:-$(command -v node)}"
WASM_VALIDATE="${WASM_VALIDATE:-$(command -v wasm-validate || true)}"
TMP_DIR="$(mktemp -d /tmp/lean_emscripten_elastic_e2e.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

PASS=0
FAIL=0

pass() {
  echo "  [PASS] $1"
  PASS=$((PASS + 1))
}

fail() {
  echo "  [FAIL] $1 :: $2"
  FAIL=$((FAIL + 1))
}

check_eq() {
  local label="$1" actual="$2" expected="$3"
  if [ "$actual" = "$expected" ]; then
    pass "$label"
  else
    fail "$label" "expected='$expected' actual='$actual'"
  fi
}

echo "================================================================"
echo "  lean-emscripten Exhaustive Elastic Stack & Tail-Call E2E Suite"
echo "================================================================"
echo "  BIN:      $BIN"
echo "  NODE:     $NODE_BIN ($("$NODE_BIN" --version))"
echo "  TMP_DIR:  $TMP_DIR"
echo ""

# Ensure bin wrappers exist
if [ ! -x "$BIN/emcc" ]; then
  bash "$REPO_ROOT/scripts/install-bins.sh" >/dev/null
fi

# ==============================================================================
# TEST 1: Baseline Chrome-Budget Stack Overflow vs. -sELASTIC_STACK=1 (Wasm32 & Wasm64)
# ==============================================================================
echo "--- Test 1: Deep non-tail recursion (depth 50,000) under tight 384 KiB V8 stack ---"
cat > "$TMP_DIR/t1_deep.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>

__attribute__((noinline))
static int64_t deep_sum(int n) {
  volatile int pad[16];
  pad[0] = n;
  pad[15] = n ^ 0x5a5a;
  if (n <= 0) return 0;
  int64_t sub = deep_sum(n - 1);
  return sub + pad[0] + (pad[15] - (n ^ 0x5a5a));
}

int main(void) {
  int64_t r = deep_sum(50000);
  printf("DEEP_SUM=%lld\n", (long long)r);
  return 0;
}
EOF

# 1a: Without ELASTIC_STACK under --stack-size=384 (mimicking Chrome Worker ~372 KiB usable stack): MUST overflow!
if "$BIN/emcc" -O2 "$TMP_DIR/t1_deep.c" -o "$TMP_DIR/t1_base.js" >"$TMP_DIR/t1_base.log" 2>&1; then
  if "$NODE_BIN" --stack-size=384 "$TMP_DIR/t1_base.js" >"$TMP_DIR/t1_base_run.log" 2>&1; then
    fail "T1a: baseline without ELASTIC_STACK should overflow under 384 KiB stack" "unexpectedly succeeded: $(cat "$TMP_DIR/t1_base_run.log")"
  else
    pass "T1a: baseline without ELASTIC_STACK reproduces native stack overflow under 384 KiB"
  fi
else
  fail "T1a: baseline compile" "$(tail -n 5 "$TMP_DIR/t1_base.log")"
fi

# 1b: Wasm32 WITH -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=64 under 384 KiB!
if "$BIN/emcc" -O2 -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=64 -sSTACK_SIZE=4MB \
    "$TMP_DIR/t1_deep.c" -o "$TMP_DIR/t1_es32.js" >"$TMP_DIR/t1_es32.log" 2>&1; then
  OUT1B="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t1_es32.js" 2>&1)"
  check_eq "T1b: Wasm32 -sELASTIC_STACK=1 survives depth 50,000 under 384 KiB" "$OUT1B" "DEEP_SUM=1250025000"
  if [ -n "$WASM_VALIDATE" ]; then
    if "$WASM_VALIDATE" --enable-multi-memory "$TMP_DIR/t1_es32.wasm" 2>"$TMP_DIR/t1_es32_val.log"; then
      pass "T1b: Wasm32 output passes wasm-validate --enable-multi-memory"
    else
      fail "T1b: wasm-validate" "$(cat "$TMP_DIR/t1_es32_val.log")"
    fi
  fi
else
  fail "T1b: Wasm32 ELASTIC_STACK compile" "$(tail -n 8 "$TMP_DIR/t1_es32.log")"
fi

# 1c: Wasm64 (-sMEMORY64=1) WITH -sELASTIC_STACK=1 under 384 KiB!
if "$BIN/emcc" -O2 -sMEMORY64=1 -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=64 -sSTACK_SIZE=4MB \
    "$TMP_DIR/t1_deep.c" -o "$TMP_DIR/t1_es64.js" >"$TMP_DIR/t1_es64.log" 2>&1; then
  OUT1C="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t1_es64.js" 2>&1)"
  check_eq "T1c: Wasm64 (-sMEMORY64=1) -sELASTIC_STACK=1 survives depth 50,000 under 384 KiB" "$OUT1C" "DEEP_SUM=1250025000"
else
  fail "T1c: Wasm64 ELASTIC_STACK compile" "$(tail -n 8 "$TMP_DIR/t1_es64.log")"
fi

# ==============================================================================
# TEST 2: 3-Way Mutual Recursion + Disjoint-Branch High-Local Function (Lean whnfEasyCases pattern!)
# ==============================================================================
echo "--- Test 2: 3-way mutual recursion + high-local disjoint branches + LocalColoring ---"
cat > "$TMP_DIR/t2_mutual.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>

static int64_t fn_b(int n, int tag);
static int64_t fn_c(int n, int tag);

__attribute__((noinline))
static int64_t fn_a(int n, int tag) {
  if (n <= 0) return tag;
  // Many disjoint-branch locals simulating Lean's monolithic switch functions
  int64_t res = 0;
  switch (tag & 7) {
    case 0: { int64_t a0 = n * 3 + 1; int64_t a1 = a0 ^ 17; res = fn_b(n - 1, tag + 1) + (a1 & 0xff); break; }
    case 1: { int64_t b0 = n * 5 + 2; int64_t b1 = b0 ^ 31; res = fn_b(n - 1, tag + 3) + (b1 & 0xff); break; }
    case 2: { int64_t c0 = n * 7 + 3; int64_t c1 = c0 ^ 47; res = fn_c(n - 1, tag + 5) + (c1 & 0xff); break; }
    case 3: { int64_t d0 = n * 11 + 4; int64_t d1 = d0 ^ 61; res = fn_b(n - 1, tag + 2) + (d1 & 0xff); break; }
    case 4: { int64_t e0 = n * 13 + 5; int64_t e1 = e0 ^ 73; res = fn_c(n - 1, tag + 1) + (e1 & 0xff); break; }
    case 5: { int64_t f0 = n * 17 + 6; int64_t f1 = f0 ^ 89; res = fn_b(n - 1, tag + 4) + (f1 & 0xff); break; }
    case 6: { int64_t g0 = n * 19 + 7; int64_t g1 = g0 ^ 97; res = fn_c(n - 1, tag + 3) + (g1 & 0xff); break; }
    default:{ int64_t h0 = n * 23 + 8; int64_t h1 = h0 ^ 101; res = fn_b(n - 1, tag + 1) + (h1 & 0xff); break; }
  }
  return res;
}

__attribute__((noinline))
static int64_t fn_b(int n, int tag) {
  if (n <= 0) return tag * 2;
  int64_t v = fn_c(n - 1, (tag + 7) & 63);
  return v + (n & 15);
}

__attribute__((noinline))
static int64_t fn_c(int n, int tag) {
  if (n <= 0) return tag * 3;
  // Branching binary call every 1024 levels (tests sequential multiple spills per frame!)
  int64_t extra = ((n & 1023) == 0 && n > 10) ? fn_a(10, tag ^ 3) : 0;
  int64_t v = fn_a(n - 1, (tag + 11) & 63);
  return v + extra + 1;
}

int main(void) {
  printf("MUTUAL_200=%lld\n", (long long)fn_a(200, 1));
  printf("MUTUAL_15000=%lld\n", (long long)fn_a(15000, 1));
  return 0;
}
EOF

# Reference answer at normal Node 8 MiB stack (uninstrumented!)
if "$BIN/emcc" -O2 -sMEMORY64=1 -sSTACK_SIZE=4MB "$TMP_DIR/t2_mutual.c" -o "$TMP_DIR/t2_ref.js" >"$TMP_DIR/t2_ref.log" 2>&1; then
  REF2="$("$NODE_BIN" --stack-size=8192 "$TMP_DIR/t2_ref.js" 2>&1)"
else
  fail "T2: reference compile" "$(tail -n 5 "$TMP_DIR/t2_ref.log")"
  REF2=""
fi

if "$BIN/emcc" -O2 -sMEMORY64=1 -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=32 -sSTACK_SIZE=4MB \
    "$TMP_DIR/t2_mutual.c" -o "$TMP_DIR/t2_es.js" >"$TMP_DIR/t2_es.log" 2>&1; then
  OUT2="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t2_es.js" 2>&1)"
  check_eq "T2: 3-way mutual + branching tree (depth 15,000, Wasm64) matches reference identically under 384 KiB" "$OUT2" "$REF2"
else
  fail "T2: ELASTIC_STACK compile" "$(tail -n 8 "$TMP_DIR/t2_es.log")"
fi

# ==============================================================================
# TEST 3: Indirect Call Dispatch (`call_indirect` + `table64`, Lean lean_apply_n pattern!)
# ==============================================================================
echo "--- Test 3: Deep indirect-call dispatch (depth 20,000, table64) under 384 KiB ---"
cat > "$TMP_DIR/t3_indirect.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>

typedef int64_t (*step_fn)(int n, int64_t acc);
static step_fn g_tbl[4];

__attribute__((noinline)) static int64_t s0(int n, int64_t acc) {
  if (n <= 0) return acc + 1;
  return g_tbl[n & 3](n - 1, acc + 3) + 1;
}
__attribute__((noinline)) static int64_t s1(int n, int64_t acc) {
  if (n <= 0) return acc + 2;
  return g_tbl[(n + 1) & 3](n - 1, acc + 5) + 2;
}
__attribute__((noinline)) static int64_t s2(int n, int64_t acc) {
  if (n <= 0) return acc + 3;
  return g_tbl[(n + 2) & 3](n - 1, acc + 7) + 3;
}
__attribute__((noinline)) static int64_t s3(int n, int64_t acc) {
  if (n <= 0) return acc + 4;
  return g_tbl[(n + 3) & 3](n - 1, acc + 11) + 4;
}

int main(void) {
  g_tbl[0] = s0; g_tbl[1] = s1; g_tbl[2] = s2; g_tbl[3] = s3;
  printf("IND_20000=%lld\n", (long long)g_tbl[0](20000, 0));
  return 0;
}
EOF

"$BIN/emcc" -O2 -sMEMORY64=1 -sSTACK_SIZE=4MB "$TMP_DIR/t3_indirect.c" -o "$TMP_DIR/t3_ref.js" >"$TMP_DIR/t3_ref.log" 2>&1
REF3="$("$NODE_BIN" --stack-size=8192 "$TMP_DIR/t3_ref.js" 2>&1)"

if "$BIN/emcc" -O2 -sMEMORY64=1 -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=48 -sSTACK_SIZE=4MB \
    "$TMP_DIR/t3_indirect.c" -o "$TMP_DIR/t3_es.js" >"$TMP_DIR/t3_es.log" 2>&1; then
  OUT3="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t3_es.js" 2>&1)"
  check_eq "T3: call_indirect + table64 deep recursion (depth 20,000) matches reference under 384 KiB" "$OUT3" "$REF3"
else
  fail "T3: compile" "$(tail -n 8 "$TMP_DIR/t3_es.log")"
fi

# ==============================================================================
# TEST 4: C++ Shadow-Stack Address-Taken `&local` Pinning Across 150+ Spilled Segments!
# ==============================================================================
echo "--- Test 4: C++ shadow-stack &local pointer chain pinning across 150+ spilled segments ---"
cat > "$TMP_DIR/t4_shadow_pin.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>

typedef struct FrameNode {
  int depth;
  uint32_t magic;
  struct FrameNode* parent;
} FrameNode;

__attribute__((noinline))
static int64_t verify_chain(const FrameNode* cur, int expected_depth) {
  int64_t sum = 0;
  int d = expected_depth;
  while (cur != NULL) {
    if (cur->depth != d || cur->magic != (uint32_t)(d * 2654435761u)) {
      return -1;
    }
    sum += cur->depth;
    cur = cur->parent;
    d--;
  }
  return (d == 0) ? sum : -2;
}

__attribute__((noinline))
static int64_t build_chain(int depth, int max_depth, FrameNode* parent) {
  FrameNode node;
  node.depth = depth;
  node.magic = (uint32_t)(depth * 2654435761u);
  node.parent = parent;
  int64_t res;
  if (depth == max_depth) {
    res = verify_chain(&node, max_depth);
  } else {
    res = build_chain(depth + 1, max_depth, &node);
  }
  // Verify our own stack-allocated node is STILL intact after rewinding back from deeper segments!
  if (node.depth != depth || node.magic != (uint32_t)(depth * 2654435761u) || node.parent != parent) {
    return -999;
  }
  return res;
}

int main(void) {
  int64_t r = build_chain(1, 10000, NULL);
  printf("PIN_10000=%lld\n", (long long)r);
  return 0;
}
EOF

if "$BIN/emcc" -O2 -sMEMORY64=1 -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=64 -sSTACK_SIZE=4MB \
    "$TMP_DIR/t4_shadow_pin.c" -o "$TMP_DIR/t4_es.js" >"$TMP_DIR/t4_es.log" 2>&1; then
  OUT4="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t4_es.js" 2>&1)"
  check_eq "T4: 10,000-deep pinned C++ shadow-stack &node chain intact across 156 segments" "$OUT4" "PIN_10000=50005000"
else
  fail "T4: compile" "$(tail -n 8 "$TMP_DIR/t4_es.log")"
fi

# ==============================================================================
# TEST 5: C++ Exceptions (`-fwasm-exceptions`) + RAII Destructors Across 100+ Spilled Segments!
# ==============================================================================
echo "--- Test 5: C++ exceptions + RAII destructors across 100+ spilled segments (Legacy & Exnref EH) ---"
cat > "$TMP_DIR/t5_eh.cpp" <<'EOF'
#include <cstdio>
#include <cstdint>
#include <stdexcept>
#include <string>

static int64_t g_dtor_sum = 0;
static int g_dtor_count = 0;
static int g_last_dtor_depth = 1000000;
static bool g_order_ok = true;

struct RaiiGuard {
  int d;
  explicit RaiiGuard(int depth) : d(depth) {}
  ~RaiiGuard() {
    if (d >= g_last_dtor_depth) g_order_ok = false;
    g_last_dtor_depth = d;
    g_dtor_sum += d;
    g_dtor_count++;
  }
};

__attribute__((noinline))
static int deep_throw(int depth, int target) {
  RaiiGuard guard(depth);
  if (depth == target) {
    throw std::runtime_error("deep_boom_5000");
  }
  if (depth == 1000) {
    try {
      return deep_throw(depth + 1, target) + 1;
    } catch (const std::runtime_error& e) {
      if (std::string(e.what()) != "deep_boom_5000") return -1;
      // Continue normally after catching across 100+ spilled segments!
      return 777;
    }
  }
  return deep_throw(depth + 1, target) + 1;
}

int main() {
  int r = deep_throw(1, 5000);
  // Expected: depths 5000..1001 destructed during throw unwind (4000 dtors),
  // then depths 1000..1 destructed during normal return (1000 dtors) -> total 5000 dtors in exact reverse order!
  // Return value = 777 + 999 = 1776!
  std::printf("EH_RET=%d DTORS=%d SUM=%lld ORDER=%d\n", r, g_dtor_count, (long long)g_dtor_sum, g_order_ok ? 1 : 0);
  return 0;
}
EOF

# 5a: Legacy Wasm EH (`-fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1`, Lean/QED64 ABI!) + Wasm64
if "$BIN/em++" -O2 -sMEMORY64=1 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1 \
    -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=40 -sSTACK_SIZE=4MB \
    "$TMP_DIR/t5_eh.cpp" -o "$TMP_DIR/t5_legacy64.js" >"$TMP_DIR/t5_legacy64.log" 2>&1; then
  OUT5A="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t5_legacy64.js" 2>&1)"
  check_eq "T5a: Wasm64 Legacy EH + 5,000 RAII dtors across 125 spilled segments" "$OUT5A" "EH_RET=1776 DTORS=5000 SUM=12502500 ORDER=1"
else
  fail "T5a: Legacy EH Wasm64 compile" "$(tail -n 10 "$TMP_DIR/t5_legacy64.log")"
fi

# 5b: Modern Exnref Wasm EH (`-fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0`) + Wasm32
if "$BIN/em++" -O2 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0 \
    -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=40 -sSTACK_SIZE=4MB \
    "$TMP_DIR/t5_eh.cpp" -o "$TMP_DIR/t5_exnref32.js" >"$TMP_DIR/t5_exnref32.log" 2>&1; then
  OUT5B="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t5_exnref32.js" 2>&1)"
  check_eq "T5b: Wasm32 Exnref try_table EH + 5,000 RAII dtors across 125 spilled segments" "$OUT5B" "EH_RET=1776 DTORS=5000 SUM=12502500 ORDER=1"
else
  fail "T5b: Exnref EH Wasm32 compile" "$(tail -n 10 "$TMP_DIR/t5_exnref32.log")"
fi

# ==============================================================================
# TEST 6: Pthreads Concurrent Deep Spills Across 4 Worker Threads on Shared Memory64!
# ==============================================================================
echo "--- Test 6: 4 concurrent pthreads spilling 20,000 deep on shared Memory64 ---"
cat > "$TMP_DIR/t6_pthreads.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
#include <pthread.h>

typedef struct {
  int tid;
  int depth;
  int64_t result;
} ThreadArg;

__attribute__((noinline))
static int64_t thread_deep_sum(int n, int salt) {
  volatile int pad[8];
  pad[0] = n + salt;
  if (n <= 0) return 0;
  return thread_deep_sum(n - 1, salt) + pad[0] - salt;
}

static void* worker(void* p) {
  ThreadArg* a = (ThreadArg*)p;
  a->result = thread_deep_sum(a->depth, a->tid * 13 + 7);
  return NULL;
}

int main(void) {
  pthread_t ts[4];
  ThreadArg args[4];
  for (int i = 0; i < 4; i++) {
    args[i].tid = i;
    args[i].depth = 15000 + i * 1000;
    args[i].result = 0;
    pthread_create(&ts[i], NULL, worker, &args[i]);
  }
  for (int i = 0; i < 4; i++) pthread_join(ts[i], NULL);
  printf("PT=%lld,%lld,%lld,%lld\n",
    (long long)args[0].result, (long long)args[1].result,
    (long long)args[2].result, (long long)args[3].result);
  return 0;
}
EOF

if "$BIN/emcc" -O2 -pthread -sMEMORY64=1 -sPTHREAD_POOL_SIZE=4 -sDEFAULT_PTHREAD_STACK_SIZE=2MB \
    -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=48 -sINITIAL_MEMORY=32MB \
    "$TMP_DIR/t6_pthreads.c" -o "$TMP_DIR/t6_pt64.js" >"$TMP_DIR/t6_pt64.log" 2>&1; then
  OUT6="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t6_pt64.js" 2>&1)"
  check_eq "T6: 4 concurrent Memory64 pthreads spilling independently under 384 KiB" \
    "$OUT6" "PT=112507500,128008000,144508500,162009000"
else
  fail "T6: Pthreads Memory64 compile" "$(tail -n 10 "$TMP_DIR/t6_pt64.log")"
fi

# ==============================================================================
# TEST 7: Wasm -> JS -> Wasm Re-Entrant Callback With Deep Spills on Both Sides!
# ==============================================================================
echo "--- Test 7: Wasm -> JS -> Wasm re-entrancy with deep spills on both sides ---"
cat > "$TMP_DIR/t7_reentrant.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
#include <emscripten.h>

EMSCRIPTEN_KEEPALIVE
__attribute__((noinline))
int64_t inner_deep(int n) {
  volatile int x = n;
  if (n <= 0) return 0;
  return inner_deep(n - 1) + x;
}

__attribute__((noinline))
static int64_t outer_deep(int n) {
  volatile int x = n;
  if (n == 2500) {
    // Re-enter Wasm through JS right in the middle of a spilled outer stack!
    int64_t inner = (int64_t)EM_ASM_INT({
      return Number(_inner_deep($0));
    }, 3000);
    return outer_deep(n - 1) + x + inner;
  }
  if (n <= 0) return 0;
  return outer_deep(n - 1) + x;
}

int main(void) {
  // outer: 5000*5001/2 = 12502500; inner: 3000*3001/2 = 4501500; sum = 17004000
  printf("REENT=%lld\n", (long long)outer_deep(5000));
  return 0;
}
EOF

if "$BIN/emcc" -O2 -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=48 -sSTACK_SIZE=2MB \
    "$TMP_DIR/t7_reentrant.c" -o "$TMP_DIR/t7_re.js" >"$TMP_DIR/t7_re.log" 2>&1; then
  OUT7="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t7_re.js" 2>&1)"
  check_eq "T7: Wasm->JS->Wasm re-entrant deep spills return exact sum" "$OUT7" "REENT=17004000"
else
  fail "T7: re-entrant compile" "$(tail -n 8 "$TMP_DIR/t7_re.log")"
fi

# ==============================================================================
# TEST 8: Surgical Targeting (`-sELASTIC_STACK_ONLY`) & Flag-Off Cleanliness
# ==============================================================================
echo "--- Test 8: Surgical -sELASTIC_STACK_ONLY targeting & default flag-off check ---"
cat > "$TMP_DIR/t8_only.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>

__attribute__((noinline))
int64_t target_deep(int n) {
  volatile int pad[8]; pad[0] = n;
  if (n <= 0) return 0;
  return target_deep(n - 1) + pad[0];
}

__attribute__((noinline))
int64_t untouched_rec(int n) {
  volatile int pad[8]; pad[0] = n;
  if (n <= 0) return 0;
  return untouched_rec(n - 1) + pad[0];
}

int main(void) {
  printf("ONLY=%lld,%lld\n", (long long)target_deep(25000), (long long)untouched_rec(20));
  return 0;
}
EOF

if "$BIN/emcc" -O2 -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=48 \
    -sELASTIC_STACK_ONLY=target_deep -sSTACK_SIZE=4MB \
    "$TMP_DIR/t8_only.c" -o "$TMP_DIR/t8_only.js" >"$TMP_DIR/t8_only.log" 2>&1; then
  OUT8="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t8_only.js" 2>&1)"
  check_eq "T8: -sELASTIC_STACK_ONLY=target_deep surgically saves target_deep(25000)" "$OUT8" "ONLY=312512500,210"
else
  fail "T8: surgical targeting compile" "$(tail -n 8 "$TMP_DIR/t8_only.log")"
fi

if "$BIN/emcc" -O2 -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=48 \
    -sELASTIC_STACK_ONLY=target_deep,nonexistent_glob_symbol -sSTACK_SIZE=4MB \
    "$TMP_DIR/t8_only.c" -o "$TMP_DIR/t8_unmatched.js" >"$TMP_DIR/t8_unmatched.log" 2>&1; then
  fail "T8b: unmatched ELASTIC_STACK_ONLY glob should fail closed" "unexpectedly succeeded"
elif grep -q "nonexistent_glob_symbol" "$TMP_DIR/t8_unmatched.log"; then
  pass "T8b: partial unmatched -sELASTIC_STACK_ONLY fails closed naming nonexistent_glob_symbol"
else
  fail "T8b: unmatched ELASTIC_STACK_ONLY diagnostic" "$(tail -n 5 "$TMP_DIR/t8_unmatched.log")"
fi

# ==============================================================================
# TEST 9: Pillar 2 Tail-Call Promotion (`-mtail-call -sWASM_TAIL_CALL=1 -sWASM_TAIL_CALL_HOIST_SP=1`)
# ==============================================================================
echo "--- Test 9: -mtail-call + -sWASM_TAIL_CALL=1 mutual tail recursion (depth 500,000) + B3 SP escape ---"
cat > "$TMP_DIR/t9_tail.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>

__attribute__((noinline)) static int64_t odd_sum(int n, int64_t acc);

__attribute__((noinline))
static int64_t even_sum(int n, int64_t acc) {
  if (n <= 0) return acc;
  __attribute__((musttail)) return odd_sum(n - 1, acc + n);
}

__attribute__((noinline))
static int64_t odd_sum(int n, int64_t acc) {
  if (n <= 0) return acc;
  __attribute__((musttail)) return even_sum(n - 1, acc + n);
}

int main(void) {
  printf("TAIL_500K=%lld\n", (long long)even_sum(500000, 0));
  return 0;
}
EOF

if "$BIN/emcc" -O2 -mtail-call -sWASM_TAIL_CALL=1 -sWASM_TAIL_CALL_HOIST_SP=1 \
    "$TMP_DIR/t9_tail.c" -o "$TMP_DIR/t9_tc.js" >"$TMP_DIR/t9_tc.log" 2>&1; then
  OUT9="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t9_tc.js" 2>&1)"
  check_eq "T9a: -mtail-call -sWASM_TAIL_CALL=1 mutual tail recursion depth 500,000 succeeds in O(1) stack" "$OUT9" "TAIL_500K=125000250000"
else
  fail "T9a: -mtail-call compile" "$(tail -n 8 "$TMP_DIR/t9_tc.log")"
fi

# Test 9b (Bug B3): indirect __stack_pointer escape via emscripten_stack_get_current()
# Compile to .o without Clang -mtail-call so LLVM emits `call tail_callee; sp += K; return`,
# then link with -sWASM_TAIL_CALL=1 -sWASM_TAIL_CALL_HOIST_SP=1 to verify our post-link
# TailCallOpt pass refuses to hoist when an intervening call (`emscripten_stack_get_current`) exists!
cat > "$TMP_DIR/t9_b3.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
#include <emscripten/stack.h>

__attribute__((noinline))
int tail_callee(volatile int* p) {
  volatile int clobber[16];
  for (int i = 0; i < 16; i++) clobber[i] = 0x12345678;
  return *p + (clobber[0] - 0x12345678);
}

__attribute__((noinline))
int caller(int x) {
  volatile int buf[8];
  buf[0] = x;
  uintptr_t sp = emscripten_stack_get_current();
  volatile int* p = (volatile int*)sp;
  *p = 0;
  return tail_callee(p);
}

int main(void) {
  printf("B3=%d\n", caller(0));
  return 0;
}
EOF

if "$BIN/emcc" -O2 -c "$TMP_DIR/t9_b3.c" -o "$TMP_DIR/t9_b3.o" >"$TMP_DIR/t9_b3.log" 2>&1 && \
   "$BIN/emcc" -O2 -sWASM_TAIL_CALL=1 -sWASM_TAIL_CALL_HOIST_SP=1 \
     "$TMP_DIR/t9_b3.o" -o "$TMP_DIR/t9_b3.js" >>"$TMP_DIR/t9_b3.log" 2>&1; then
  OUT9B="$("$NODE_BIN" "$TMP_DIR/t9_b3.js" 2>&1)"
  check_eq "T9b (B3): post-link TailCallOpt refuses SP hoist across emscripten_stack_get_current()" "$OUT9B" "B3=0"
else
  fail "T9b (B3): compile" "$(tail -n 8 "$TMP_DIR/t9_b3.log")"
fi

# ==============================================================================
# TEST 10: Differential Equivalence (Uninstrumented vs. ElasticStack Forced 60+ Spills)
# ==============================================================================
echo "--- Test 10: Differential side-effect & memory equivalence (uninstrumented vs. ElasticStack D=8) ---"
cat > "$TMP_DIR/t10_diff.cpp" <<'EOF'
#include <cstdio>
#include <cstdint>
#include <cmath>
#include <vector>
#include <stdexcept>

static std::vector<uint32_t> g_log;
static uint32_t g_mem[64];

__attribute__((noinline))
static double mixed_rec(int d, double x) {
  g_mem[d & 63] ^= (uint32_t)(d * 131 + (int)x);
  if ((d & 31) == 0) g_log.push_back(g_mem[d & 63]);
  if (d <= 0) return x + 1.5;
  if (d == 110) throw std::runtime_error("mid");
  double sub = 0.0;
  if (d == 150) {
    try { sub = mixed_rec(d - 1, x * 0.5 + 1.0); }
    catch (const std::runtime_error&) { g_log.push_back(0xdeadbeef); sub = 3.25; }
  } else {
    sub = mixed_rec(d - 1, x * 0.5 + 1.0);
  }
  return sub + (double)(d & 7) * 0.25;
}

int main() {
  double r1 = mixed_rec(90, 2.0);
  double r2 = mixed_rec(200, 4.0);
  uint32_t h = 2166136261u;
  for (uint32_t v : g_log) h = (h ^ v) * 16777619u;
  for (int i = 0; i < 64; i++) h = (h ^ g_mem[i]) * 16777619u;
  std::printf("DIFF=%.6f,%.6f,LOG=%zu,HASH=%08x\n", r1, r2, g_log.size(), h);
  return 0;
}
EOF

"$BIN/em++" -O2 -sMEMORY64=1 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1 "$TMP_DIR/t10_diff.cpp" -o "$TMP_DIR/t10_orig.js" >"$TMP_DIR/t10_orig.log" 2>&1
ORIG10="$("$NODE_BIN" --stack-size=8192 "$TMP_DIR/t10_orig.js" 2>&1)"

if "$BIN/em++" -O2 -sMEMORY64=1 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1 \
    -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=8 \
    "$TMP_DIR/t10_diff.cpp" -o "$TMP_DIR/t10_es.js" >"$TMP_DIR/t10_es.log" 2>&1; then
  ES10="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t10_es.js" 2>&1)"
  check_eq "T10: differential trace/memory/float/EH hash matches uninstrumented byte-for-byte" "$ES10" "$ORIG10"
else
  fail "T10: differential compile" "$(tail -n 10 "$TMP_DIR/t10_es.log")"
fi

# ==============================================================================
# TEST 11: Opt-In Flag Gating, Fail-Closed Compatibility, & -sELASTIC_STACK_STATS=1
# ==============================================================================
echo "--- Test 11: Opt-in flag gating, fail-closed modes, and -sELASTIC_STACK_STATS=1 ---"
"$BIN/emcc" -O2 "$TMP_DIR/t2_mutual.c" -o "$TMP_DIR/t11_def.js" >"$TMP_DIR/t11_def.log" 2>&1
"$BIN/emcc" -O2 -sWASM_LOCAL_COLORING=0 "$TMP_DIR/t2_mutual.c" -o "$TMP_DIR/t11_off.js" >"$TMP_DIR/t11_off.log" 2>&1
if cmp -s "$TMP_DIR/t11_def.wasm" "$TMP_DIR/t11_off.wasm"; then
  pass "T11a: plain -O2 emits byte-identical .wasm to -O2 -sWASM_LOCAL_COLORING=0 (opt-in)"
else
  fail "T11a: plain -O2 differs from -sWASM_LOCAL_COLORING=0" "wasm bytes differ"
fi

if "$BIN/emcc" -O2 -sWASM_LOCAL_COLORING=1 "$TMP_DIR/t2_mutual.c" -o "$TMP_DIR/t11_lc.js" >"$TMP_DIR/t11_lc.log" 2>&1; then
  OUT11LC="$("$NODE_BIN" --stack-size=8192 "$TMP_DIR/t11_lc.js" 2>&1)"
  check_eq "T11b: opt-in -sWASM_LOCAL_COLORING=1 produces identical runtime output" "$OUT11LC" "$REF2"
else
  fail "T11b: -sWASM_LOCAL_COLORING=1 compile" "$(tail -n 6 "$TMP_DIR/t11_lc.log")"
fi

for bad_flag in "-sASYNCIFY=1" "-sWASM=0" "-sSIDE_MODULE=1"; do
  if "$BIN/emcc" -O2 -sELASTIC_STACK=1 "$bad_flag" "$TMP_DIR/t1_deep.c" -o "$TMP_DIR/t11_bad.js" >"$TMP_DIR/t11_bad.log" 2>&1; then
    fail "T11c: -sELASTIC_STACK=1 $bad_flag should fail closed" "exited 0"
  else
    if grep -q "error:" "$TMP_DIR/t11_bad.log"; then
      pass "T11c: -sELASTIC_STACK=1 $bad_flag fails closed with explicit error"
    else
      fail "T11c: -sELASTIC_STACK=1 $bad_flag missing error message" "$(cat "$TMP_DIR/t11_bad.log")"
    fi
  fi
done

if "$BIN/emcc" -O2 -sELASTIC_STACK=1 -sELASTIC_STACK_STATS=1 "$TMP_DIR/t1_deep.c" -o "$TMP_DIR/t11_stats.js" >"$TMP_DIR/t11_stats.log" 2>&1; then
  if grep -q "elastic-stack:" "$TMP_DIR/t11_stats.log"; then
    pass "T11d: -sELASTIC_STACK_STATS=1 reports instrumentation summary"
  else
    fail "T11d: -sELASTIC_STACK_STATS=1 missing summary" "$(cat "$TMP_DIR/t11_stats.log")"
  fi
else
  fail "T11d: -sELASTIC_STACK_STATS=1 compile" "$(tail -n 6 "$TMP_DIR/t11_stats.log")"
fi

# ==============================================================================
# TEST 12 (Bug B4): Uncaught C++ Exception Escaping Instrumented Function Into Uninstrumented main
# ==============================================================================
echo "--- Test 12 (B4): Uncaught C++ exception escaping instrumented callee into uninstrumented caller ---"
cat > "$TMP_DIR/t12_b4.cpp" <<'EOF'
#include <cstdio>
#include <stdexcept>

__attribute__((noinline))
static int rec(int n, int boom) {
  volatile int x = n;
  if (boom && n == 1) throw std::runtime_error("escape");
  if (n <= 0) return 0;
  return rec(n - 1, boom) + x;
}

int main() {
  int caught = 0;
  try {
    rec(20, 1);
  } catch (const std::runtime_error&) {
    caught = 1;
  }
  int r1 = rec(20, 0);
  int r2 = rec(5, 0);
  std::printf("caught=%d r1=%d r2=%d\n", caught, r1, r2);
  return 0;
}
EOF

"$BIN/em++" -O2 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1 "$TMP_DIR/t12_b4.cpp" -o "$TMP_DIR/t12_orig.js" >"$TMP_DIR/t12_orig.log" 2>&1
ORIG12="$("$NODE_BIN" "$TMP_DIR/t12_orig.js" 2>&1)"
if "$BIN/em++" -O2 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1 \
    -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=8 \
    "$TMP_DIR/t12_b4.cpp" -o "$TMP_DIR/t12_es.js" >"$TMP_DIR/t12_es.log" 2>&1; then
  ES12="$("$NODE_BIN" "$TMP_DIR/t12_es.js" 2>&1)"
  check_eq "T12 (B4): uncaught C++ exception into main preserves gDepth/gState for subsequent calls" "$ES12" "$ORIG12"
else
  fail "T12 (B4): compile" "$(tail -n 8 "$TMP_DIR/t12_es.log")"
fi

# ==============================================================================
# TEST 13 (Bug B5): Wasm -> JS -> wasmTable.get(fnPtr) Callback While gDepth != 0
# ==============================================================================
echo "--- Test 13 (B5): Wasm -> JS -> wasmTable.get(fnPtr) callback while gDepth != 0 ---"
cat > "$TMP_DIR/t13_b5.c" <<'EOF'
#include <stdio.h>
#include <emscripten.h>

typedef int (*rec_fn)(int);

__attribute__((noinline))
static int rec_b(int n) {
  volatile int x = n;
  if (n <= 0) return 1;
  return rec_b(n - 1) * 3 + x;
}

__attribute__((noinline))
static int rec_a(int n, rec_fn cb) {
  volatile int x = n;
  if (n == 5) {
    int r = EM_ASM_INT({ return wasmTable.get($0)($1); }, cb, 15);
    return rec_a(n - 1, cb) + r + x;
  }
  if (n <= 0) return 0;
  return rec_a(n - 1, cb) + x;
}

int main(void) {
  int r1 = rec_a(20, rec_b);
  int r2 = rec_a(18, rec_b);
  printf("B5 r1=%d r2=%d\n", r1, r2);
  return 0;
}
EOF

"$BIN/emcc" -O2 -sEXPORTED_RUNTIME_METHODS=wasmTable "$TMP_DIR/t13_b5.c" -o "$TMP_DIR/t13_orig.js" >"$TMP_DIR/t13_orig.log" 2>&1
ORIG13="$("$NODE_BIN" "$TMP_DIR/t13_orig.js" 2>&1)"
if "$BIN/emcc" -O2 -sEXPORTED_RUNTIME_METHODS=wasmTable \
    -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=8 \
    "$TMP_DIR/t13_b5.c" -o "$TMP_DIR/t13_es.js" >"$TMP_DIR/t13_es.log" 2>&1; then
  ES13="$("$NODE_BIN" "$TMP_DIR/t13_es.js" 2>&1)"
  check_eq "T13 (B5): Wasm -> JS -> wasmTable.get(fnPtr) callback while gDepth != 0 matches uninstrumented" "$ES13" "$ORIG13"
else
  fail "T13 (B5): compile" "$(tail -n 8 "$TMP_DIR/t13_es.log")"
fi

# ==============================================================================
# TEST 14 (Bug B7): Modern Exnref EH RAII Destructor Spilling Across Segment Boundary
# ==============================================================================
echo "--- Test 14 (B7): Modern Exnref EH RAII destructor spilling across segment boundary ---"
cat > "$TMP_DIR/t14_b7.cpp" <<'EOF'
#include <cstdio>
#include <stdexcept>

static int g_dtor_val = 0;

__attribute__((noinline))
static int helper_rec(int n) {
  volatile int x = n;
  if (n <= 0) return 0;
  return helper_rec(n - 1) + x;
}

struct SpillingDtor {
  int k;
  explicit SpillingDtor(int v) : k(v) {}
  ~SpillingDtor() {
    g_dtor_val += helper_rec(k);
  }
};

__attribute__((noinline))
static int outer_exn(int n) {
  SpillingDtor g(20);
  if (n <= 0) throw std::runtime_error("b7");
  return outer_exn(n - 1) + 1;
}

int main() {
  int caught = 0;
  try {
    outer_exn(3);
  } catch (const std::runtime_error&) {
    caught = 1;
  }
  std::printf("B7 caught=%d dtor_val=%d\n", caught, g_dtor_val);
  return 0;
}
EOF

"$BIN/em++" -O2 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0 "$TMP_DIR/t14_b7.cpp" -o "$TMP_DIR/t14_orig.js" >"$TMP_DIR/t14_orig.log" 2>&1
ORIG14="$("$NODE_BIN" "$TMP_DIR/t14_orig.js" 2>&1)"
if "$BIN/em++" -O2 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0 \
    -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=8 \
    "$TMP_DIR/t14_b7.cpp" -o "$TMP_DIR/t14_es.js" >"$TMP_DIR/t14_es.log" 2>&1; then
  ES14="$("$NODE_BIN" "$TMP_DIR/t14_es.js" 2>&1)"
  check_eq "T14 (B7): Modern Exnref RAII cleanup pad preserves exnref local across spills" "$ES14" "$ORIG14"
else
  fail "T14 (B7): compile" "$(tail -n 8 "$TMP_DIR/t14_es.log")"
fi

# ==============================================================================
# TEST 15 (Bug B9): Modern Exnref try_table Catch Arm Restores gDepth in Loop
# ==============================================================================
echo "--- Test 15 (B9): Modern Exnref try_table catch loop restores gDepth ---"
cat > "$TMP_DIR/t15_b9.cpp" <<'EOF'
#include <cstdio>
#include <stdexcept>

__attribute__((noinline))
static int thrower(int n) {
  volatile int x = n;
  if (n <= 0) throw std::runtime_error("b9");
  return thrower(n - 1) + x;
}

__attribute__((noinline))
static int catch_loop(int iters) {
  int sum = 0;
  for (int i = 0; i < iters; i++) {
    try {
      sum += thrower(5);
    } catch (const std::runtime_error&) {
      sum += 1;
    }
  }
  return sum;
}

int main() {
  std::printf("B9 sum=%d\n", catch_loop(3));
  return 0;
}
EOF

"$BIN/em++" -O2 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0 "$TMP_DIR/t15_b9.cpp" -o "$TMP_DIR/t15_orig.js" >"$TMP_DIR/t15_orig.log" 2>&1
ORIG15="$("$NODE_BIN" "$TMP_DIR/t15_orig.js" 2>&1)"
if "$BIN/em++" -O2 -fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0 \
    -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=8 \
    "$TMP_DIR/t15_b9.cpp" -o "$TMP_DIR/t15_es.js" >"$TMP_DIR/t15_es.log" 2>&1; then
  ES15="$("$NODE_BIN" "$TMP_DIR/t15_es.js" 2>&1)"
  check_eq "T15 (B9): Modern Exnref try_table catch loop restores gDepth identically" "$ES15" "$ORIG15"
else
  fail "T15 (B9): compile" "$(tail -n 8 "$TMP_DIR/t15_es.log")"
fi

# ==============================================================================
# TEST 16 (Bug B10): -sSUPPORT_LONGJMP=wasm (2-param __c_longjmp) Across Spills (Legacy & Exnref)
# ==============================================================================
echo "--- Test 16 (B10): -sSUPPORT_LONGJMP=wasm across spilled segments (Legacy & Exnref EH) ---"
cat > "$TMP_DIR/t16_b10.c" <<'EOF'
#include <stdio.h>
#include <setjmp.h>

static jmp_buf g_jb;

__attribute__((noinline))
static int rec_lj(int n, int do_jump) {
  volatile int x = n;
  if (do_jump && n == 1) longjmp(g_jb, 42);
  if (n <= 0) return 0;
  return rec_lj(n - 1, do_jump) + x;
}

int main(void) {
  int v = setjmp(g_jb);
  if (v == 0) {
    rec_lj(20, 1);
  }
  int after = rec_lj(20, 0);
  printf("B10 v=%d after=%d\n", v, after);
  return 0;
}
EOF

"$BIN/emcc" -O2 -sSUPPORT_LONGJMP=wasm -sWASM_LEGACY_EXCEPTIONS=1 "$TMP_DIR/t16_b10.c" -o "$TMP_DIR/t16_orig.js" >"$TMP_DIR/t16_orig.log" 2>&1
ORIG16="$("$NODE_BIN" "$TMP_DIR/t16_orig.js" 2>&1)"

if "$BIN/emcc" -O2 -sSUPPORT_LONGJMP=wasm -sWASM_LEGACY_EXCEPTIONS=1 \
    -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=8 \
    "$TMP_DIR/t16_b10.c" -o "$TMP_DIR/t16_leg.js" >"$TMP_DIR/t16_leg.log" 2>&1; then
  ES16A="$("$NODE_BIN" "$TMP_DIR/t16_leg.js" 2>&1)"
  check_eq "T16a (B10): -sSUPPORT_LONGJMP=wasm (Legacy EH) matches uninstrumented" "$ES16A" "$ORIG16"
else
  fail "T16a (B10): Legacy EH longjmp compile" "$(tail -n 8 "$TMP_DIR/t16_leg.log")"
fi

if "$BIN/emcc" -O2 -sSUPPORT_LONGJMP=wasm -sWASM_LEGACY_EXCEPTIONS=0 \
    -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=8 \
    "$TMP_DIR/t16_b10.c" -o "$TMP_DIR/t16_exn.js" >"$TMP_DIR/t16_exn.log" 2>&1; then
  ES16B="$("$NODE_BIN" "$TMP_DIR/t16_exn.js" 2>&1)"
  check_eq "T16b (B10): -sSUPPORT_LONGJMP=wasm (Exnref EH) matches uninstrumented" "$ES16B" "$ORIG16"
else
  fail "T16b (B10): Exnref EH longjmp compile" "$(tail -n 8 "$TMP_DIR/t16_exn.log")"
fi

# ==============================================================================
# TEST 17 (Bug R2-1): -sELASTIC_STACK_IGNORE_INDIRECT=1 Through Uninstrumented Intermediary
# ==============================================================================
echo "--- Test 17 (R2-1): -sELASTIC_STACK_IGNORE_INDIRECT=1 through uninstrumented intermediary ---"
cat > "$TMP_DIR/t17_r21.c" <<'EOF'
#include <stdio.h>

typedef int (*rec_fn)(int);

__attribute__((noinline))
static int rec_b(int n) {
  volatile int x = n;
  if (n <= 0) return 1;
  return rec_b(n - 1) * 3 + x;
}

static volatile rec_fn g_b = rec_b;

__attribute__((noinline))
static int uninst_mid(int n) {
  return g_b(n) + 100;
}

__attribute__((noinline))
static int rec_a(int n) {
  volatile int x = n;
  if (n == 5) {
    int r = uninst_mid(15);
    return rec_a(n - 1) + r + x;
  }
  if (n <= 0) return 0;
  return rec_a(n - 1) + x;
}

int main(void) {
  printf("R21 r1=%d r2=%d\n", rec_a(20), rec_a(18));
  return 0;
}
EOF

"$BIN/emcc" -O2 "$TMP_DIR/t17_r21.c" -o "$TMP_DIR/t17_orig.js" >"$TMP_DIR/t17_orig.log" 2>&1
ORIG17="$("$NODE_BIN" "$TMP_DIR/t17_orig.js" 2>&1)"
if "$BIN/emcc" -O2 -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=8 -sELASTIC_STACK_IGNORE_INDIRECT=1 \
    "$TMP_DIR/t17_r21.c" -o "$TMP_DIR/t17_es.js" >"$TMP_DIR/t17_es.log" 2>&1; then
  ES17="$("$NODE_BIN" "$TMP_DIR/t17_es.js" 2>&1)"
  check_eq "T17 (R2-1): IGNORE_INDIRECT=1 isolates uninstrumented direct intermediary" "$ES17" "$ORIG17"
else
  fail "T17 (R2-1): compile" "$(tail -n 8 "$TMP_DIR/t17_es.log")"
fi

# ==============================================================================
# TEST 18 (Bug R2-2): -sELASTIC_STACK_EXCLUDE Called Indirectly (Zero Duplicate Side Effects!)
# ==============================================================================
echo "--- Test 18 (R2-2): -sELASTIC_STACK_EXCLUDE called indirectly preserves exact post-call side effects ---"
cat > "$TMP_DIR/t18_r22.c" <<'EOF'
#include <stdio.h>

typedef int (*rec_fn)(int);
static int g_post_calls = 0;

__attribute__((noinline))
static int rec_b(int n) {
  volatile int x = n;
  if (n <= 0) return 1;
  return rec_b(n - 1) * 3 + x;
}

static volatile rec_fn g_b = rec_b;

__attribute__((noinline))
int uninst_mid(int n) {
  int r = g_b(n);
  g_post_calls++;
  return r + 100;
}

static volatile rec_fn g_mid = uninst_mid;

__attribute__((noinline))
static int rec_a(int n) {
  volatile int x = n;
  if (n == 5) {
    int r = g_mid(15);
    return rec_a(n - 1) + r + x;
  }
  if (n <= 0) return 0;
  return rec_a(n - 1) + x;
}

int main(void) {
  int r = rec_a(20);
  printf("R22 r=%d post=%d\n", r, g_post_calls);
  return 0;
}
EOF

"$BIN/emcc" -O2 "$TMP_DIR/t18_r22.c" -o "$TMP_DIR/t18_orig.js" >"$TMP_DIR/t18_orig.log" 2>&1
ORIG18="$("$NODE_BIN" "$TMP_DIR/t18_orig.js" 2>&1)"
if "$BIN/emcc" -O2 -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=8 -sELASTIC_STACK_EXCLUDE=uninst_mid \
    "$TMP_DIR/t18_r22.c" -o "$TMP_DIR/t18_es.js" >"$TMP_DIR/t18_es.log" 2>&1; then
  ES18="$("$NODE_BIN" "$TMP_DIR/t18_es.js" 2>&1)"
  check_eq "T18 (R2-2): EXCLUDE called indirectly executes post-call side effects exactly once" "$ES18" "$ORIG18"
else
  fail "T18 (R2-2): compile" "$(tail -n 8 "$TMP_DIR/t18_es.log")"
fi

# ==============================================================================
# TEST 19 (Bug R2-6.1): Fail Closed on Emscripten JS Exceptions & JS Longjmp
# ==============================================================================
echo "--- Test 19 (R2-6.1): Fail closed on JS exceptions (-fexceptions) and JS longjmp ---"
if "$BIN/em++" -O2 -fexceptions -sELASTIC_STACK=1 "$TMP_DIR/t12_b4.cpp" -o "$TMP_DIR/t19_jse.js" >"$TMP_DIR/t19_jse.log" 2>&1; then
  fail "T19a (R2-6.1): -fexceptions -sELASTIC_STACK=1 should fail closed" "exited 0"
else
  if grep -q "fwasm-exceptions" "$TMP_DIR/t19_jse.log"; then
    pass "T19a (R2-6.1): -fexceptions -sELASTIC_STACK=1 fails closed directing to -fwasm-exceptions"
  else
    fail "T19a (R2-6.1): unexpected error" "$(cat "$TMP_DIR/t19_jse.log")"
  fi
fi

if "$BIN/emcc" -O2 -sSUPPORT_LONGJMP=emscripten -sELASTIC_STACK=1 "$TMP_DIR/t16_b10.c" -o "$TMP_DIR/t19_jslj.js" >"$TMP_DIR/t19_jslj.log" 2>&1; then
  fail "T19b (R2-6.1): -sSUPPORT_LONGJMP=emscripten -sELASTIC_STACK=1 should fail closed" "exited 0"
else
  if grep -q "SUPPORT_LONGJMP=wasm" "$TMP_DIR/t19_jslj.log"; then
    pass "T19b (R2-6.1): -sSUPPORT_LONGJMP=emscripten -sELASTIC_STACK=1 fails closed directing to wasm longjmp"
  else
    fail "T19b (R2-6.1): unexpected error" "$(cat "$TMP_DIR/t19_jslj.log")"
  fi
fi

# ==============================================================================
# TEST 20 (Issue #57): Trap Recovery After ELASTIC_STACK_MAX_BYTES Exhaustion
# ==============================================================================
echo "--- Test 20 (#57): Recover cleanly after ELASTIC_STACK_MAX_BYTES trap ---"
cat > "$TMP_DIR/t20_trap.c" <<'EOF'
#include <stdint.h>
#include <emscripten.h>

extern int __lean_emscripten_elastic_stack_bytes(void);
extern int __lean_emscripten_elastic_stack_depth(void);

EMSCRIPTEN_KEEPALIVE
__attribute__((noinline))
int rec_trap(int n) {
  volatile int pad[16];
  pad[0] = n;
  if (n <= 0) return 0;
  return rec_trap(n - 1) + pad[0];
}

EMSCRIPTEN_KEEPALIVE
int get_bytes(void) { return __lean_emscripten_elastic_stack_bytes(); }

EMSCRIPTEN_KEEPALIVE
int get_depth(void) { return __lean_emscripten_elastic_stack_depth(); }
EOF

if "$BIN/emcc" -O2 -sELASTIC_STACK=1 -sELASTIC_STACK_INTRINSICS=1 -sELASTIC_STACK_SEGMENT_DEPTH=8 \
    -sELASTIC_STACK_MAX_BYTES=65536 -sSTACK_SIZE=4MB -sMODULARIZE=1 -sEXPORT_NAME=createT20 \
    -sEXPORTED_FUNCTIONS=_rec_trap,_get_bytes,_get_depth \
    "$TMP_DIR/t20_trap.c" -o "$TMP_DIR/t20_trap.js" >"$TMP_DIR/t20_trap.log" 2>&1; then
  OUT20="$("$NODE_BIN" --stack-size=384 -e "
    const create = require('$TMP_DIR/t20_trap.js');
    create().then(M => {
      let trapped = false;
      try { M._rec_trap(50000); } catch (e) { trapped = true; }
      const r1 = M._rec_trap(5);
      const b1 = M._get_bytes();
      const d1 = M._get_depth();
      const r2 = M._rec_trap(100);
      const b2 = M._get_bytes();
      const d2 = M._get_depth();
      console.log('TRAP=' + [trapped, r1, b1, d1, r2, b2, d2].join(','));
    }).catch(e => { console.error(e); process.exit(1); });
  " 2>&1 || true)"
  check_eq "T20 (#57): ELASTIC_STACK_MAX_BYTES trap recovers cleanly with zero leaked spill bytes" \
    "$OUT20" "TRAP=true,15,0,0,5050,0,0"
else
  fail "T20 (#57): compile" "$(tail -n 10 "$TMP_DIR/t20_trap.log")"
fi

# ==============================================================================
# TEST 21 (Issue #58): -sEVAL_CTORS=1 + -sELASTIC_STACK=1 Pass Ordering & Mem0 Safety
# ==============================================================================
echo "--- Test 21 (#58): -sEVAL_CTORS=1 + -sELASTIC_STACK=1 preserves Memory 0 & deep spills ---"
cat > "$TMP_DIR/t21_ctors.cpp" <<'EOF'
#include <cstdio>
#include <cstdint>

__attribute__((noinline))
static int64_t rec_sum(int n) {
  volatile int x = n;
  if (n <= 0) return 0;
  return rec_sum(n - 1) + x;
}

struct GlobalInit {
  uint32_t magic;
  int64_t precomputed;
  GlobalInit() : magic(0x11223344u), precomputed(rec_sum(10)) {}
};

static GlobalInit g_init;

int main() {
  int64_t deep = rec_sum(20000);
  printf("CTOR=%08x,%lld,%lld\n", g_init.magic, (long long)g_init.precomputed, (long long)deep);
  return 0;
}
EOF

if "$BIN/em++" -O2 -sEVAL_CTORS=1 -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=16 -sSTACK_SIZE=4MB \
    "$TMP_DIR/t21_ctors.cpp" -o "$TMP_DIR/t21_ctors.js" >"$TMP_DIR/t21_ctors.log" 2>&1; then
  OUT21="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t21_ctors.js" 2>&1 || true)"
  check_eq "T21 (#58): -sEVAL_CTORS=1 + -sELASTIC_STACK=1 preserves ctor data and survives depth 20,000" \
    "$OUT21" "CTOR=11223344,55,200010000"
else
  fail "T21 (#58): compile" "$(tail -n 10 "$TMP_DIR/t21_ctors.log")"
fi

# ==============================================================================
# TEST 22 (Issue #61(1)): -O2 Protects ELASTIC_STACK_ONLY Glob Target From Inlining
# ==============================================================================
echo "--- Test 22 (#61(1)): -O2 preserves small single-caller ELASTIC_STACK_ONLY glob target ---"
cat > "$TMP_DIR/t22_inline.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>

// Intentionally small, single-caller helper (compiled at -O0 to .o so Clang keeps it separate,
// then linked with -O2 so lean-emscripten's Wasm inliner would inline it without #61(1) protection!)
int64_t small_rec_target(int n) {
  volatile int x = n;
  if (n <= 0) return 0;
  return small_rec_target(n - 1) + x;
}

int main(void) {
  printf("INL=%lld\n", (long long)small_rec_target(25000));
  return 0;
}
EOF

if "$BIN/emcc" -O0 -c "$TMP_DIR/t22_inline.c" -o "$TMP_DIR/t22_inline.o" >"$TMP_DIR/t22_inline.log" 2>&1 && \
   "$BIN/emcc" -O2 -sELASTIC_STACK=1 -sELASTIC_STACK_SEGMENT_DEPTH=16 \
    -sELASTIC_STACK_ONLY=small_rec_* -sSTACK_SIZE=4MB \
    "$TMP_DIR/t22_inline.o" -o "$TMP_DIR/t22_inline.js" >>"$TMP_DIR/t22_inline.log" 2>&1; then
  OUT22="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t22_inline.js" 2>&1 || true)"
  check_eq "T22 (#61(1)): -O2 protects ELASTIC_STACK_ONLY=small_rec_* and survives depth 25,000" \
    "$OUT22" "INL=312512500"
else
  fail "T22 (#61(1)): compile" "$(tail -n 10 "$TMP_DIR/t22_inline.log")"
fi

# ==============================================================================
# TEST 23 (Issue #61(3)): O(1) Self & Mutual Tail Calls Inside Elastic Stack Targets
# ==============================================================================
echo "--- Test 23 (#61(3)): O(1) self & mutual musttail under strict 64 KiB Elastic Stack cap ---"
cat > "$TMP_DIR/t23_tail.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>

extern int __lean_emscripten_elastic_stack_bytes(void);

__attribute__((noinline))
static int64_t self_tail(int n, int64_t acc) {
  if (n <= 0) return acc;
  __attribute__((musttail)) return self_tail(n - 1, acc + 1);
}

__attribute__((noinline)) static int64_t odd_tail(int n, int64_t acc);

__attribute__((noinline))
static int64_t even_tail(int n, int64_t acc) {
  if (n <= 0) return acc;
  __attribute__((musttail)) return odd_tail(n - 1, acc + 1);
}

__attribute__((noinline))
static int64_t odd_tail(int n, int64_t acc) {
  if (n <= 0) return acc;
  __attribute__((musttail)) return even_tail(n - 1, acc + 1);
}

int main(void) {
  int64_t s = self_tail(200000, 0);
  int b1 = __lean_emscripten_elastic_stack_bytes();
  int64_t m = even_tail(200000, 0);
  int b2 = __lean_emscripten_elastic_stack_bytes();
  printf("TAIL_ES=%lld,%d,%lld,%d\n", (long long)s, b1, (long long)m, b2);
  return 0;
}
EOF

if "$BIN/emcc" -O2 -mtail-call -sELASTIC_STACK=1 -sELASTIC_STACK_INTRINSICS=1 \
    -sELASTIC_STACK_SEGMENT_DEPTH=8 -sELASTIC_STACK_MAX_BYTES=65536 \
    "$TMP_DIR/t23_tail.c" -o "$TMP_DIR/t23_tail.js" >"$TMP_DIR/t23_tail.log" 2>&1; then
  OUT23="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t23_tail.js" 2>&1 || true)"
  check_eq "T23 (#61(3)): O(1) self (200k) & mutual (200k) musttail succeed under 64 KiB Elastic Stack cap" \
    "$OUT23" "TAIL_ES=200000,0,200000,0"
else
  fail "T23 (#61(3)): compile" "$(tail -n 10 "$TMP_DIR/t23_tail.log")"
fi

echo ""
echo "================================================================"
echo "  Elastic Stack E2E Summary: $PASS passed, $FAIL failed"
echo "================================================================"
[ "$FAIL" -eq 0 ]
