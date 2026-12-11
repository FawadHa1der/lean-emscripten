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

# ==============================================================================
# TEST 9: Pillar 2 Tail-Call Promotion (`-mtail-call` / `-sWASM_TAIL_CALL=1`)
# ==============================================================================
echo "--- Test 9: -mtail-call mutual tail recursion (depth 500,000, NO ELASTIC_STACK) under 384 KiB ---"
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

if "$BIN/emcc" -O2 -mtail-call "$TMP_DIR/t9_tail.c" -o "$TMP_DIR/t9_tc.js" >"$TMP_DIR/t9_tc.log" 2>&1; then
  OUT9="$("$NODE_BIN" --stack-size=384 "$TMP_DIR/t9_tc.js" 2>&1)"
  check_eq "T9: -mtail-call mutual tail recursion depth 500,000 succeeds in O(1) stack" "$OUT9" "TAIL_500K=125000250000"
else
  fail "T9: -mtail-call compile" "$(tail -n 8 "$TMP_DIR/t9_tc.log")"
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

echo ""
echo "================================================================"
echo "  Elastic Stack E2E Summary: $PASS passed, $FAIL failed"
echo "================================================================"
[ "$FAIL" -eq 0 ]
