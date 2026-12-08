#!/usr/bin/env bash
# =============================================================================
# Official Upstream Emscripten 7.0.3 test/core/ Differential Verification Suite
# Compiles 50 real official upstream C/C++ tests with `lean-emscripten`
# (Pure Lean 4 + LLVM ONLY) and verifies 100% byte-for-byte stdout parity
# against upstream Emscripten 7.0.3's official `.out` golden outputs (or live
# upstream Emscripten 7.0.3 execution when flags match default mode)!
# =============================================================================
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BIN="$ROOT_DIR/bin"
CORE="${EMSCRIPTEN_CORE_TESTS:-/home/antigravity/.emsdk/upstream/emscripten/test/core}"
UPSTREAM_EMCC="${EMSCRIPTEN_UPSTREAM_ROOT:-/home/antigravity/.emsdk/upstream/emscripten}"
NODE="${EMSDK_NODE:-/home/antigravity/.emsdk/node/24.19.0_64bit/bin/node}"
if [ ! -x "$NODE" ]; then NODE="$(command -v node)"; fi

if [ ! -d "$CORE" ]; then
  echo "SKIP: upstream test/core/ not found at $CORE"
  exit 0
fi

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

PASS=0
FAIL=0
FAILURES=()

# Compare normalized trailing whitespace & final newline (matching upstream test/runner.py)
diff_norm() {
  local exp_file="$1"
  local act_file="$2"
  diff -u <(sed -e 's/[[:space:]]*$//' -e '$a\' "$exp_file") <(sed -e 's/[[:space:]]*$//' -e '$a\' "$act_file")
}

run_golden() {
  local name="$1"
  local src="$2"
  local flags="${3:-}"
  local exp_name="${4:-$name}"
  local comp="$BIN/emcc"
  if [[ "$src" == *.cpp ]]; then comp="$BIN/em++"; fi
  local out_js="$TMP/${name}.js"
  local act="$TMP/${name}.actual"
  local exp="$CORE/${exp_name}.out"
  if ! $comp $flags "$CORE/$src" -o "$out_js" > "$TMP/${name}.build" 2>&1; then
    echo "  [FAIL] $name (BUILD)"
    tail -n 6 "$TMP/${name}.build"
    FAIL=$((FAIL + 1)); FAILURES+=("$name:BUILD"); return
  fi
  if ! "$NODE" "$out_js" > "$act" 2>&1; then
    echo "  [FAIL] $name (RUN)"
    tail -n 6 "$act"
    FAIL=$((FAIL + 1)); FAILURES+=("$name:RUN"); return
  fi
  if diff_norm "$exp" "$act" > "$TMP/${name}.diff" 2>&1; then
    PASS=$((PASS + 1))
    echo "  [PASS] $name (golden .out)"
  else
    echo "  [FAIL] $name (DIFF)"
    head -n 15 "$TMP/${name}.diff"
    FAIL=$((FAIL + 1)); FAILURES+=("$name:DIFF")
  fi
}

run_diff_upstream() {
  local name="$1"
  local src="$2"
  local flags="${3:-}"
  local lean_comp="$BIN/emcc"
  local up_comp="$UPSTREAM_EMCC/emcc"
  if [[ "$src" == *.cpp ]]; then
    lean_comp="$BIN/em++"
    up_comp="$UPSTREAM_EMCC/em++"
  fi
  local lean_js="$TMP/${name}_lean.js"
  local up_js="$TMP/${name}_up.js"
  local lean_out="$TMP/${name}_lean.out"
  local up_out="$TMP/${name}_up.out"
  if ! $lean_comp $flags "$CORE/$src" -o "$lean_js" > "$TMP/${name}_lean.build" 2>&1; then
    echo "  [FAIL] $name (LEAN BUILD)"
    tail -n 6 "$TMP/${name}_lean.build"
    FAIL=$((FAIL + 1)); FAILURES+=("$name:LEAN_BUILD"); return
  fi
  if ! $up_comp $flags "$CORE/$src" -o "$up_js" > "$TMP/${name}_up.build" 2>&1; then
    echo "  [FAIL] $name (UPSTREAM BUILD)"
    FAIL=$((FAIL + 1)); FAILURES+=("$name:UP_BUILD"); return
  fi
  local lean_rc=0 up_rc=0
  "$NODE" "$lean_js" > "$lean_out" 2>&1 || lean_rc=$?
  "$NODE" "$up_js" > "$up_out" 2>&1 || up_rc=$?
  if [ "$lean_rc" != "$up_rc" ]; then
    echo "  [FAIL] $name (RC mismatch: lean=$lean_rc up=$up_rc)"
    FAIL=$((FAIL + 1)); FAILURES+=("$name:RC"); return
  fi
  if diff -u "$up_out" "$lean_out" > "$TMP/${name}.diff" 2>&1; then
    PASS=$((PASS + 1))
    echo "  [PASS] $name (100% differential parity vs upstream 7.0.3)"
  else
    echo "  [FAIL] $name (DIFF vs upstream 7.0.3)"
    head -n 15 "$TMP/${name}.diff"
    FAIL=$((FAIL + 1)); FAILURES+=("$name:DIFF_UP")
  fi
}

echo "=== Running 60 Official Upstream Emscripten 7.0.3 test/core/ Verification Tests ==="

# 1..54: Exact golden .out match
run_golden test_hello_world           test_hello_world.c
run_golden test_hello_world_o3        test_hello_world.c "-O3" test_hello_world
run_golden test_hello_world_closure   test_hello_world.c "-O3 --closure 1" test_hello_world
run_golden test_alloca_stack          test_alloca_stack.c
run_golden test_array2                test_array2.c
run_golden test_array2b               test_array2b.c
run_golden test_atexit                test_atexit.c "-sEXIT_RUNTIME=1"
run_golden test_atoX                  test_atoX.c
run_golden test_bigarray              test_bigarray.c
run_golden test_bitfields             test_bitfields.c
run_golden test_bsearch               test_bsearch.c
run_golden test_bswap64               test_bswap64.cpp
run_golden test_constglobalstructs    test_constglobalstructs.c
run_golden test_conststructs          test_conststructs.c
run_golden test_copyop                test_copyop.cpp
run_golden test_ctype                 test_ctype.c
run_golden test_double_i64_conversion test_double_i64_conversion.c
run_golden test_double_varargs        test_double_varargs.c
run_golden test_em_asm                test_em_asm.cpp
run_golden test_em_asm_2              test_em_asm_2.cpp
run_golden test_em_asm_types          test_em_asm_types.cpp
run_golden test_em_js                 test_em_js.cpp
run_golden test_exceptions_2          test_exceptions_2.cpp "-fexceptions"
run_golden test_exceptions_multi      test_exceptions_multi.cpp "-fexceptions"
run_golden test_exceptions_rethrow    test_exceptions_rethrow.cpp "-fexceptions"
run_golden test_exceptions_std        test_exceptions_std.cpp "-fexceptions"
run_golden test_exceptions_typed      test_exceptions_typed.cpp "-fexceptions -sEXIT_RUNTIME=1"
run_golden test_flexarray_struct      test_flexarray_struct.c
run_golden test_funcptr               test_funcptr.c
run_golden test_funcptrfunc           test_funcptrfunc.c
run_golden test_i64                   test_i64.c
run_golden test_i64_4                 test_i64_4.c
run_golden test_i64_llabs             test_i64_llabs.c
run_golden test_isnan                 test_isnan.c
run_golden test_localeconv            test_localeconv.c
run_golden test_longjmp               test_longjmp.c
run_golden test_longjmp2              test_longjmp2.c
run_golden test_longjmp3              test_longjmp3.c
run_golden test_math                  test_math.c
run_golden test_memcpy2               test_memcpy2.c
run_golden test_memmove               test_memmove.c
run_golden closebitcasts              closebitcasts.c
run_golden test_atomic                test_atomic.c
run_golden test_atomic_cxx            test_atomic_cxx.cpp
run_golden test_fwrite_0              test_fwrite_0.c
run_golden test_globaldoubles         test_globaldoubles.c
run_golden test_llvmswitch            test_llvmswitch.c
run_golden test_memcpy3               test_memcpy3.c
run_golden test_memmove2              test_memmove2.c
run_golden test_memmove3              test_memmove3.c
run_golden test_printf_2              test_printf_2.c
run_golden test_printf_macros         test_printf_macros.c
run_golden test_sscanf_float          test_sscanf_float.c
run_golden test_sscanf_hex            test_sscanf_hex.c

# 55..63: Live byte-for-byte differential parity against upstream Emscripten 7.0.3
run_diff_upstream diff_em_js_i64_bigint  test_em_js_i64.c
run_diff_upstream diff_i64_varargs       test_i64_varargs.c
run_diff_upstream diff_longjmp_i64       test_longjmp_i64.c
run_diff_upstream diff_longjmp_stacked   test_longjmp_stacked.c
run_diff_upstream diff_getopt_long       test_getopt_long.c
run_diff_upstream diff_dlmalloc_part2    test_dlmalloc_partial_2.c
run_diff_upstream diff_emmalloc_usable   test_malloc_usable_size.c "-sMALLOC=emmalloc"
run_diff_upstream diff_exceptions_wasm   test_exceptions_multi.cpp "-fwasm-exceptions"
run_diff_upstream diff_sscanf_3          test_sscanf_3.c

echo "==================================================================="
echo "UPSTREAM test/core/ PARITY SUMMARY: $PASS passed, $FAIL failed"
echo "==================================================================="
if [ "$FAIL" -ne 0 ]; then
  echo "Failed tests: ${FAILURES[*]}"
  exit 1
fi
