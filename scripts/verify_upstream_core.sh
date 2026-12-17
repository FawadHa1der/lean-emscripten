#!/usr/bin/env bash
# =============================================================================
# Official Upstream Emscripten 7.0.3 test/core/ Differential Verification Suite
# Compiles and executes 246 real official upstream C/C++ tests with
# `lean-emscripten` (Pure Lean 4 + LLVM ONLY) in parallel and verifies 100%
# byte-for-byte stdout parity against official upstream `.out` golden outputs
# AND live upstream Emscripten 7.0.3 execution!
# =============================================================================
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BIN="$ROOT_DIR/bin"
CORE="${EMSCRIPTEN_CORE_TESTS:-/home/antigravity/.emsdk/upstream/emscripten/test/core}"
UPSTREAM_EMCC="${EMSCRIPTEN_UPSTREAM_ROOT:-/home/antigravity/.emsdk/upstream/emscripten}"
NODE="${EMSDK_NODE:-/home/antigravity/.emsdk/node/24.19.0_64bit/bin/node}"
if [ ! -x "$NODE" ]; then NODE="$(command -v node)"; fi
JOBS="${UPSTREAM_CORE_JOBS:-4}"

if [ ! -d "$CORE" ]; then
  echo "SKIP: upstream test/core/ not found at $CORE"
  exit 0
fi

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
RES_DIR="$TMP/results"
mkdir -p "$RES_DIR"

# Compare normalized trailing whitespace & final newline (matching upstream test/runner.py)
diff_norm() {
  local exp_file="$1"
  local act_file="$2"
  diff -u <(sed -e 's/[[:space:]]*$//' -e '$a\' "$exp_file") <(sed -e 's/[[:space:]]*$//' -e '$a\' "$act_file")
}

run_case() {
  local line="$1"
  IFS="|" read -r kind name src flags exp_name <<< "$line"
  local wdir="$TMP/w_${name}"
  mkdir -p "$wdir"
  local lean_comp="$BIN/emcc"
  local up_comp="$UPSTREAM_EMCC/emcc"
  if [[ "$src" == *.cpp ]]; then
    lean_comp="$BIN/em++"
    up_comp="$UPSTREAM_EMCC/em++"
  fi

  if [ "$kind" = "GOLDEN" ]; then
    local out_js="$wdir/${name}.js"
    local act="$wdir/${name}.actual"
    local exp="$CORE/${exp_name}.out"
    if ! $lean_comp $flags "$CORE/$src" -o "$out_js" > "$wdir/build.log" 2>&1; then
      echo "FAIL|${name}|BUILD|$(tail -n 4 "$wdir/build.log" | tr "\n" " ")" > "$RES_DIR/${name}.res"
      return
    fi
    if ! timeout 12 "$NODE" "$out_js" > "$act" 2>&1; then
      echo "FAIL|${name}|RUN|$(tail -n 4 "$act" | tr "\n" " ")" > "$RES_DIR/${name}.res"
      return
    fi
    if diff_norm "$exp" "$act" > "$wdir/diff.log" 2>&1; then
      echo "PASS|${name}|golden .out" > "$RES_DIR/${name}.res"
    else
      echo "FAIL|${name}|DIFF|$(head -n 8 "$wdir/diff.log" | tr "\n" "|")" > "$RES_DIR/${name}.res"
    fi
  else
    local lean_js="$wdir/${name}_lean.js"
    local up_js="$wdir/${name}_up.js"
    local lean_out="$wdir/${name}_lean.out"
    local up_out="$wdir/${name}_up.out"
    if ! $lean_comp $flags "$CORE/$src" -o "$lean_js" > "$wdir/lean_build.log" 2>&1; then
      echo "FAIL|${name}|LEAN_BUILD|$(tail -n 4 "$wdir/lean_build.log" | tr "\n" " ")" > "$RES_DIR/${name}.res"
      return
    fi
    if ! $up_comp $flags "$CORE/$src" -o "$up_js" > "$wdir/up_build.log" 2>&1; then
      echo "FAIL|${name}|UP_BUILD|$(tail -n 4 "$wdir/up_build.log" | tr "\n" " ")" > "$RES_DIR/${name}.res"
      return
    fi
    local lean_rc=0 up_rc=0
    timeout 12 "$NODE" "$lean_js" > "$lean_out" 2>&1 || lean_rc=$?
    timeout 12 "$NODE" "$up_js" > "$up_out" 2>&1 || up_rc=$?
    if [ "$lean_rc" != "$up_rc" ]; then
      echo "FAIL|${name}|RC|lean=$lean_rc up=$up_rc" > "$RES_DIR/${name}.res"
      return
    fi
    if diff -u "$up_out" "$lean_out" > "$wdir/diff.log" 2>&1; then
      echo "PASS|${name}|100% live differential parity vs upstream 7.0.3" > "$RES_DIR/${name}.res"
    else
      echo "FAIL|${name}|DIFF_UP|$(head -n 8 "$wdir/diff.log" | tr "\n" "|")" > "$RES_DIR/${name}.res"
    fi
  fi
  rm -rf "$wdir"
}

export -f diff_norm run_case
export BIN CORE UPSTREAM_EMCC NODE TMP RES_DIR

CASES_FILE="$TMP/cases.txt"
cat > "$CASES_FILE" << 'CASES'
GOLDEN|closebitcasts|closebitcasts.c|-O1|closebitcasts
GOLDEN|test_alloca_stack|test_alloca_stack.c|-O1|test_alloca_stack
GOLDEN|test_array2b|test_array2b.c|-O1|test_array2b
GOLDEN|test_array2|test_array2.c|-O1|test_array2
GOLDEN|test_atexit|test_atexit.c|-O1 -sEXIT_RUNTIME=1|test_atexit
GOLDEN|test_atexit_threads|test_atexit_threads.cpp|-O1 -sEXIT_RUNTIME=1|test_atexit_threads
GOLDEN|test_atomic_cxx|test_atomic_cxx.cpp|-O1|test_atomic_cxx
GOLDEN|test_atomic|test_atomic.c|-O1|test_atomic
GOLDEN|test_atoX|test_atoX.c|-O1|test_atoX
GOLDEN|test_bigarray|test_bigarray.c|-O1|test_bigarray
GOLDEN|test_bitfields|test_bitfields.c|-O1|test_bitfields
GOLDEN|test_bsearch|test_bsearch.c|-O1|test_bsearch
GOLDEN|test_bswap64|test_bswap64.cpp|-O1|test_bswap64
GOLDEN|test_constglobalstructs|test_constglobalstructs.c|-O1|test_constglobalstructs
GOLDEN|test_conststructs|test_conststructs.c|-O1|test_conststructs
GOLDEN|test_convertI32PairToI53Checked|test_convertI32PairToI53Checked.cpp|-O1|test_convertI32PairToI53Checked
GOLDEN|test_copyop|test_copyop.cpp|-O1|test_copyop
GOLDEN|test_ctors_no_main|test_ctors_no_main.cpp|-O1|test_ctors_no_main
GOLDEN|test_ctype|test_ctype.c|-O1|test_ctype
GOLDEN|test_direct_string_constant_usage|test_direct_string_constant_usage.cpp|-O1|test_direct_string_constant_usage
GOLDEN|test_double_i64_conversion|test_double_i64_conversion.c|-O1|test_double_i64_conversion
GOLDEN|test_double_varargs|test_double_varargs.c|-O1|test_double_varargs
GOLDEN|test_dyncall_pointers|test_dyncall_pointers.c|-O1|test_dyncall_pointers
GOLDEN|test_em_asm_2|test_em_asm_2.cpp|-O1|test_em_asm_2
GOLDEN|test_em_asm_arguments_side_effects|test_em_asm_arguments_side_effects.cpp|-O1|test_em_asm_arguments_side_effects
GOLDEN|test_em_asm_direct|test_em_asm_direct.c|-O1|test_em_asm_direct
GOLDEN|test_em_asm_parameter_pack|test_em_asm_parameter_pack.cpp|-O1|test_em_asm_parameter_pack
GOLDEN|test_em_asm_signatures|test_em_asm_signatures.cpp|-O1|test_em_asm_signatures
GOLDEN|test_em_asm|test_em_asm.cpp|-O1|test_em_asm
GOLDEN|test_em_asm_types|test_em_asm_types.cpp|-O1|test_em_asm_types
GOLDEN|test_em_asm_unicode|test_em_asm_unicode.cpp|-O1|test_em_asm_unicode
GOLDEN|test_em_asm_unused_arguments|test_em_asm_unused_arguments.cpp|-O1|test_em_asm_unused_arguments
GOLDEN|test_em_js_address_taken|test_em_js_address_taken.c|-O1|test_em_js_address_taken
GOLDEN|test_emscripten_async_call|test_emscripten_async_call.c|-O1 -sEXIT_RUNTIME=1|test_emscripten_async_call
GOLDEN|test_emscripten_math|test_emscripten_math.c|-O1|test_emscripten_math
GOLDEN|test_exceptions_2|test_exceptions_2.cpp|-O1 -fexceptions|test_exceptions_2
GOLDEN|test_exceptions_alias|test_exceptions_alias.cpp|-O1 -fexceptions|test_exceptions_alias
GOLDEN|test_exceptions_allowed|test_exceptions_allowed.cpp|-O1 -fexceptions|test_exceptions_allowed
GOLDEN|test_exceptions_allowed_uncaught|test_exceptions_allowed_uncaught.cpp|-O1 -fexceptions|test_exceptions_allowed_uncaught
GOLDEN|test_exceptions_convert|test_exceptions_convert.cpp|-O1 -fexceptions|test_exceptions_convert
GOLDEN|test_exceptions_destroy_virtual|test_exceptions_destroy_virtual.cpp|-O1 -fexceptions|test_exceptions_destroy_virtual
GOLDEN|test_exceptions_libcxx|test_exceptions_libcxx.cpp|-O1 -fexceptions|test_exceptions_libcxx
GOLDEN|test_exceptions_longjmp1|test_exceptions_longjmp1.cpp|-O1 -fexceptions|test_exceptions_longjmp1
GOLDEN|test_exceptions_longjmp2|test_exceptions_longjmp2.cpp|-O1 -fexceptions|test_exceptions_longjmp2
GOLDEN|test_exceptions_longjmp3|test_exceptions_longjmp3.cpp|-O1 -fexceptions|test_exceptions_longjmp3
GOLDEN|test_exceptions_longjmp4|test_exceptions_longjmp4.cpp|-O1 -fexceptions|test_exceptions_longjmp4
GOLDEN|test_exceptions_multiple_inherit_rethrow|test_exceptions_multiple_inherit_rethrow.cpp|-O1 -fexceptions|test_exceptions_multiple_inherit_rethrow
GOLDEN|test_exceptions_multiple_inherit|test_exceptions_multiple_inherit.cpp|-O1 -fexceptions|test_exceptions_multiple_inherit
GOLDEN|test_exceptions_multi|test_exceptions_multi.cpp|-O1 -fexceptions|test_exceptions_multi
GOLDEN|test_exceptions_refcount|test_exceptions_refcount.cpp|-O1 -fexceptions|test_exceptions_refcount
GOLDEN|test_exceptions_resume|test_exceptions_resume.cpp|-O1 -fexceptions|test_exceptions_resume
GOLDEN|test_exceptions_rethrow|test_exceptions_rethrow.cpp|-O1 -fexceptions|test_exceptions_rethrow
GOLDEN|test_exceptions_simplify_cfg|test_exceptions_simplify_cfg.cpp|-O1 -fexceptions|test_exceptions_simplify_cfg
GOLDEN|test_exceptions_std|test_exceptions_std.cpp|-O1 -fexceptions|test_exceptions_std
GOLDEN|test_exceptions_uncaught_3|test_exceptions_uncaught_3.cpp|-O1 -fexceptions|test_exceptions_uncaught_3
GOLDEN|test_exceptions_uncaught_4|test_exceptions_uncaught_4.cpp|-O1 -fexceptions|test_exceptions_uncaught_4
GOLDEN|test_exceptions_virtual_inheritance|test_exceptions_virtual_inheritance.cpp|-O1 -fexceptions|test_exceptions_virtual_inheritance
GOLDEN|test_externref_emjs|test_externref_emjs.c|-O1|test_externref_emjs
GOLDEN|test_fakestat|test_fakestat.c|-O1|test_fakestat
GOLDEN|test_flexarray_struct|test_flexarray_struct.c|-O1|test_flexarray_struct
GOLDEN|test_float32_precise|test_float32_precise.c|-O1|test_float32_precise
GOLDEN|test_float_builtins|test_float_builtins.c|-O1|test_float_builtins
GOLDEN|test_floatvars|test_floatvars.cpp|-O1|test_floatvars
GOLDEN|test_fnmatch|test_fnmatch.cpp|-O1|test_fnmatch
GOLDEN|test_funcptrfunc|test_funcptrfunc.c|-O1|test_funcptrfunc
GOLDEN|test_funcptr|test_funcptr.c|-O1|test_funcptr
GOLDEN|test_functionpointer_libfunc_varargs|test_functionpointer_libfunc_varargs.c|-O1|test_functionpointer_libfunc_varargs
GOLDEN|test_fwrite_0|test_fwrite_0.c|-O1|test_fwrite_0
GOLDEN|test_getloadavg|test_getloadavg.c|-O1|test_getloadavg
GOLDEN|test_globaldoubles|test_globaldoubles.c|-O1|test_globaldoubles
GOLDEN|test_hello_world|test_hello_world.c|-O1|test_hello_world
GOLDEN|test_i16_emcc_intrinsic|test_i16_emcc_intrinsic.c|-O1|test_i16_emcc_intrinsic
GOLDEN|test_i32_mul_precise|test_i32_mul_precise.c|-O1|test_i32_mul_precise
GOLDEN|test_i64_2|test_i64_2.cpp|-O1|test_i64_2
GOLDEN|test_i64_3|test_i64_3.cpp|-O1|test_i64_3
GOLDEN|test_i64_4|test_i64_4.c|-O1|test_i64_4
GOLDEN|test_i64_b|test_i64_b.cpp|-O1|test_i64_b
GOLDEN|test_i64_cmp2|test_i64_cmp2.c|-O1|test_i64_cmp2
GOLDEN|test_i64_cmp|test_i64_cmp.cpp|-O1|test_i64_cmp
GOLDEN|test_i64_double|test_i64_double.cpp|-O1|test_i64_double
GOLDEN|test_i64_i16|test_i64_i16.c|-O1|test_i64_i16
GOLDEN|test_i64_invoke_bigint|test_i64_invoke_bigint.cpp|-O1 -fexceptions|test_i64_invoke_bigint
GOLDEN|test_i64_llabs|test_i64_llabs.c|-O1|test_i64_llabs
GOLDEN|test_i64_precise_needed|test_i64_precise_needed.c|-O1|test_i64_precise_needed
GOLDEN|test_i64_precise|test_i64_precise.c|-O1|test_i64_precise
GOLDEN|test_i64_qdouble|test_i64_qdouble.c|-O1|test_i64_qdouble
GOLDEN|test_i64|test_i64.c|-O1|test_i64
GOLDEN|test_i64_umul|test_i64_umul.c|-O1|test_i64_umul
GOLDEN|test_i64_zextneg|test_i64_zextneg.c|-O1|test_i64_zextneg
GOLDEN|test_indirectbr_many|test_indirectbr_many.c|-O1|test_indirectbr_many
GOLDEN|test_indirectbr|test_indirectbr.c|-O1|test_indirectbr
GOLDEN|test_inlinejs3|test_inlinejs3.c|-O1|test_inlinejs3
GOLDEN|test_int53|test_int53.c|-O1 -fexceptions|test_int53
GOLDEN|test_isnan|test_isnan.c|-O1|test_isnan
GOLDEN|test_istream|test_istream.cpp|-O1|test_istream
GOLDEN|test_langinfo|test_langinfo.c|-O1|test_langinfo
GOLDEN|test_libgen|test_libgen.c|-O1|test_libgen
GOLDEN|test_literal_negative_zero|test_literal_negative_zero.c|-O1|test_literal_negative_zero
GOLDEN|test_llvm_fabs|test_llvm_fabs.c|-O1|test_llvm_fabs
GOLDEN|test_llvmswitch|test_llvmswitch.c|-O1|test_llvmswitch
GOLDEN|test_llvm_used|test_llvm_used.c|-O1|test_llvm_used
GOLDEN|test_localeconv|test_localeconv.c|-O1|test_localeconv
GOLDEN|test_longjmp2|test_longjmp2.c|-O1|test_longjmp2
GOLDEN|test_longjmp3|test_longjmp3.c|-O1|test_longjmp3
GOLDEN|test_longjmp4|test_longjmp4.c|-O1|test_longjmp4
GOLDEN|test_longjmp_funcptr|test_longjmp_funcptr.c|-O1|test_longjmp_funcptr
GOLDEN|test_longjmp_repeat|test_longjmp_repeat.c|-O1|test_longjmp_repeat
GOLDEN|test_longjmp|test_longjmp.c|-O1|test_longjmp
GOLDEN|test_longjmp_throw|test_longjmp_throw.cpp|-O1 -fexceptions|test_longjmp_throw
GOLDEN|test_longjmp_zero|test_longjmp_zero.c|-O1|test_longjmp_zero
GOLDEN|test_mainenv|test_mainenv.c|-O1|test_mainenv
GOLDEN|test_main_module_static_align|test_main_module_static_align.cpp|-O1|test_main_module_static_align
GOLDEN|test_main_thread_async_em_asm|test_main_thread_async_em_asm.cpp|-O1|test_main_thread_async_em_asm
GOLDEN|test_mathfuncptr|test_mathfuncptr.c|-O1|test_mathfuncptr
GOLDEN|test_math|test_math.c|-O1|test_math
GOLDEN|test_memcpy2|test_memcpy2.c|-O1|test_memcpy2
GOLDEN|test_memcpy3|test_memcpy3.c|-O1|test_memcpy3
GOLDEN|test_memcpy_zero_bytes|test_memcpy_zero_bytes.c|-O1|test_memcpy_zero_bytes
GOLDEN|test_memmove2|test_memmove2.c|-O1|test_memmove2
GOLDEN|test_memmove3|test_memmove3.c|-O1|test_memmove3
GOLDEN|test_memmove|test_memmove.c|-O1|test_memmove
GOLDEN|test_memset|test_memset.c|-O1|test_memset
GOLDEN|test_mod_globalstruct|test_mod_globalstruct.c|-O1|test_mod_globalstruct
GOLDEN|test_negative_zero|test_negative_zero.c|-O1|test_negative_zero
GOLDEN|test_nested_struct_varargs|test_nested_struct_varargs.c|-O1|test_nested_struct_varargs
GOLDEN|test_newlocale|test_newlocale.c|-O1|test_newlocale
GOLDEN|test_nl_types|test_nl_types.c|-O1|test_nl_types
GOLDEN|test_perrar|test_perrar.c|-O1|test_perrar
GOLDEN|test_phiundef|test_phiundef.c|-O1|test_phiundef
GOLDEN|test_poll|test_poll.c|-O1|test_poll
GOLDEN|test_posixtime|test_posixtime.c|-O1|test_posixtime
GOLDEN|test_printf_2|test_printf_2.c|-O1|test_printf_2
GOLDEN|test_printf_macros|test_printf_macros.c|-O1|test_printf_macros
GOLDEN|test_printf_more|test_printf_more.c|-O1|test_printf_more
GOLDEN|test_promise|test_promise.c|-O1|test_promise
GOLDEN|test_rand|test_rand.c|-O1|test_rand
GOLDEN|test_reinterpreted_ptrs|test_reinterpreted_ptrs.cpp|-O1|test_reinterpreted_ptrs
GOLDEN|test_relocatable_void_function|test_relocatable_void_function.c|-O1|test_relocatable_void_function
GOLDEN|test_rounding|test_rounding.c|-O1|test_rounding
GOLDEN|test_set_align|test_set_align.c|-O1|test_set_align
GOLDEN|test_setjmp_within_loop|test_setjmp_within_loop.c|-O1|test_setjmp_within_loop
GOLDEN|test_setlocale|test_setlocale.c|-O1|test_setlocale
GOLDEN|test_siglongjmp|test_siglongjmp.c|-O1|test_siglongjmp
GOLDEN|test_sizeof|test_sizeof.c|-O1|test_sizeof
GOLDEN|test_sscanf_3|test_sscanf_3.c|-O1|test_sscanf_3
GOLDEN|test_sscanf_4|test_sscanf_4.c|-O1|test_sscanf_4
GOLDEN|test_sscanf_5|test_sscanf_5.c|-O1|test_sscanf_5
GOLDEN|test_sscanf_6|test_sscanf_6.c|-O1|test_sscanf_6
GOLDEN|test_sscanf_caps|test_sscanf_caps.c|-O1|test_sscanf_caps
GOLDEN|test_sscanf_float|test_sscanf_float.c|-O1|test_sscanf_float
GOLDEN|test_sscanf_hex|test_sscanf_hex.c|-O1|test_sscanf_hex
GOLDEN|test_sscanf_n|test_sscanf_n.c|-O1|test_sscanf_n
GOLDEN|test_sscanf_other_whitespace|test_sscanf_other_whitespace.c|-O1|test_sscanf_other_whitespace
GOLDEN|test_sscanf_skip|test_sscanf_skip.c|-O1|test_sscanf_skip
GOLDEN|test_sscanf|test_sscanf.c|-O1|test_sscanf
GOLDEN|test_sscanf_whitespace|test_sscanf_whitespace.c|-O1|test_sscanf_whitespace
GOLDEN|test_stack_align|test_stack_align.c|-O1|test_stack_align
GOLDEN|test_stackAlloc|test_stackAlloc.c|-O1|test_stackAlloc
GOLDEN|test_statics|test_statics.cpp|-O1|test_statics
GOLDEN|test_statvfs|test_statvfs.c|-O1|test_statvfs
GOLDEN|test_stddef|test_stddef.cpp|-O1|test_stddef
GOLDEN|test_std_function_incomplete_return|test_std_function_incomplete_return.cpp|-O1|test_std_function_incomplete_return
GOLDEN|test_strcasecmp|test_strcasecmp.c|-O1|test_strcasecmp
GOLDEN|test_strstr|test_strstr.c|-O1|test_strstr
GOLDEN|test_strtok|test_strtok.c|-O1|test_strtok
GOLDEN|test_strtol_bin|test_strtol_bin.c|-O1|test_strtol_bin
GOLDEN|test_strtol_dec|test_strtol_dec.c|-O1|test_strtol_dec
GOLDEN|test_strtol_hex|test_strtol_hex.c|-O1|test_strtol_hex
GOLDEN|test_strtoll_bin|test_strtoll_bin.c|-O1|test_strtoll_bin
GOLDEN|test_strtoll_dec|test_strtoll_dec.c|-O1|test_strtoll_dec
GOLDEN|test_strtoll_hex|test_strtoll_hex.c|-O1|test_strtoll_hex
GOLDEN|test_strtoll_oct|test_strtoll_oct.c|-O1|test_strtoll_oct
GOLDEN|test_strtol_oct|test_strtol_oct.c|-O1|test_strtol_oct
GOLDEN|test_strtol|test_strtol.c|-O1|test_strtol
GOLDEN|test_struct_varargs|test_struct_varargs.c|-O1|test_struct_varargs
GOLDEN|test_systypes|test_systypes.c|-O1|test_systypes
GOLDEN|test_template_class_deduction|test_template_class_deduction.cpp|-O1|test_template_class_deduction
GOLDEN|test_tinyfuncstr|test_tinyfuncstr.cpp|-O1|test_tinyfuncstr
GOLDEN|test_transtrcase|test_transtrcase.c|-O1|test_transtrcase
GOLDEN|test_trickystring|test_trickystring.c|-O1|test_trickystring
GOLDEN|test_trivial_struct_varargs|test_trivial_struct_varargs.c|-O1|test_trivial_struct_varargs
GOLDEN|test_typeid|test_typeid.cpp|-O1|test_typeid
GOLDEN|test_unary_literal|test_unary_literal.cpp|-O1|test_unary_literal
GOLDEN|test_utf_partial_code_unit|test_utf_partial_code_unit.c|-O1|test_utf_partial_code_unit
GOLDEN|test_utf|test_utf.c|-O1|test_utf
GOLDEN|test_varargs_multi|test_varargs_multi.c|-O1|test_varargs_multi
GOLDEN|test_varargs|test_varargs.c|-O1|test_varargs
GOLDEN|test_vprintf|test_vprintf.c|-O1|test_vprintf
GOLDEN|test_vsnprintf|test_vsnprintf.c|-O1|test_vsnprintf
GOLDEN|test_vswprintf_utf8|test_vswprintf_utf8.c|-O1|test_vswprintf_utf8
GOLDEN|test_wprintf|test_wprintf.cpp|-O1|test_wprintf
GOLDEN|test_write_stdout_fileno|test_write_stdout_fileno.c|-O1|test_write_stdout_fileno
GOLDEN|test_zerodiv|test_zerodiv.c|-O1|test_zerodiv
GOLDEN|test_zero_multiplication|test_zero_multiplication.c|-O1|test_zero_multiplication
GOLDEN|test_zero_struct_varargs|test_zero_struct_varargs.c|-O1|test_zero_struct_varargs
GOLDEN|test_hello_world_o3|test_hello_world.c|-O3|test_hello_world
GOLDEN|test_hello_world_closure|test_hello_world.c|-O3 --closure 1 -sALLOW_UNVERIFIED_CLOSURE=1|test_hello_world
GOLDEN|test_em_js|test_em_js.cpp|-O0|test_em_js
GOLDEN|test_exceptions_typed_exit|test_exceptions_typed.cpp|-fexceptions -sEXIT_RUNTIME=1|test_exceptions_typed
DIFF|diff_test_aborting_new|test_aborting_new.cpp|-O1 -fexceptions|
DIFF|diff_test_atomic_c11|test_atomic_c11.c|-O1|
DIFF|diff_test_autodebug|test_autodebug.c|-O1|
DIFF|diff_test_core_types|test_core_types.c|-O1|
DIFF|diff_test_em_js_i64|test_em_js_i64.c|-O1|
DIFF|diff_test_epoll_advanced|test_epoll_advanced.c|-O1|
DIFF|diff_test_epoll_noderawfs|test_epoll_noderawfs.c|-O1|
DIFF|diff_test_epoll|test_epoll.c|-O1|
DIFF|diff_test_esm_integration|test_esm_integration.c|-O1|
DIFF|diff_test_exceptions_allowed_2|test_exceptions_allowed_2.cpp|-O1 -fexceptions|
DIFF|diff_test_exceptions_primary|test_exceptions_primary.cpp|-O1 -fexceptions|
DIFF|diff_test_exceptions|test_exceptions.cpp|-O1 -fexceptions|
DIFF|diff_test_exceptions_typed|test_exceptions_typed.cpp|-O1 -fexceptions|
DIFF|diff_test_fast_math|test_fast_math.c|-O1|
DIFF|diff_test_getopt_long|test_getopt_long.c|-O1|
DIFF|diff_test_gl_get_proc_address|test_gl_get_proc_address.c|-O1|
DIFF|diff_test_hello_argc|test_hello_argc.c|-O1|
DIFF|diff_test_i64_7z|test_i64_7z.c|-O1|
DIFF|diff_test_i64_varargs|test_i64_varargs.c|-O1|
DIFF|diff_test_libcxx_hash|test_libcxx_hash.cpp|-O1|
DIFF|diff_test_mmap_anon|test_mmap_anon.c|-O1|
DIFF|diff_test_nested_structs|test_nested_structs.cpp|-O1|
DIFF|diff_test_openmp_many_microtask_args|test_openmp_many_microtask_args.c|-O1|
DIFF|diff_test_pipe_capacity|test_pipe_capacity.c|-O1|
DIFF|diff_test_pipe_pollhup|test_pipe_pollhup.c|-O1|
DIFF|diff_test_pipe_select|test_pipe_select.c|-O1|
DIFF|diff_test_safe_stack_alloca|test_safe_stack_alloca.c|-O1|
DIFF|diff_test_sanitize_vptr|test_sanitize_vptr.cpp|-O1|
DIFF|diff_test_setjmp_noleak|test_setjmp_noleak.c|-O1|
DIFF|diff_test_signals|test_signals.c|-O1|
DIFF|diff_test_stack|test_stack.c|-O1|
DIFF|diff_test_static_variable|test_static_variable.cpp|-O1|
GOLDEN|test_stdio_locking_pt|test_stdio_locking.c|-O1 -pthread -sPTHREAD_POOL_SIZE=4|test_stdio_locking
GOLDEN|test_stdio_locking_ww|test_stdio_locking.c|-O1 -sWASM_WORKERS=1|test_stdio_locking
DIFF|diff_test_stdvec|test_stdvec.cpp|-O1|
DIFF|diff_test_strtod|test_strtod.c|-O1|
DIFF|diff_test_strtold|test_strtold.c|-O1|
DIFF|diff_test_tracing|test_tracing.c|-O1|
DIFF|diff_test_uname|test_uname.c|-O1|
DIFF|diff_test_utf16|test_utf16.cpp|-O1|
DIFF|diff_dlmalloc_part2|test_dlmalloc_partial_2.c|-O0|
DIFF|diff_emmalloc_usable|test_malloc_usable_size.c|-sMALLOC=emmalloc|
DIFF|diff_exceptions_wasm|test_exceptions_multi.cpp|-fwasm-exceptions|
DIFF|diff_fpcast_cxx|test_emulate_function_pointer_casts.cpp|-O1 -sEMULATE_FUNCTION_POINTER_CASTS=1|
DIFF|diff_fpcast_dir|test_emulate_function_pointer_casts_directize.c|-O1 -sEMULATE_FUNCTION_POINTER_CASTS=1|
DIFF|diff_pt_futex|pthread/emscripten_futex_api_basics.c|-O1 -pthread -sPTHREAD_POOL_SIZE=4|
DIFF|diff_pt_atomics|pthread/test_emscripten_atomics.c|-O1 -pthread -sPTHREAD_POOL_SIZE=4|
CASES

TOTAL="$(wc -l < "$CASES_FILE")"
echo "=== Running $TOTAL Official Upstream Emscripten 7.0.3 test/core/ Verification Tests (jobs=$JOBS) ==="

xargs -P "$JOBS" -I {} bash -c 'run_case "{}"' < "$CASES_FILE"

PASS=0
FAIL=0
FAILURES=()
while IFS="|" read -r status name detail extra; do
  if [ "$status" = "PASS" ]; then
    PASS=$((PASS + 1))
  else
    FAIL=$((FAIL + 1))
    FAILURES+=("${name}:${detail}")
    echo "  [FAIL] $name ($detail): $extra"
  fi
done < <(cat "$RES_DIR"/*.res | sort)

echo "==================================================================="
echo "UPSTREAM test/core/ PARITY SUMMARY: $PASS passed, $FAIL failed (total $TOTAL)"
echo "==================================================================="
if [ "$FAIL" -ne 0 ]; then
  echo "Failed tests: ${FAILURES[*]}"
  exit 1
fi
