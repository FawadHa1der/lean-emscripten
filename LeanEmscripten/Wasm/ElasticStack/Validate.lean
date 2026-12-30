import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Spec.Validate
import LeanEmscripten.Wasm.ElasticStack.Target

namespace LeanEmscripten.Wasm

/-!
# Elastic Linear Stack — Pure Translation Validator
(`LeanEmscripten.Wasm.ElasticStack.Validate`)

Mechanically checks every Elastic Stack transformation before module emission:
1. Imports, data segments, original memories, original tables, and export names/kinds are preserved.
2. Appended spill memory is private, non-shared, 32-bit, 0-initial-page (`initial = 0`).
3. Appended ref spill tables are private, 32-bit, 0-initial-entry (`initial = 0`).
4. `out.funcTypes.size == out.codes.size` and every function export index is strictly in bounds.
5. SCC boundary completeness: no uninstrumented original function directly calls an unwrapped target.
6. Hardware/spec-enforced Memory 0 isolation: every instruction in every generated runtime/trampoline/wrapper
   function only touches `spillMemIdx` (never Memory 0).
7. Direct Wasm 3.0 bytecode & type validation (`Spec.validateFuncBody`, `#59`): every instrumented target
   body (`ci ∈ targetSet`) and every appended helper/trampoline/wrapper body (`ci ≥ orig.codes.size`)
   passes full stack/control/type validation against `Spec.buildValidationCtx out`!
-/

/-- Pure helper checking whether a generated helper instruction obeys Memory 0 isolation. -/
def instrOnlyTouchesSpillMem (spillMemIdx : Nat) : Instr → Bool
  | .memOp _ ma | .simdMem _ ma | .simdMemLane _ ma _ | .atomicMem _ ma =>
    ma.memIdx == some spillMemIdx
  | .memorySize mi | .memoryGrow mi | .memoryFill mi =>
    mi == spillMemIdx
  | .memoryCopy d s =>
    d == spillMemIdx && s == spillMemIdx
  | .memoryInit _ mi =>
    mi == spillMemIdx
  | _ => true

/-- Pure helper checking structural invariants of `validateElasticModule` (directly proved in `Proofs/ElasticStack.lean`). -/
def validateElasticStructural (orig out : WasmModule) : Bool :=
  (out.imports == orig.imports) &&
  decide (out.datas.size = orig.datas.size) &&
  (Nat.all orig.datas.size fun i _ =>
    out.datas[i]!.flags == orig.datas[i]!.flags &&
    out.datas[i]!.memIdx == orig.datas[i]!.memIdx &&
    out.datas[i]!.data == orig.datas[i]!.data) &&
  decide (out.memories.size = orig.memories.size + 1) &&
  (Nat.all orig.memories.size fun i _ => out.memories[i]! == orig.memories[i]!) &&
  (let spillLim := out.memories[orig.memories.size]!
   spillLim.initial == 0 && !spillLim.isShared && !spillLim.is64) &&
  decide (orig.tables.size ≤ out.tables.size) &&
  (Nat.all orig.tables.size fun i _ => out.tables[i]! == orig.tables[i]!) &&
  (Nat.all (out.tables.size - orig.tables.size) fun j _ =>
    let tt := out.tables[orig.tables.size + j]!
    tt.limits.initial == 0 && !tt.limits.is64) &&
  decide (out.funcTypes.size = out.codes.size) &&
  decide (out.exports.size = orig.exports.size) &&
  (Nat.all orig.exports.size fun i _ =>
    let e0 := orig.exports[i]!
    let e1 := out.exports[i]!
    e0.name == e1.name && e0.kind == e1.kind &&
    (e0.kind == .func || e0.index == e1.index) &&
    (e0.kind != .func ||
      (decide (e1.index < out.numImportedFuncs + out.codes.size) &&
       orig.getFunctionType? e0.index == out.getFunctionType? e1.index)))

/-- Validate a single defined function body `ci` in `out` with the certified Wasm 3.0 type checker (`Spec.validateFuncBody`). -/
def validateElasticBodyAt (out : WasmModule) (ctx : Spec.ModuleValidationCtx) (ci : Nat) : Bool :=
  match out.funcTypes[ci]?, out.codes[ci]? with
  | some tidx, some body =>
    match out.types[tidx]? with
    | some ft => (Spec.validateFuncBody ctx ft body).isOk
    | none => false
  | _, _ => false

/--
Pure Wasm 3.0 bytecode & type validation over every instrumented target function (`ci ∈ targetSet`)
and every appended Elastic Stack runtime/trampoline/wrapper/helper function (`ci ≥ orig.codes.size`).
Closes the bytecode validation gap (`#59`) directly inside `validateElasticModule` with zero `!` panics.
-/
def validateElasticBodies (orig out : WasmModule) (targetSet : Std.HashSet Nat) : Bool :=
  let ctx := Spec.buildValidationCtx out
  let nImp := orig.numImportedFuncs
  Nat.all out.codes.size fun ci _ =>
    if ci < orig.codes.size && !targetSet.contains (nImp + ci) then true
    else validateElasticBodyAt out ctx ci

/--
Runtime translation validator verifying critical structural, Memory 0 isolation, AND direct Wasm 3.0
bytecode type-safety invariants of `applyElasticStackPass` on the transformed module `out`
(written purely so `Proofs/ElasticStack.lean` proves soundness directly over this exact production function!).
-/
def validateElasticModule (orig out : WasmModule) (targetSet : Std.HashSet Nat) (spillMemIdx : Nat) : Bool :=
  if targetSet.isEmpty then
    decide (out.codes.size = orig.codes.size) && decide (out.exports.size = orig.exports.size)
  else
    validateElasticStructural orig out &&
    -- 4. SCC boundary completeness: no uninstrumented original function directly calls an unwrapped target
    (let nImp := orig.numImportedFuncs
     Nat.all orig.codes.size fun ci _ =>
       let fIdx := nImp + ci
       targetSet.contains fIdx ||
       (out.codes[ci]!.instrs.all fun ins =>
         match ins with
         | .call g | .returnCall g => !targetSet.contains g
         | _ => true)) &&
    -- 5. Memory 0 isolation: generated runtime/trampoline/wrapper functions ONLY access `spillMemIdx`
    (Nat.all (out.codes.size - orig.codes.size) fun j _ =>
      out.codes[orig.codes.size + j]!.instrs.all (instrOnlyTouchesSpillMem spillMemIdx)) &&
    -- 6. Direct Wasm 3.0 bytecode & type validation of all instrumented targets + generated helpers (#59)
    validateElasticBodies orig out targetSet

end LeanEmscripten.Wasm
