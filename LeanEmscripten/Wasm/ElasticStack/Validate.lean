import LeanEmscripten.Wasm.Types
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

/--
Runtime translation validator verifying critical structural & Memory 0 isolation invariants
of `applyElasticStackPass` on the transformed module `out` (written purely so `Proofs/ElasticStack.lean`
proves soundness properties directly over this exact production function!).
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
      out.codes[orig.codes.size + j]!.instrs.all (instrOnlyTouchesSpillMem spillMemIdx))

end LeanEmscripten.Wasm
