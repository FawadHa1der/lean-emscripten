import Std.Data.HashMap
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Metadata
import LeanEmscripten.Wasm.Spec.Semantics

namespace LeanEmscripten.Wasm

/-!
# Full Control-Flow Pure Lean `wasm-ctor-eval` Replacement (`LeanEmscripten.Wasm.CtorEval`)

Concrete WebAssembly interpreter for evaluating pure global constructors (`__wasm_call_ctors`)
at compile time, baking written linear memory bytes into active data segments and updated
global initializers, and emptying successfully evaluated constructors.

Supports full structured control flow (`block`, `loop`, `if`/`else`/`end`, `br`, `br_if`,
`br_table`, `select`, `return`, `call`, `call_indirect`), full `i32`/`i64` ALU/comparisons/shifts/
conversions, `f32`/`f64` bitcasts & loads/stores, all load/store widths, `memory.copy`,
`memory.fill`, and `memory.size`, with strict step & recursion limits and safe bail-out
on any external import or unsupported instruction.
-/

/-- Embind function or method signature extracted by Pure Lean Wasm ctor execution. -/
structure EmbindFuncDecl where
  name       : String
  retTypeId  : Nat
  argTypeIds : Array Nat
  isAsync    : Bool := false
  deriving Inhabited

/-- Embind class property extracted by Pure Lean Wasm ctor execution. -/
structure EmbindPropDecl where
  name      : String
  typeId    : Nat
  isReadOnly : Bool := false
  deriving Inhabited

/-- Embind C++ class declaration extracted by Pure Lean Wasm ctor execution. -/
structure EmbindClassDecl where
  typeId       : Nat
  name         : String
  baseTypeId   : Nat := 0
  constructors : Array (Array Nat) := #[]
  properties   : Array EmbindPropDecl := #[]
  methods      : Array EmbindFuncDecl := #[]
  classMethods : Array EmbindFuncDecl := #[]
  deriving Inhabited

/-- Embind C++ enum declaration extracted by Pure Lean Wasm ctor execution. -/
structure EmbindEnumDecl where
  typeId : Nat
  name   : String
  values : Array (String × Int) := #[]
  deriving Inhabited

/-- Embind C++ value_object declaration extracted by Pure Lean Wasm ctor execution. -/
structure EmbindValueObjectDecl where
  typeId : Nat
  name   : String
  fields : Array (String × Nat) := #[]
  deriving Inhabited

/-- Embind C++ value_array declaration extracted by Pure Lean Wasm ctor execution. -/
structure EmbindValueArrayDecl where
  typeId : Nat
  name     : String
  elemTypes : Array Nat := #[]
  deriving Inhabited

/-- Complete Pure Lean Embind reflection result for `--emit-tsd` (zero Node.js!). -/
structure EmbindTsdInfo where
  typeNames    : Std.HashMap Nat String := {}
  functions    : Array EmbindFuncDecl := #[]
  classes      : Array EmbindClassDecl := #[]
  enums        : Array EmbindEnumDecl := #[]
  valueObjects : Array EmbindValueObjectDecl := #[]
  valueArrays  : Array EmbindValueArrayDecl := #[]
  constants    : Array (String × Nat) := #[]
  deriving Inhabited

def EmbindTsdInfo.isEmpty (info : EmbindTsdInfo) : Bool :=
  info.functions.isEmpty && info.classes.isEmpty && info.enums.isEmpty &&
  info.valueObjects.isEmpty && info.valueArrays.isEmpty && info.constants.isEmpty

private inductive EvalVal where
  | i32     (v : UInt32)
  | i64     (v : UInt64)
  | f32     (bits : UInt32)
  | f64     (bits : UInt64)
  | v128    (lo hi : UInt64)
  | refNull (ht : Int)
  | refFunc (funcIdx : Nat)
  deriving BEq, Inhabited

private def EvalVal.ofWasmVal : Spec.WasmVal → Option EvalVal
  | .i32 v      => some (.i32 v)
  | .i64 v      => some (.i64 v)
  | .f32 b      => some (.f32 b)
  | .f64 b      => some (.f64 b)
  | .v128 lo hi => some (.v128 lo hi)
  | .refNull ht => some (.refNull ht)
  | .refFunc fi => some (.refFunc fi)
  | _           => none

private def EvalVal.toWasmVal : EvalVal → Spec.WasmVal
  | .i32 v      => .i32 v
  | .i64 v      => .i64 v
  | .f32 b      => .f32 b
  | .f64 b      => .f64 b
  | .v128 lo hi => .v128 lo hi
  | .refNull ht => .refNull ht
  | .refFunc fi => .refFunc fi

private def EvalVal.default : ValType → EvalVal
  | .i32        => .i32 0
  | .i64        => .i64 0
  | .f32        => .f32 0
  | .f64        => .f64 0
  | .v128       => .v128 0 0
  | .funcref    => .refNull (-16)
  | .externref  => .refNull (-17)
  | .exnref     => .refNull (-23)
  | .ref _ ht   => .refNull ht
  | _           => .i32 0

private def EvalVal.toNatVal : EvalVal → Nat
  | .i32 v => v.toNat
  | .i64 v => v.toNat
  | .f32 b => b.toNat
  | .f64 b => b.toNat
  | .v128 lo _ => lo.toNat
  | .refNull _ => 0
  | .refFunc fi => fi

private def EvalVal.toIntVal : EvalVal → Int
  | .i32 v => v.toInt32.toInt
  | .i64 v => v.toInt64.toInt
  | .f32 b => b.toNat
  | .f64 b => b.toNat
  | .v128 lo _ => lo.toNat
  | .refNull _ => 0
  | .refFunc fi => fi

private structure EvalState where
  memWrites    : Std.HashMap Nat UInt8 := {}
  baseMem      : Std.HashMap Nat UInt8 := {}
  memPages     : Nat := 256
  memIs64      : Bool := false
  globals      : Array EvalVal := #[]
  globModified : Std.HashSet Nat := {}
  table        : Std.HashMap Nat Nat := {}  -- slot -> funcIdx
  steps        : Nat := 0
  maxSteps     : Nat := 200000
  allowImports : Bool := false
  importNames  : Array String := #[]
  embind       : EmbindTsdInfo := {}

private def readByteMem (st : EvalState) (addr : Nat) : UInt8 :=
  match st.memWrites.get? addr with
  | some b => b
  | none => st.baseMem.getD addr 0

private def readU16Mem (st : EvalState) (addr : Nat) : UInt32 :=
  (readByteMem st addr).toUInt32 ||| ((readByteMem st (addr + 1)).toUInt32 <<< 8)

private def readU32Mem (st : EvalState) (addr : Nat) : UInt32 :=
  (readByteMem st addr).toUInt32 |||
  ((readByteMem st (addr + 1)).toUInt32 <<< 8) |||
  ((readByteMem st (addr + 2)).toUInt32 <<< 16) |||
  ((readByteMem st (addr + 3)).toUInt32 <<< 24)

private def readU64Mem (st : EvalState) (addr : Nat) : UInt64 :=
  (readU32Mem st addr).toUInt64 ||| ((readU32Mem st (addr + 4)).toUInt64 <<< 32)

private def writeU16Mem (st : EvalState) (addr : Nat) (v : UInt32) : EvalState :=
  let mw := st.memWrites
    |>.insert addr v.toUInt8
    |>.insert (addr + 1) (v >>> 8).toUInt8
  { st with memWrites := mw }

private def writeU32Mem (st : EvalState) (addr : Nat) (v : UInt32) : EvalState :=
  let mw := st.memWrites
    |>.insert addr v.toUInt8
    |>.insert (addr + 1) (v >>> 8).toUInt8
    |>.insert (addr + 2) (v >>> 16).toUInt8
    |>.insert (addr + 3) (v >>> 24).toUInt8
  { st with memWrites := mw }

private def writeU64Mem (st : EvalState) (addr : Nat) (v : UInt64) : EvalState :=
  let st1 := writeU32Mem st addr v.toUInt32
  writeU32Mem st1 (addr + 4) (v >>> 32).toUInt32

private def clz32 (x : UInt32) : UInt32 := Id.run do
  let mut c : UInt32 := 0
  let mut i : Nat := 31
  while true do
    if ((x >>> i.toUInt32) &&& 1) != 0 then break
    c := c + 1
    if i == 0 then break
    i := i - 1
  return c

private def ctz32 (x : UInt32) : UInt32 := Id.run do
  if x == 0 then return 32
  let mut c : UInt32 := 0
  let mut v := x
  while (v &&& 1) == 0 do
    c := c + 1
    v := v >>> 1
  return c

private def popcnt32 (x : UInt32) : UInt32 := Id.run do
  let mut c : UInt32 := 0
  let mut v := x
  while v != 0 do
    c := c + (v &&& 1)
    v := v >>> 1
  return c

private def clz64 (x : UInt64) : UInt64 := Id.run do
  let mut c : UInt64 := 0
  let mut i : Nat := 63
  while true do
    if ((x >>> i.toUInt64) &&& 1) != 0 then break
    c := c + 1
    if i == 0 then break
    i := i - 1
  return c

private def ctz64 (x : UInt64) : UInt64 := Id.run do
  if x == 0 then return 64
  let mut c : UInt64 := 0
  let mut v := x
  while (v &&& 1) == 0 do
    c := c + 1
    v := v >>> 1
  return c

private def popcnt64 (x : UInt64) : UInt64 := Id.run do
  let mut c : UInt64 := 0
  let mut v := x
  while v != 0 do
    c := c + (v &&& 1)
    v := v >>> 1
  return c

private def readCStrMem (st : EvalState) (addr : Nat) : String := Id.run do
  if addr == 0 then return ""
  let mut bs : ByteArray := ByteArray.empty
  let mut i : Nat := 0
  while i < 1024 do
    let b := readByteMem st (addr + i)
    if b == 0 then break
    bs := bs.push b
    i := i + 1
  return String.fromUTF8! bs

private def readTypeIdsMem (st : EvalState) (count addr : Nat) : Array Nat := Id.run do
  let stride := if st.memIs64 then 8 else 4
  let mut out : Array Nat := Array.mkEmpty count
  for i in [:count] do
    let v := if st.memIs64 then (readU64Mem st (addr + i * stride)).toNat else (readU32Mem st (addr + i * stride)).toNat
    out := out.push v
  return out

private def handleEmbindImport (st : EvalState) (impName : String) (args : Array EvalVal)
    (ft : FuncType) : EvalState × Array EvalVal := Id.run do
  let argN (i : Nat) : Nat := (args[i]?.map EvalVal.toNatVal).getD 0
  let argI (i : Nat) : Int := (args[i]?.map EvalVal.toIntVal).getD 0
  let mut emb := st.embind
  match impName with
  | "_embind_register_void" =>
    emb := { emb with typeNames := emb.typeNames.insert (argN 0) "void" }
  | "_embind_register_bool" =>
    emb := { emb with typeNames := emb.typeNames.insert (argN 0) "boolean" }
  | "_embind_register_integer" | "_embind_register_float" =>
    emb := { emb with typeNames := emb.typeNames.insert (argN 0) "number" }
  | "_embind_register_bigint" =>
    emb := { emb with typeNames := emb.typeNames.insert (argN 0) "bigint" }
  | "_embind_register_std_string" | "_embind_register_std_wstring" =>
    emb := { emb with typeNames := emb.typeNames.insert (argN 0) "string" }
  | "_embind_register_emval" =>
    emb := { emb with typeNames := emb.typeNames.insert (argN 0) "any" }
  | "_embind_register_memory_view" =>
    emb := { emb with typeNames := emb.typeNames.insert (argN 0) "ArrayBufferView" }
  | "_embind_register_function" =>
    let nm := readCStrMem st (argN 0)
    let cnt := argN 1
    let tids := readTypeIdsMem st cnt (argN 2)
    let isAsync := argN 6 != 0
    if !nm.isEmpty && !tids.isEmpty then
      emb := {
        emb with
        functions := emb.functions.push {
          name := nm, retTypeId := tids[0]!, argTypeIds := tids.extract 1 tids.size, isAsync
        }
      }
  | "_embind_register_enum" =>
    let tid := argN 0
    let nm := readCStrMem st (argN 1)
    if !nm.isEmpty then
      emb := {
        emb with
        typeNames := emb.typeNames.insert tid nm
        enums := emb.enums.push { typeId := tid, name := nm }
      }
  | "_embind_register_enum_value" =>
    let enumTid := argN 0
    let vName := readCStrMem st (argN 1)
    let vVal := argI 2
    if !vName.isEmpty then
      let enums' := emb.enums.map fun e =>
        if e.typeId == enumTid then { e with values := e.values.push (vName, vVal) } else e
      emb := { emb with enums := enums' }
  | "_embind_register_value_object" =>
    let tid := argN 0
    let nm := readCStrMem st (argN 1)
    if !nm.isEmpty then
      emb := {
        emb with
        typeNames := emb.typeNames.insert tid nm
        valueObjects := emb.valueObjects.push { typeId := tid, name := nm }
      }
  | "_embind_register_value_object_field" =>
    let structTid := argN 0
    let fName := readCStrMem st (argN 1)
    let fType := argN 2
    if !fName.isEmpty then
      let vos' := emb.valueObjects.map fun vo =>
        if vo.typeId == structTid then { vo with fields := vo.fields.push (fName, fType) } else vo
      emb := { emb with valueObjects := vos' }
  | "_embind_register_value_array" =>
    let tid := argN 0
    let nm := readCStrMem st (argN 1)
    if !nm.isEmpty then
      emb := {
        emb with
        typeNames := emb.typeNames.insert tid nm
        valueArrays := emb.valueArrays.push { typeId := tid, name := nm }
      }
  | "_embind_register_value_array_element" =>
    let arrTid := argN 0
    let eType := argN 1
    let vas' := emb.valueArrays.map fun va =>
      if va.typeId == arrTid then { va with elemTypes := va.elemTypes.push eType } else va
    emb := { emb with valueArrays := vas' }
  | "_embind_register_class" =>
    let tid := argN 0
    let ptrTid := argN 1
    let cptrTid := argN 2
    let baseTid := argN 3
    let nm := readCStrMem st (argN 10)
    if !nm.isEmpty then
      let tn := emb.typeNames.insert tid nm |>.insert ptrTid nm |>.insert cptrTid nm
      emb := {
        emb with
        typeNames := tn
        classes := emb.classes.push { typeId := tid, name := nm, baseTypeId := baseTid }
      }
  | "_embind_register_smart_ptr" =>
    let ptrTid := argN 0
    let pointeeTid := argN 1
    if let some nm := emb.typeNames.get? pointeeTid then
      emb := { emb with typeNames := emb.typeNames.insert ptrTid nm }
  | "_embind_register_class_constructor" =>
    let clsTid := argN 0
    let cnt := argN 1
    let tids := readTypeIdsMem st cnt (argN 2)
    let paramTids := if tids.size > 1 then tids.extract 1 tids.size else #[]
    let cls' := emb.classes.map fun c =>
      if c.typeId == clsTid then { c with constructors := c.constructors.push paramTids } else c
    emb := { emb with classes := cls' }
  | "_embind_register_class_property" =>
    let clsTid := argN 0
    let fName := readCStrMem st (argN 1)
    let getterRet := argN 2
    let setterFn := argN 8
    if !fName.isEmpty then
      let cls' := emb.classes.map fun c =>
        if c.typeId == clsTid then
          { c with properties := c.properties.push { name := fName, typeId := getterRet, isReadOnly := setterFn == 0 } }
        else c
      emb := { emb with classes := cls' }
  | "_embind_register_class_function" =>
    let clsTid := argN 0
    let mName := readCStrMem st (argN 1)
    let cnt := argN 2
    let tids := readTypeIdsMem st cnt (argN 3)
    let isAsync := argN 8 != 0
    if !mName.isEmpty && !tids.isEmpty then
      -- `[ReturnType, ThisType, Args...]`
      let paramTids := if tids.size > 2 then tids.extract 2 tids.size else #[]
      let cls' := emb.classes.map fun c =>
        if c.typeId == clsTid then
          { c with methods := c.methods.push { name := mName, retTypeId := tids[0]!, argTypeIds := paramTids, isAsync } }
        else c
      emb := { emb with classes := cls' }
  | "_embind_register_class_class_function" =>
    let clsTid := argN 0
    let mName := readCStrMem st (argN 1)
    let cnt := argN 2
    let tids := readTypeIdsMem st cnt (argN 3)
    let isAsync := argN 7 != 0
    if !mName.isEmpty && !tids.isEmpty then
      let paramTids := if tids.size > 1 then tids.extract 1 tids.size else #[]
      let cls' := emb.classes.map fun c =>
        if c.typeId == clsTid then
          { c with classMethods := c.classMethods.push { name := mName, retTypeId := tids[0]!, argTypeIds := paramTids, isAsync } }
        else c
      emb := { emb with classes := cls' }
  | "_embind_register_constant" =>
    let nm := readCStrMem st (argN 0)
    let tid := argN 1
    if !nm.isEmpty then
      emb := { emb with constants := emb.constants.push (nm, tid) }
  | _ => pure ()
  let rets := ft.results.map EvalVal.default
  return ({ st with embind := emb }, rets)

/-- Precompute structured control-flow jump table (`startPc -> (elsePc?, endPc)` and `elsePc -> endPc`). -/
private def buildJumpMap (instrs : Array Instr) : Std.HashMap Nat (Option Nat × Nat) × Std.HashMap Nat Nat := Id.run do
  let mut startMap : Std.HashMap Nat (Option Nat × Nat) := {}
  let mut elseMap : Std.HashMap Nat Nat := {}
  let mut stk : Array (Nat × Option Nat) := #[]
  for i in [:instrs.size] do
    match instrs[i]! with
    | .block _ | .loop _ | .«if» _ | .tryLegacy _ | .tryTable _ _ =>
      stk := stk.push (i, none)
    | .simple 0x05 | .catchLegacy _ | .simple 0x19 => -- else / catch / catch_all
      if let some (sp, epOpt) := stk.back? then
        if epOpt.isNone then
          stk := stk.set! (stk.size - 1) (sp, some i)
    | .delegate _ | .simple 0x0b => -- delegate / end
      if let some (sp, epOpt) := stk.back? then
        stk := stk.pop
        startMap := startMap.insert sp (epOpt, i)
        if let some ep := epOpt then
          elseMap := elseMap.insert ep i
    | _ => pure ()
  return (startMap, elseMap)

private def blockArity (m : WasmModule) (bt : BlockType) : Nat × Nat :=
  match bt with
  | .empty | .valType .void => (0, 0)
  | .valType _ => (0, 1)
  | .typeIdx tidx =>
    match m.types[tidx]? with
    | some ft => (ft.params.size, ft.results.size)
    | none => (0, 0)

private structure RuntimeCtrlFrame where
  isLoop      : Bool
  startPc     : Nat
  endPc       : Nat
  stackHeight : Nat
  labelArity  : Nat
  endArity    : Nat
  deriving Inhabited

/-- Pure Memory 0 guard enforced on every instruction in `evalPureFunc` (`#58`):
fails closed (`false`) on any multi-memory instruction targeting a memory index `≠ 0`
(such as Elastic Stack's private `memory[spillMemIdx]`), making `CtorEval` provably disjoint
from non-zero spill memories! -/
def ctorInstrAllowsMem0Only : Instr → Bool
  | .memOp _ ma | .simdMem _ ma | .simdMemLane _ ma _ | .atomicMem _ ma =>
    ma.memIdx.getD 0 == 0
  | .memorySize mi | .memoryGrow mi | .memoryFill mi | .memoryInit _ mi =>
    mi == 0
  | .memoryCopy d s => d == 0 && s == 0
  | _ => true

/-- Execute a pure Wasm function (full structured control flow + ALU + memory) at compile time (total via `fuel`). -/
private def evalPureFunc (m : WasmModule) (funcIdx : Nat) (args : Array EvalVal)
    (st : EvalState) (fuel : Nat := 49) : Option (EvalState × Array EvalVal) :=
  match fuel with
  | 0 => none
  | fuel' + 1 => Id.run do
    if st.steps > st.maxSteps then return none
    let nImp := m.numImportedFuncs
    let some ft := m.getFunctionType? funcIdx | return none
    if funcIdx < nImp then
      if st.allowImports then
        let impName := st.importNames[funcIdx]?.getD ""
        return some (handleEmbindImport st impName args ft)
      else
        return none
    let some body := m.codes[funcIdx - nImp]? | return none

    let mut locals : Array EvalVal := args
    for ld in body.locals do
      for _ in [:ld.count] do
        locals := locals.push (EvalVal.default ld.valType)

    let (startMap, elseMap) := buildJumpMap body.instrs
    let mut curSt := st
    let mut stack : Array EvalVal := #[]
    let mut ctrls : Array RuntimeCtrlFrame := #[{
      isLoop := false
      startPc := 0
      endPc := body.instrs.size - 1
      stackHeight := 0
      labelArity := ft.results.size
      endArity := ft.results.size
    }]
    let mut pc := 0

    let doBranch (bDepth : Nat) (stk : Array EvalVal) (cs : Array RuntimeCtrlFrame)
        : Option (Nat × Array EvalVal × Array RuntimeCtrlFrame × Bool) :=
      if bDepth >= cs.size then none
      else
        let tgtIdx := cs.size - 1 - bDepth
        let tgt := cs[tgtIdx]!
        if stk.size < tgt.labelArity then none
        else
          let vals := stk.extract (stk.size - tgt.labelArity) stk.size
          let baseStk := stk.extract 0 tgt.stackHeight ++ vals
          if tgtIdx == 0 then
            some (tgt.endPc, baseStk, #[], true) -- return from function
          else if tgt.isLoop then
            -- Keep the loop frame active and jump to instruction right after `loop`
            some (tgt.startPc + 1, baseStk, cs.extract 0 (tgtIdx + 1), false)
          else
            -- Pop target block and jump right after its `end`
            some (tgt.endPc + 1, baseStk, cs.extract 0 tgtIdx, false)

    while pc < body.instrs.size do
      curSt := { curSt with steps := curSt.steps + 1 }
      if curSt.steps > curSt.maxSteps then return none
      let ins := body.instrs[pc]!
      if !ctorInstrAllowsMem0Only ins then return none
      match ins with
      | .simple 0x00 => return none -- unreachable
      | .simple 0x01 => pc := pc + 1 -- nop
      | .block bt | .tryLegacy bt | .tryTable bt _ =>
        let some (_, endPc) := startMap.get? pc | return none
        let (pAr, rAr) := blockArity m bt
        if stack.size < pAr then return none
        ctrls := ctrls.push {
          isLoop := false, startPc := pc, endPc := endPc,
          stackHeight := stack.size - pAr, labelArity := rAr, endArity := rAr
        }
        pc := pc + 1
      | .loop bt =>
        let some (_, endPc) := startMap.get? pc | return none
        let (pAr, rAr) := blockArity m bt
        if stack.size < pAr then return none
        ctrls := ctrls.push {
          isLoop := true, startPc := pc, endPc := endPc,
          stackHeight := stack.size - pAr, labelArity := pAr, endArity := rAr
        }
        pc := pc + 1
      | .«if» bt =>
        let some (elsePcOpt, endPc) := startMap.get? pc | return none
        let some (.i32 cond) := stack.back? | return none
        stack := stack.pop
        let (pAr, rAr) := blockArity m bt
        if stack.size < pAr then return none
        if cond != 0 then
          ctrls := ctrls.push {
            isLoop := false, startPc := pc, endPc := endPc,
            stackHeight := stack.size - pAr, labelArity := rAr, endArity := rAr
          }
          pc := pc + 1
        else
          match elsePcOpt with
          | some ep =>
            ctrls := ctrls.push {
              isLoop := false, startPc := pc, endPc := endPc,
              stackHeight := stack.size - pAr, labelArity := rAr, endArity := rAr
            }
            pc := ep + 1
          | none =>
            pc := endPc + 1
      | .simple 0x05 | .catchLegacy _ | .simple 0x19 => -- else / catch (fell off end of then/try)
        let some endPc := elseMap.get? pc | return none
        if ctrls.size <= 1 then return none
        ctrls := ctrls.pop
        pc := endPc + 1
      | .simple 0x0b | .delegate _ => -- end / delegate
        if ctrls.size <= 1 then
          if stack.size < ft.results.size then return none
          return some (curSt, stack.extract (stack.size - ft.results.size) stack.size)
        else
          ctrls := ctrls.pop
          pc := pc + 1
      | .br d =>
        let some (nextPc, nextStk, nextCs, isRet) := doBranch d stack ctrls | return none
        if isRet then return some (curSt, nextStk)
        pc := nextPc; stack := nextStk; ctrls := nextCs
      | .brIf d =>
        let some (.i32 cond) := stack.back? | return none
        stack := stack.pop
        if cond != 0 then
          let some (nextPc, nextStk, nextCs, isRet) := doBranch d stack ctrls | return none
          if isRet then return some (curSt, nextStk)
          pc := nextPc; stack := nextStk; ctrls := nextCs
        else
          pc := pc + 1
      | .brTable targets defTgt =>
        let some (.i32 idx) := stack.back? | return none
        stack := stack.pop
        let d := if idx.toNat < targets.size then targets[idx.toNat]! else defTgt
        let some (nextPc, nextStk, nextCs, isRet) := doBranch d stack ctrls | return none
        if isRet then return some (curSt, nextStk)
        pc := nextPc; stack := nextStk; ctrls := nextCs
      | .simple 0x0f => -- return
        if stack.size < ft.results.size then return none
        return some (curSt, stack.extract (stack.size - ft.results.size) stack.size)
      | .simple 0x1a => -- drop
        if stack.isEmpty then return none
        stack := stack.pop
        pc := pc + 1
      | .simple 0x1b | .selectT _ => -- select
        if stack.size < 3 then return none
        let some (.i32 cond) := stack.back? | return none
        let v2 := stack[stack.size - 2]!
        let v1 := stack[stack.size - 3]!
        stack := stack.pop.pop.pop.push (if cond != 0 then v1 else v2)
        pc := pc + 1
      | .i32Const v => stack := stack.push (.i32 (Int32.ofInt v).toUInt32); pc := pc + 1
      | .i64Const v => stack := stack.push (.i64 (Int64.ofInt v).toUInt64); pc := pc + 1
      | .f32Const bits => stack := stack.push (.f32 bits); pc := pc + 1
      | .f64Const bits => stack := stack.push (.f64 bits); pc := pc + 1
      | .refNull ht => stack := stack.push (.refNull ht); pc := pc + 1
      | .refFunc fi => stack := stack.push (.refFunc fi); pc := pc + 1
      | .localGet idx =>
        let some v := locals[idx]? | return none
        stack := stack.push v; pc := pc + 1
      | .localSet idx =>
        let some v := stack.back? | return none
        stack := stack.pop
        if idx >= locals.size then return none
        locals := locals.set! idx v; pc := pc + 1
      | .localTee idx =>
        let some v := stack.back? | return none
        if idx >= locals.size then return none
        locals := locals.set! idx v; pc := pc + 1
      | .globalGet idx =>
        let some v := curSt.globals[idx]? | return none
        stack := stack.push v; pc := pc + 1
      | .globalSet idx =>
        let some v := stack.back? | return none
        stack := stack.pop
        if idx >= curSt.globals.size then return none
        curSt := {
          curSt with
          globals := curSt.globals.set! idx v
          globModified := curSt.globModified.insert idx
        }
        pc := pc + 1
      | .call callee | .returnCall callee =>
        let isTail := match ins with | .returnCall _ => true | _ => false
        let some cft := m.getFunctionType? callee | return none
        if stack.size < cft.params.size then return none
        let startIdx := stack.size - cft.params.size
        let cArgs := stack.extract startIdx stack.size
        stack := stack.extract 0 startIdx
        match evalPureFunc m callee cArgs curSt fuel' with
        | none => return none
        | some (st', rets) =>
          curSt := st'
          if isTail then return some (curSt, rets)
          stack := stack ++ rets
          pc := pc + 1
      | .callIndirect tidx _ | .returnCallIndirect tidx _ =>
        let isTail := match ins with | .returnCallIndirect _ _ => true | _ => false
        let some cft := m.types[tidx]? | return none
        let some slotVal := stack.back? | return none
        let slot := slotVal.toNatVal
        stack := stack.pop
        let some callee := curSt.table.get? slot | return none
        let some actualFt := m.getFunctionType? callee | return none
        if actualFt != cft || stack.size < cft.params.size then return none
        let startIdx := stack.size - cft.params.size
        let cArgs := stack.extract startIdx stack.size
        stack := stack.extract 0 startIdx
        match evalPureFunc m callee cArgs curSt fuel' with
        | none => return none
        | some (st', rets) =>
          curSt := st'
          if isTail then return some (curSt, rets)
          stack := stack ++ rets
          pc := pc + 1
      | .memorySize midx =>
        if midx != 0 then return none
        stack := stack.push (if curSt.memIs64 then .i64 curSt.memPages.toUInt64 else .i32 curSt.memPages.toUInt32); pc := pc + 1
      | .memoryGrow midx =>
        if midx != 0 then return none
        let some deltaVal := stack.back? | return none
        stack := stack.pop
        let oldPages := curSt.memPages
        curSt := { curSt with memPages := oldPages + deltaVal.toNatVal }
        stack := stack.push (if curSt.memIs64 then .i64 oldPages.toUInt64 else .i32 oldPages.toUInt32); pc := pc + 1
      | .memoryCopy dstMem srcMem =>
        if dstMem != 0 || srcMem != 0 then return none
        if stack.size < 3 then return none
        let some (.i32 len) := stack[stack.size - 1]? | return none
        let some (.i32 src) := stack[stack.size - 2]? | return none
        let some (.i32 dst) := stack[stack.size - 3]? | return none
        stack := stack.pop.pop.pop
        if len.toNat > 65536 then return none
        let mut tmp : Array UInt8 := Array.mkEmpty len.toNat
        for k in [:len.toNat] do tmp := tmp.push (readByteMem curSt (src.toNat + k))
        let mut mw := curSt.memWrites
        for k in [:len.toNat] do mw := mw.insert (dst.toNat + k) tmp[k]!
        curSt := { curSt with memWrites := mw, steps := curSt.steps + len.toNat }
        pc := pc + 1
      | .memoryFill midx =>
        if midx != 0 then return none
        if stack.size < 3 then return none
        let some (.i32 len) := stack[stack.size - 1]? | return none
        let some (.i32 val) := stack[stack.size - 2]? | return none
        let some (.i32 dst) := stack[stack.size - 3]? | return none
        stack := stack.pop.pop.pop
        if len.toNat > 65536 then return none
        let b := val.toUInt8
        let mut mw := curSt.memWrites
        for k in [:len.toNat] do mw := mw.insert (dst.toNat + k) b
        curSt := { curSt with memWrites := mw, steps := curSt.steps + len.toNat }
        pc := pc + 1
      | .memOp op ma =>
        if ma.memIdx.getD 0 != 0 then return none
        match op with
        | 0x28 => -- i32.load
          let some (.i32 base) := stack.back? | return none
          stack := stack.pop.push (.i32 (readU32Mem curSt (base.toNat + ma.offset))); pc := pc + 1
        | 0x29 => -- i64.load
          let some (.i32 base) := stack.back? | return none
          stack := stack.pop.push (.i64 (readU64Mem curSt (base.toNat + ma.offset))); pc := pc + 1
        | 0x2a => -- f32.load
          let some (.i32 base) := stack.back? | return none
          stack := stack.pop.push (.f32 (readU32Mem curSt (base.toNat + ma.offset))); pc := pc + 1
        | 0x2b => -- f64.load
          let some (.i32 base) := stack.back? | return none
          stack := stack.pop.push (.f64 (readU64Mem curSt (base.toNat + ma.offset))); pc := pc + 1
        | 0x2c => -- i32.load8_s
          let some (.i32 base) := stack.back? | return none
          let b := readByteMem curSt (base.toNat + ma.offset)
          let s : UInt32 := if b >= 128 then b.toUInt32 ||| 0xffffff00 else b.toUInt32
          stack := stack.pop.push (.i32 s); pc := pc + 1
        | 0x2d => -- i32.load8_u
          let some (.i32 base) := stack.back? | return none
          stack := stack.pop.push (.i32 (readByteMem curSt (base.toNat + ma.offset)).toUInt32); pc := pc + 1
        | 0x2e => -- i32.load16_s
          let some (.i32 base) := stack.back? | return none
          let v := readU16Mem curSt (base.toNat + ma.offset)
          let s : UInt32 := if v >= 32768 then v ||| 0xffff0000 else v
          stack := stack.pop.push (.i32 s); pc := pc + 1
        | 0x2f => -- i32.load16_u
          let some (.i32 base) := stack.back? | return none
          stack := stack.pop.push (.i32 (readU16Mem curSt (base.toNat + ma.offset))); pc := pc + 1
        | 0x30 => -- i64.load8_s
          let some (.i32 base) := stack.back? | return none
          let b := readByteMem curSt (base.toNat + ma.offset)
          let s : UInt64 := if b >= 128 then b.toUInt64 ||| 0xffffffffffffff00 else b.toUInt64
          stack := stack.pop.push (.i64 s); pc := pc + 1
        | 0x31 => -- i64.load8_u
          let some (.i32 base) := stack.back? | return none
          stack := stack.pop.push (.i64 (readByteMem curSt (base.toNat + ma.offset)).toUInt64); pc := pc + 1
        | 0x32 => -- i64.load16_s
          let some (.i32 base) := stack.back? | return none
          let v := (readU16Mem curSt (base.toNat + ma.offset)).toUInt64
          let s : UInt64 := if v >= 32768 then v ||| 0xffffffffffff0000 else v
          stack := stack.pop.push (.i64 s); pc := pc + 1
        | 0x33 => -- i64.load16_u
          let some (.i32 base) := stack.back? | return none
          stack := stack.pop.push (.i64 (readU16Mem curSt (base.toNat + ma.offset)).toUInt64); pc := pc + 1
        | 0x34 => -- i64.load32_s
          let some (.i32 base) := stack.back? | return none
          let v := readU32Mem curSt (base.toNat + ma.offset)
          let s : UInt64 := if v >= 0x80000000 then v.toUInt64 ||| 0xffffffff00000000 else v.toUInt64
          stack := stack.pop.push (.i64 s); pc := pc + 1
        | 0x35 => -- i64.load32_u
          let some (.i32 base) := stack.back? | return none
          stack := stack.pop.push (.i64 (readU32Mem curSt (base.toNat + ma.offset)).toUInt64); pc := pc + 1
        | 0x36 => -- i32.store
          if stack.size < 2 then return none
          let some (.i32 val) := stack.back? | return none
          let some (.i32 base) := stack[stack.size - 2]? | return none
          stack := stack.pop.pop; curSt := writeU32Mem curSt (base.toNat + ma.offset) val; pc := pc + 1
        | 0x37 => -- i64.store
          if stack.size < 2 then return none
          let some (.i64 val) := stack.back? | return none
          let some (.i32 base) := stack[stack.size - 2]? | return none
          stack := stack.pop.pop; curSt := writeU64Mem curSt (base.toNat + ma.offset) val; pc := pc + 1
        | 0x38 => -- f32.store
          if stack.size < 2 then return none
          let some (.f32 val) := stack.back? | return none
          let some (.i32 base) := stack[stack.size - 2]? | return none
          stack := stack.pop.pop; curSt := writeU32Mem curSt (base.toNat + ma.offset) val; pc := pc + 1
        | 0x39 => -- f64.store
          if stack.size < 2 then return none
          let some (.f64 val) := stack.back? | return none
          let some (.i32 base) := stack[stack.size - 2]? | return none
          stack := stack.pop.pop; curSt := writeU64Mem curSt (base.toNat + ma.offset) val; pc := pc + 1
        | 0x3a => -- i32.store8
          if stack.size < 2 then return none
          let some (.i32 val) := stack.back? | return none
          let some (.i32 base) := stack[stack.size - 2]? | return none
          stack := stack.pop.pop
          curSt := { curSt with memWrites := curSt.memWrites.insert (base.toNat + ma.offset) val.toUInt8 }
          pc := pc + 1
        | 0x3b => -- i32.store16
          if stack.size < 2 then return none
          let some (.i32 val) := stack.back? | return none
          let some (.i32 base) := stack[stack.size - 2]? | return none
          stack := stack.pop.pop; curSt := writeU16Mem curSt (base.toNat + ma.offset) val; pc := pc + 1
        | 0x3c => -- i64.store8
          if stack.size < 2 then return none
          let some (.i64 val) := stack.back? | return none
          let some (.i32 base) := stack[stack.size - 2]? | return none
          stack := stack.pop.pop
          curSt := { curSt with memWrites := curSt.memWrites.insert (base.toNat + ma.offset) val.toUInt8 }
          pc := pc + 1
        | 0x3d => -- i64.store16
          if stack.size < 2 then return none
          let some (.i64 val) := stack.back? | return none
          let some (.i32 base) := stack[stack.size - 2]? | return none
          stack := stack.pop.pop; curSt := writeU16Mem curSt (base.toNat + ma.offset) val.toUInt32; pc := pc + 1
        | 0x3e => -- i64.store32
          if stack.size < 2 then return none
          let some (.i64 val) := stack.back? | return none
          let some (.i32 base) := stack[stack.size - 2]? | return none
          stack := stack.pop.pop; curSt := writeU32Mem curSt (base.toNat + ma.offset) val.toUInt32; pc := pc + 1
        | _ => return none
      | .simple op =>
        -- i32 unary & comparisons
        if op == 0x45 then -- i32.eqz
          let some (.i32 a) := stack.back? | return none
          stack := stack.pop.push (.i32 (if a == 0 then 1 else 0)); pc := pc + 1
        else if op >= 0x46 && op <= 0x4f then
          if stack.size < 2 then return none
          let some (.i32 b) := stack.back? | return none
          let some (.i32 a) := stack[stack.size - 2]? | return none
          let r : Bool := match op with
            | 0x46 => a == b | 0x47 => a != b
            | 0x48 => a.toInt32 < b.toInt32 | 0x49 => a < b
            | 0x4a => a.toInt32 > b.toInt32 | 0x4b => a > b
            | 0x4c => a.toInt32 <= b.toInt32 | 0x4d => a <= b
            | 0x4e => a.toInt32 >= b.toInt32 | _ => a >= b
          stack := stack.pop.pop.push (.i32 (if r then 1 else 0)); pc := pc + 1
        else if op == 0x50 then -- i64.eqz
          let some (.i64 a) := stack.back? | return none
          stack := stack.pop.push (.i32 (if a == 0 then 1 else 0)); pc := pc + 1
        else if op >= 0x51 && op <= 0x5a then
          if stack.size < 2 then return none
          let some (.i64 b) := stack.back? | return none
          let some (.i64 a) := stack[stack.size - 2]? | return none
          let r : Bool := match op with
            | 0x51 => a == b | 0x52 => a != b
            | 0x53 => a.toInt64 < b.toInt64 | 0x54 => a < b
            | 0x55 => a.toInt64 > b.toInt64 | 0x56 => a > b
            | 0x57 => a.toInt64 <= b.toInt64 | 0x58 => a <= b
            | 0x59 => a.toInt64 >= b.toInt64 | _ => a >= b
          stack := stack.pop.pop.push (.i32 (if r then 1 else 0)); pc := pc + 1
        else if op == 0x67 then
          let some (.i32 a) := stack.back? | return none
          stack := stack.pop.push (.i32 (clz32 a)); pc := pc + 1
        else if op == 0x68 then
          let some (.i32 a) := stack.back? | return none
          stack := stack.pop.push (.i32 (ctz32 a)); pc := pc + 1
        else if op == 0x69 then
          let some (.i32 a) := stack.back? | return none
          stack := stack.pop.push (.i32 (popcnt32 a)); pc := pc + 1
        else if op >= 0x6a && op <= 0x78 then
          if stack.size < 2 then return none
          let some (.i32 b) := stack.back? | return none
          let some (.i32 a) := stack[stack.size - 2]? | return none
          let sh := b &&& 31
          let resOpt : Option UInt32 := match op with
            | 0x6a => some (a + b)
            | 0x6b => some (a - b)
            | 0x6c => some (a * b)
            | 0x6d => if b == 0 || (a == 0x80000000 && b == 0xffffffff) then none else some (a.toInt32 / b.toInt32).toUInt32
            | 0x6e => if b == 0 then none else some (a / b)
            | 0x6f => if b == 0 then none else some (a.toInt32 % b.toInt32).toUInt32
            | 0x70 => if b == 0 then none else some (a % b)
            | 0x71 => some (a &&& b)
            | 0x72 => some (a ||| b)
            | 0x73 => some (a ^^^ b)
            | 0x74 => some (a <<< sh)
            | 0x75 => some (a.toInt32 >>> sh.toInt32).toUInt32
            | 0x76 => some (a >>> sh)
            | 0x77 => some (if sh == 0 then a else (a <<< sh) ||| (a >>> (32 - sh)))
            | 0x78 => some (if sh == 0 then a else (a >>> sh) ||| (a <<< (32 - sh)))
            | _ => none
          let some res := resOpt | return none
          stack := stack.pop.pop.push (.i32 res); pc := pc + 1
        else if op == 0x79 then
          let some (.i64 a) := stack.back? | return none
          stack := stack.pop.push (.i64 (clz64 a)); pc := pc + 1
        else if op == 0x7a then
          let some (.i64 a) := stack.back? | return none
          stack := stack.pop.push (.i64 (ctz64 a)); pc := pc + 1
        else if op == 0x7b then
          let some (.i64 a) := stack.back? | return none
          stack := stack.pop.push (.i64 (popcnt64 a)); pc := pc + 1
        else if op >= 0x7c && op <= 0x8a then
          if stack.size < 2 then return none
          let some (.i64 b) := stack.back? | return none
          let some (.i64 a) := stack[stack.size - 2]? | return none
          let sh := b &&& 63
          let resOpt : Option UInt64 := match op with
            | 0x7c => some (a + b)
            | 0x7d => some (a - b)
            | 0x7e => some (a * b)
            | 0x7f => if b == 0 || (a == 0x8000000000000000 && b == 0xffffffffffffffff) then none else some (a.toInt64 / b.toInt64).toUInt64
            | 0x80 => if b == 0 then none else some (a / b)
            | 0x81 => if b == 0 then none else some (a.toInt64 % b.toInt64).toUInt64
            | 0x82 => if b == 0 then none else some (a % b)
            | 0x83 => some (a &&& b)
            | 0x84 => some (a ||| b)
            | 0x85 => some (a ^^^ b)
            | 0x86 => some (a <<< sh)
            | 0x87 => some (a.toInt64 >>> sh.toInt64).toUInt64
            | 0x88 => some (a >>> sh)
            | 0x89 => some (if sh == 0 then a else (a <<< sh) ||| (a >>> (64 - sh)))
            | 0x8a => some (if sh == 0 then a else (a >>> sh) ||| (a <<< (64 - sh)))
            | _ => none
          let some res := resOpt | return none
          stack := stack.pop.pop.push (.i64 res); pc := pc + 1
        else if op == 0xa7 then -- i32.wrap_i64
          let some (.i64 a) := stack.back? | return none
          stack := stack.pop.push (.i32 a.toUInt32); pc := pc + 1
        else if op == 0xac then -- i64.extend_i32_s
          let some (.i32 a) := stack.back? | return none
          let s : UInt64 := if a >= 0x80000000 then a.toUInt64 ||| 0xffffffff00000000 else a.toUInt64
          stack := stack.pop.push (.i64 s); pc := pc + 1
        else if op == 0xad then -- i64.extend_i32_u
          let some (.i32 a) := stack.back? | return none
          stack := stack.pop.push (.i64 a.toUInt64); pc := pc + 1
        else if op == 0xbc then -- i32.reinterpret_f32
          let some (.f32 b) := stack.back? | return none
          stack := stack.pop.push (.i32 b); pc := pc + 1
        else if op == 0xbd then -- i64.reinterpret_f64
          let some (.f64 b) := stack.back? | return none
          stack := stack.pop.push (.i64 b); pc := pc + 1
        else if op == 0xbe then -- f32.reinterpret_i32
          let some (.i32 b) := stack.back? | return none
          stack := stack.pop.push (.f32 b); pc := pc + 1
        else if op == 0xbf then -- f64.reinterpret_i64
          let some (.i64 b) := stack.back? | return none
          stack := stack.pop.push (.f64 b); pc := pc + 1
        else if op == 0xc0 then -- i32.extend8_s
          let some (.i32 a) := stack.back? | return none
          let b := a &&& 0xff
          stack := stack.pop.push (.i32 (if b >= 128 then b ||| 0xffffff00 else b)); pc := pc + 1
        else if op == 0xc1 then -- i32.extend16_s
          let some (.i32 a) := stack.back? | return none
          let b := a &&& 0xffff
          stack := stack.pop.push (.i32 (if b >= 32768 then b ||| 0xffff0000 else b)); pc := pc + 1
        else if op == 0xc2 then -- i64.extend8_s
          let some (.i64 a) := stack.back? | return none
          let b := a &&& 0xff
          stack := stack.pop.push (.i64 (if b >= 128 then b ||| 0xffffffffffffff00 else b)); pc := pc + 1
        else if op == 0xc3 then -- i64.extend16_s
          let some (.i64 a) := stack.back? | return none
          let b := a &&& 0xffff
          stack := stack.pop.push (.i64 (if b >= 32768 then b ||| 0xffffffffffff0000 else b)); pc := pc + 1
        else if op == 0xc4 then -- i64.extend32_s
          let some (.i64 a) := stack.back? | return none
          let b := a &&& 0xffffffff
          stack := stack.pop.push (.i64 (if b >= 0x80000000 then b ||| 0xffffffff00000000 else b)); pc := pc + 1
        else
          return none
      | _ => return none

    return some (curSt, if ft.results.isEmpty then #[] else stack.extract (stack.size - min stack.size ft.results.size) stack.size)

/-- Result of pure Lean `evalCtors` (`wasm-ctor-eval` replacement). -/
structure CtorEvalResult where
  wasmModule     : WasmModule
  succeededCtors : Array String
  deriving Inhabited

/--
Pure Lean replacement for `wasm-ctor-eval`.
Attempts to evaluate each requested constructor export at compile time; if evaluation
succeeds cleanly without external side effects, bakes memory writes into active data
segments, updates defined global initializers bit-exact via `Wasm.Spec.WasmVal.toConstInstrs`,
persists `memory.grow` initial page increases (`#27`), and empties the evaluated constructor body!
-/
def evalCtors (m : WasmModule) (ctorNames : Array String) : CtorEvalResult := Id.run do
  -- Bail out if memory is 64-bit or module has a `start` function that runs before ctors (`#27`)
  if m.start.isSome then return { wasmModule := m, succeededCtors := #[] }
  let isMem64 := (m.memories[0]?.map (·.is64) |>.getD false) ||
    (m.imports.any fun imp => match imp.desc with | .memory l => l.is64 | _ => false)
  if isMem64 then return { wasmModule := m, succeededCtors := #[] }

  -- Populate initial memory map from active data segments on memory 0
  let mut baseMem : Std.HashMap Nat UInt8 := {}
  for seg in m.datas do
    if !seg.isPassive && seg.memIdx == 0 then
      if let some offExpr := seg.offsetExpr then
        match evalConstExpr offExpr with
        | some base =>
          let start := if base < 0 then 0 else base.toNat
          for i in [:seg.data.size] do
            baseMem := baseMem.insert (start + i) seg.data[i]!
        | none =>
          -- Dynamic/imported data segment offset: bail out safely (`#27`)
          return { wasmModule := m, succeededCtors := #[] }

  -- Populate function table 0 from ALL active table-0 element segments (for `call_indirect`, `#29`)
  let mut tblMap : Std.HashMap Nat Nat := {}
  for el in m.elements do
    match el with
    | .activeFuncs offExpr fidxs =>
      if let some base := evalConstExpr offExpr then
        let start := if base < 0 then 0 else base.toNat
        for i in [:fidxs.size] do
          tblMap := tblMap.insert (start + i) fidxs[i]!
    | .activeTableFuncs tidx offExpr _ fidxs =>
      if tidx == 0 then
        if let some base := evalConstExpr offExpr then
          let start := if base < 0 then 0 else base.toNat
          for i in [:fidxs.size] do
            tblMap := tblMap.insert (start + i) fidxs[i]!
    | .activeExprs offExpr exprs =>
      if let some base := evalConstExpr offExpr then
        let start := if base < 0 then 0 else base.toNat
        for i in [:exprs.size] do
          if let some (.refFunc fi) := Spec.evalConstExpr #[] exprs[i]! then
            tblMap := tblMap.insert (start + i) fi
    | .activeTableExprs tidx offExpr _ exprs =>
      if tidx == 0 then
        if let some base := evalConstExpr offExpr then
          let start := if base < 0 then 0 else base.toNat
          for i in [:exprs.size] do
            if let some (.refFunc fi) := Spec.evalConstExpr #[] exprs[i]! then
              tblMap := tblMap.insert (start + i) fi
    | _ => pure ()

  let memPages := match m.memories[0]? with
    | some l => l.initial
    | none =>
      match m.imports.findSome? fun imp => match imp.desc with | .memory l => some l.initial | _ => none with
      | some p => p
      | none => 256

  -- Populate initial globals bit-exact using `Wasm.Spec.evalConstExpr` (`#27`)
  let mut specGlobs : Array Spec.WasmVal := #[]
  let mut initGlobs : Array EvalVal := #[]
  for imp in m.imports do
    match imp.desc with
    | .global vt _ =>
      let dv := EvalVal.default vt
      initGlobs := initGlobs.push dv
      specGlobs := specGlobs.push dv.toWasmVal
    | _ => pure ()
  for g in m.globals do
    let v : EvalVal := match Spec.evalConstExpr specGlobs g.init with
      | some wv => (EvalVal.ofWasmVal wv).getD (EvalVal.default g.valType)
      | none => EvalVal.default g.valType
    initGlobs := initGlobs.push v
    specGlobs := specGlobs.push v.toWasmVal

  let mem0Is64 : Bool :=
    match m.imports.findSome? (fun imp => match imp.desc with | .memory l => some l.is64 | _ => none) with
    | some b => b
    | none => (m.memories[0]?.map (·.is64)).getD false
  let mut curSt : EvalState := { baseMem := baseMem, memPages := memPages, memIs64 := mem0Is64, globals := initGlobs, table := tblMap }
  let mut mod := m
  let mut succeeded : Array String := #[]
  let nImpFuncs := m.numImportedFuncs
  let nImpGlobs := m.numImportedGlobals

  for ctorName in ctorNames do
    let some exp := mod.getExport? ctorName | continue
    if exp.kind != .func || exp.index < nImpFuncs then continue
    let some ft := mod.getFunctionType? exp.index | continue
    if !ft.params.isEmpty || !ft.results.isEmpty then continue
    match evalPureFunc mod exp.index #[] curSt with
    | none => break -- stop on first impure ctor (preserving order!)
    | some (st', _) =>
      -- Reject imported-global mutations (cannot be baked into defined global initializers, `#27`)
      let mutatedImportGlob := st'.globModified.toList.any (· < nImpGlobs)
      if mutatedImportGlob then break
      -- Reject memory.grow if memory 0 is imported or exceeds its declared maximum (`#27`)
      if st'.memPages > memPages then
        if mod.numImportedMemories > 0 then break
        match mod.memories[0]? with
        | some lim =>
          let maxCap := if lim.is64 then 0x100000000 else 65536
          if st'.memPages > maxCap then break
          if let some mx := lim.maximum then
            if st'.memPages > mx then break
        | none => break
      curSt := st'
      succeeded := succeeded.push ctorName
      let ci := exp.index - nImpFuncs
      mod := { mod with codes := mod.codes.set! ci { locals := #[], instrs := #[.simple 0x0b] } }

  if succeeded.isEmpty then
    return { wasmModule := m, succeededCtors := #[] }

  -- Bake updated defined global initializers bit-exact via `Spec.WasmVal.toConstInstrs` (`#27`).
  -- Unmodified defined globals preserve their original `init` verbatim!
  let mut newGlobals := mod.globals
  for gi in [:newGlobals.size] do
    let gIdx := nImpGlobs + gi
    if curSt.globModified.contains gIdx then
      if let some g := newGlobals[gi]? then
        if let some gv := curSt.globals[gIdx]? then
          match gv.toWasmVal.toConstInstrs with
          | some ni => newGlobals := newGlobals.set! gi { g with init := ni }
          | none => return { wasmModule := m, succeededCtors := #[] }

  -- Persist `memory.grow` initial page increase into `memories[0]` (`#27`)
  let mut newMemories := mod.memories
  if curSt.memPages > memPages && mod.numImportedMemories == 0 then
    if let some lim0 := newMemories[0]? then
      newMemories := newMemories.set! 0 { lim0 with initial := curSt.memPages }

  -- Bake contiguous runs of written memory bytes as active data segments (i64.const on Memory64, #27)
  let sortedWrites := curSt.memWrites.toList.toArray.qsort fun a b => a.1 < b.1
  let mut newDatas := mod.datas
  let mut i := 0
  while i < sortedWrites.size do
    let startAddr := sortedWrites[i]!.1
    let mut runBytes := ByteArray.empty.push sortedWrites[i]!.2
    let mut prevAddr := startAddr
    i := i + 1
    while i < sortedWrites.size && sortedWrites[i]!.1 == prevAddr + 1 do
      runBytes := runBytes.push sortedWrites[i]!.2
      prevAddr := sortedWrites[i]!.1
      i := i + 1
    let offConst := match mem0Is64 with | true => Instr.i64Const (startAddr : Int) | false => Instr.i32Const (startAddr : Int)
    newDatas := newDatas.push {
      flags := 0
      memIdx := 0
      offsetExpr := some #[offConst, .simple 0x0b]
      data := runBytes
    }

  return {
    wasmModule := { mod with memories := newMemories, globals := newGlobals, datas := newDatas }
    succeededCtors := succeeded
  }

/--
Pure Lean Embind `--emit-tsd` reflection engine (ZERO Node.js, ZERO Python!):
Executes `__wasm_call_ctors` (and any individual static constructor callees) inside our
Pure Lean WebAssembly interpreter with `_embind_register_*` import hooks, capturing every
registered C++ function, class (constructors, properties, instance/static methods, inheritance),
enum (with values), `value_object` (with typed fields), `value_array` (tuple elements), and constant!
-/
def extractEmbindBindings (m : WasmModule) : EmbindTsdInfo := Id.run do
  let hasEmbind := m.imports.any fun imp =>
    imp.desc.kind == .func && imp.field.startsWith "_embind_register_"
  if !hasEmbind then return {}

  let isMem64 := (m.memories[0]?.map (·.is64) |>.getD false) ||
    (m.imports.any fun imp => match imp.desc with | .memory l => l.is64 | _ => false)

  let mut importNames : Array String := #[]
  for imp in m.imports do
    if imp.desc.kind == .func then
      importNames := importNames.push imp.field

  let mut baseMem : Std.HashMap Nat UInt8 := {}
  for seg in m.datas do
    if let some offExpr := seg.offsetExpr then
      if let some base := evalConstExpr offExpr then
        let start := if base < 0 then 0 else base.toNat
        for i in [:seg.data.size] do
          baseMem := baseMem.insert (start + i) seg.data[i]!

  let mut tblMap : Std.HashMap Nat Nat := {}
  for el in m.elements do
    if let .activeFuncs offExpr fidxs := el then
      if let some base := evalConstExpr offExpr then
        let start := if base < 0 then 0 else base.toNat
        for i in [:fidxs.size] do
          tblMap := tblMap.insert (start + i) fidxs[i]!

  let memPages := match m.memories[0]? with
    | some l => l.initial
    | none =>
      match m.imports.findSome? fun imp => match imp.desc with | .memory l => some l.initial | _ => none with
      | some p => p
      | none => 256

  let mut initGlobs : Array EvalVal := #[]
  for imp in m.imports do
    match imp.desc with
    | .global vt _ => initGlobs := initGlobs.push (EvalVal.default vt)
    | _ => pure ()
  for g in m.globals do
    let v : EvalVal := match evalConstExpr g.init with
      | some iv =>
        match g.valType with
        | .i64 => .i64 (Int64.ofInt iv).toUInt64
        | _ => .i32 (Int32.ofInt iv).toUInt32
      | none => EvalVal.default g.valType
    initGlobs := initGlobs.push v

  let mut curSt : EvalState := {
    baseMem := baseMem
    memPages := memPages
    memIs64 := isMem64
    globals := initGlobs
    table := tblMap
    maxSteps := 1000000
    allowImports := true
    importNames := importNames
  }

  let nImp := m.numImportedFuncs
  -- Execute `__wasm_call_ctors` (or `_initialize` / `_start` fallback)
  let runCtorList (fnIdx : Nat) (st0 : EvalState) : EvalState := Id.run do
    match evalPureFunc m fnIdx #[] st0 with
    | some (st', _) => return st'
    | none =>
      -- Fallback: if `__wasm_call_ctors` calls multiple sub-ctors and one fails, run each direct `call` individually!
      if fnIdx >= nImp then
        if let some body := m.codes[fnIdx - nImp]? then
          let mut stCur := st0
          for ins in body.instrs do
            if let .call sub := ins then
              if let some sft := m.getFunctionType? sub then
                if sft.params.isEmpty && sft.results.isEmpty then
                  if let some (stNext, _) := evalPureFunc m sub #[] stCur then
                    stCur := stNext
          return stCur
      return st0

  if let some exp := m.getExport? "__wasm_call_ctors" then
    if exp.kind == .func then
      curSt := runCtorList exp.index curSt
  else if let some exp := m.getExport? "_initialize" then
    if exp.kind == .func then
      curSt := runCtorList exp.index curSt

  -- If still empty, scan any defined 0-arg void function that directly calls `_embind_register_*`
  if curSt.embind.isEmpty then
    for ci in [:m.codes.size] do
      let fIdx := nImp + ci
      if let some ft := m.getFunctionType? fIdx then
        if ft.params.isEmpty && ft.results.isEmpty then
          let body := m.codes[ci]!
          let callsEmbind := body.instrs.any fun ins =>
            match ins with
            | .call c | .returnCall c => c < nImp && (importNames[c]?.getD "").startsWith "_embind_register_"
            | _ => false
          if callsEmbind then
            if let some (st', _) := evalPureFunc m fIdx #[] curSt then
              curSt := st'

  return curSt.embind

end LeanEmscripten.Wasm
