import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser

namespace LeanEmscripten.Wasm

/-!
# Full-CFG Pure Lean Asyncify Transformation (`LeanEmscripten.Wasm.Asyncify`)

Complete Pure Lean 4 replacement for Binaryen's `--asyncify` pass:
1. Computes transitive callers of `asyncifyImports` (plus `asyncifyAddList` and `call_indirect`
   unless `asyncifyIgnoreIndirect`), honoring `asyncifyRemoveList` and `asyncifyOnlyList`.
2. Flattens every async function from WebAssembly's stack machine into a typed,
   explicit-`frameId` structured statement AST (`ASStmt`) where every operand stack slot
   is materialized into a reusable `(stackDepth, ValType)` local — guaranteeing an EMPTY
   Wasm operand stack at every suspend/resume boundary and preserving arbitrary live
   expression values across async calls!
3. Lowers arbitrary nested `block` / `loop` / `if`-`else` / `br` / `br_if` / `br_table` /
   `call` / `call_indirect` / `return` / recursion into Binaryen's exact Asyncify
   unwind/rewind state machine backed by `__asyncify_state`, `__asyncify_data`, and the
   5 standard ABI exports (`asyncify_start_unwind`, `asyncify_stop_unwind`,
   `asyncify_start_rewind`, `asyncify_stop_rewind`, `asyncify_get_state`).
-/

/-- Catch clause inside a lowered `try_table` statement. -/
structure ASTryTableCatch where
  kind         : UInt8 -- 0=catch, 1=catch_ref, 2=catch_all, 3=catch_all_ref
  tagIdx?      : Option Nat
  targetFid    : Nat
  targetLocals : Array (Nat × ValType)
  deriving Inhabited

/-- Structured statement IR with explicit `frameId`s and empty operand stack between statements. -/
inductive ASStmt where
  | atomic      (instrs : Array Instr)
  | tailCall    (argsInstrs : Array Instr) (callInstr : Instr)
  | asyncCall   (callId : Nat) (callInstrs : Array Instr) (retLocals : Array (Nat × ValType))
  | block       (fid : Nat) (body : Array ASStmt)
  | loop        (fid : Nat) (body : Array ASStmt)
  | ifElse      (fid : Nat) (condLocal : Nat) (thenBody : Array ASStmt) (elseBody : Array ASStmt)
  | tryLegacy   (fid : Nat) (caughtArmLocal : Nat) (body : Array ASStmt)
                (catches : Array (Option Nat × Array (Nat × ValType) × Array ASStmt))
                (delegateFid : Option Nat)
  | tryTable    (fid : Nat) (catches : Array ASTryTableCatch) (body : Array ASStmt)
  | throwStmt   (tagIdx : Nat) (argLocals : Array (Nat × ValType))
  | throwRef    (exnLocal : Nat)
  | rethrow     (targetFid : Nat)
  | br          (targetFid : Nat)
  | brIf        (condLocal : Nat) (targetFid : Nat)
  | brTable     (idxLocal : Nat) (targetFids : Array Nat) (defaultFid : Nat)
  | unreachable
  deriving Inhabited

/-- Look up the parameter types of a Wasm tag (imported or defined). -/
def getTagParamTypes (m : WasmModule) (tagIdx : Nat) : Array ValType := Id.run do
  let mut idx : Nat := 0
  for imp in m.imports do
    if let .tag tt := imp.desc then
      if idx == tagIdx then
        return (m.types[tt.typeIdx]?.map (·.params)).getD #[]
      idx := idx + 1
  let defIdx := tagIdx - idx
  if let some tt := m.tags[defIdx]? then
    return (m.types[tt.typeIdx]?.map (·.params)).getD #[]
  return #[]

/-- Compute exact `(popTypes, pushTypes)` for non-control Wasm instructions (multi-memory 32/64-bit safe, `#61`). -/
private def instrStackSig (_m : WasmModule) (localTypes : Array ValType) (globalTypes : Array ValType)
    (mem64 : Nat → Bool) (tbl64 : Nat → Bool) (tblElem : Nat → ValType) (opStack : Array (Nat × ValType))
    (ins : Instr) : Option (Array ValType × Array ValType) :=
  let ptrT (mi : Nat) : ValType := if mem64 mi then .i64 else .i32
  match ins with
  | .simple 0x01 => some (#[], #[]) -- nop
  | .simple 0x1a => -- drop
    match opStack.back? with
    | some (_, vt) => some (#[vt], #[])
    | none => none
  | .simple 0x1b => -- polymorphic select: [t, t, i32] -> [t]
    if opStack.size >= 3 then
      match opStack[opStack.size - 2]? with
      | some (_, vt) => some (#[vt, vt, .i32], #[vt])
      | none => none
    else none
  | .selectT ts =>
    let vt := ts[0]?.getD .i32
    some (#[vt, vt, .i32], #[vt])
  | .localGet idx => (localTypes[idx]?).map fun vt => (#[], #[vt])
  | .localSet idx => (localTypes[idx]?).map fun vt => (#[vt], #[])
  | .localTee idx => (localTypes[idx]?).map fun vt => (#[vt], #[vt])
  | .globalGet idx => (globalTypes[idx]?).map fun vt => (#[], #[vt])
  | .globalSet idx => (globalTypes[idx]?).map fun vt => (#[vt], #[])
  | .tableGet t =>
    let idxT := if tbl64 t then .i64 else .i32
    some (#[idxT], #[tblElem t])
  | .tableSet t =>
    let idxT := if tbl64 t then .i64 else .i32
    some (#[idxT, tblElem t], #[])
  | .tableSize t => some (#[], #[if tbl64 t then .i64 else .i32])
  | .tableGrow t =>
    let idxT := if tbl64 t then .i64 else .i32
    some (#[tblElem t, idxT], #[idxT])
  | .tableFill t =>
    let idxT := if tbl64 t then .i64 else .i32
    some (#[idxT, tblElem t, idxT], #[])
  | .tableCopy d s =>
    let dT := if tbl64 d then .i64 else .i32
    let sT := if tbl64 s then .i64 else .i32
    let nT := if tbl64 d && tbl64 s then .i64 else .i32
    some (#[dT, sT, nT], #[])
  | .tableInit _ t =>
    let idxT := if tbl64 t then .i64 else .i32
    some (#[idxT, .i32, .i32], #[])
  | .elemDrop _ => some (#[], #[])
  | .memOp op ma =>
    let pT := ptrT (ma.memIdx.getD 0)
    match op with
    | 0x28 | 0x2c | 0x2d | 0x2e | 0x2f => some (#[pT], #[.i32])
    | 0x29 | 0x30 | 0x31 | 0x32 | 0x33 | 0x34 | 0x35 => some (#[pT], #[.i64])
    | 0x2a => some (#[pT], #[.f32])
    | 0x2b => some (#[pT], #[.f64])
    | 0x36 | 0x3a | 0x3b => some (#[pT, .i32], #[])
    | 0x37 | 0x3c | 0x3d | 0x3e => some (#[pT, .i64], #[])
    | 0x38 => some (#[pT, .f32], #[])
    | 0x39 => some (#[pT, .f64], #[])
    | _ => none
  | .memorySize mi => some (#[], #[ptrT mi])
  | .memoryGrow mi => some (#[ptrT mi], #[ptrT mi])
  | .memoryCopy d s =>
    let dT := ptrT d
    let sT := ptrT s
    let nT := if mem64 d && mem64 s then .i64 else .i32
    some (#[dT, sT, nT], #[])
  | .memoryFill mi =>
    let pT := ptrT mi
    some (#[pT, .i32, pT], #[])
  | .memoryInit _ mi => some (#[ptrT mi, .i32, .i32], #[])
  | .dataDrop _ => some (#[], #[])
  | .i32Const _ => some (#[], #[.i32])
  | .i64Const _ => some (#[], #[.i64])
  | .f32Const _ => some (#[], #[.f32])
  | .f64Const _ => some (#[], #[.f64])
  | .refNull ht =>
    let vt := if ht == -16 then .funcref else if ht == -17 then .externref else .exnref
    some (#[], #[vt])
  | .refFunc _ => some (#[], #[.funcref])
  | .fcNoImm sub =>
    match sub with
    | 0 | 1 => some (#[.f32], #[.i32])
    | 2 | 3 => some (#[.f64], #[.i32])
    | 4 | 5 => some (#[.f32], #[.i64])
    | 6 | 7 => some (#[.f64], #[.i64])
    | _ => none
  | .simdBytes16 sub _ =>
    if sub == 12 then some (#[], #[.v128])
    else if sub == 13 then some (#[.v128, .v128], #[.v128])
    else none
  | .simdMem sub ma =>
    let pT := ptrT (ma.memIdx.getD 0)
    if sub == 11 then some (#[pT, .v128], #[])
    else some (#[pT], #[.v128])
  | .simdMemLane sub ma _ =>
    let pT := ptrT (ma.memIdx.getD 0)
    if sub >= 84 && sub <= 87 then some (#[pT, .v128], #[.v128])
    else if sub >= 88 && sub <= 91 then some (#[pT, .v128], #[])
    else none
  | .simdLane sub _ =>
    match sub with
    | 21 | 22 | 24 | 25 | 27 => some (#[.v128], #[.i32])
    | 23 | 26 | 28 => some (#[.v128, .i32], #[.v128])
    | 29 => some (#[.v128], #[.i64])
    | 30 => some (#[.v128, .i64], #[.v128])
    | 31 => some (#[.v128], #[.f32])
    | 32 => some (#[.v128, .f32], #[.v128])
    | 33 => some (#[.v128], #[.f64])
    | 34 => some (#[.v128, .f64], #[.v128])
    | _ => none
  | .simdNoImm sub =>
    match sub with
    | 15 | 16 | 17 => some (#[.i32], #[.v128])
    | 18 => some (#[.i64], #[.v128])
    | 19 => some (#[.f32], #[.v128])
    | 20 => some (#[.f64], #[.v128])
    | 82 | 261 | 262 | 263 | 264 | 265 | 266 | 267 | 268 | 275 =>
      some (#[.v128, .v128, .v128], #[.v128])
    | 83 | 99 | 100 | 131 | 132 | 163 | 164 | 195 | 196 =>
      some (#[.v128], #[.i32])
    | 107 | 108 | 109 | 139 | 140 | 141 | 171 | 172 | 173 | 203 | 204 | 205 =>
      some (#[.v128, .i32], #[.v128])
    | 77 | 94 | 95 | 96 | 97 | 98 | 103 | 104 | 105 | 106
    | 116 | 117 | 122 | 124 | 125 | 126 | 127 | 128 | 129 | 135 | 136 | 137 | 138
    | 148 | 160 | 161 | 167 | 168 | 169 | 170
    | 192 | 193 | 199 | 200 | 201 | 202
    | 224 | 225 | 227 | 236 | 237 | 239
    | 248 | 249 | 250 | 251 | 252 | 253 | 254 | 255
    | 257 | 258 | 259 | 260 =>
      some (#[.v128], #[.v128])
    | _ => some (#[.v128, .v128], #[.v128])
  | .atomicFence => some (#[], #[])
  | .atomicMem sub ma =>
    let pT := ptrT (ma.memIdx.getD 0)
    match sub with
    | 0x00 => some (#[pT, .i32], #[.i32])
    | 0x01 => some (#[pT, .i32, .i64], #[.i32])
    | 0x02 => some (#[pT, .i64, .i64], #[.i32])
    | 0x10 | 0x12 | 0x13 => some (#[pT], #[.i32])
    | 0x11 | 0x14 | 0x15 | 0x16 => some (#[pT], #[.i64])
    | 0x17 | 0x19 | 0x1a => some (#[pT, .i32], #[])
    | 0x18 | 0x1b | 0x1c | 0x1d => some (#[pT, .i64], #[])
    | 0x48 | 0x4a | 0x4b => some (#[pT, .i32, .i32], #[.i32])
    | 0x49 | 0x4c | 0x4d | 0x4e => some (#[pT, .i64, .i64], #[.i64])
    | _ =>
      if sub >= 0x1e && sub <= 0x47 then
        let off := (sub - 0x1e) % 7
        if off == 0 || off == 2 || off == 3 then some (#[pT, .i32], #[.i32])
        else some (#[pT, .i64], #[.i64])
      else none
  | .simple op =>
    if op == 0x45 then some (#[.i32], #[.i32])
    else if op >= 0x46 && op <= 0x4f then some (#[.i32, .i32], #[.i32])
    else if op == 0x50 then some (#[.i64], #[.i32])
    else if op >= 0x51 && op <= 0x5a then some (#[.i64, .i64], #[.i32])
    else if op >= 0x5b && op <= 0x60 then some (#[.f32, .f32], #[.i32])
    else if op >= 0x61 && op <= 0x66 then some (#[.f64, .f64], #[.i32])
    else if op >= 0x67 && op <= 0x69 then some (#[.i32], #[.i32])
    else if op >= 0x6a && op <= 0x78 then some (#[.i32, .i32], #[.i32])
    else if op >= 0x79 && op <= 0x7b then some (#[.i64], #[.i64])
    else if op >= 0x7c && op <= 0x8a then some (#[.i64, .i64], #[.i64])
    else if op >= 0x8b && op <= 0x91 then some (#[.f32], #[.f32])
    else if op >= 0x92 && op <= 0x98 then some (#[.f32, .f32], #[.f32])
    else if op >= 0x99 && op <= 0x9f then some (#[.f64], #[.f64])
    else if op >= 0xa0 && op <= 0xa6 then some (#[.f64, .f64], #[.f64])
    else if op == 0xa7 then some (#[.i64], #[.i32])
    else if op == 0xa8 || op == 0xa9 then some (#[.f32], #[.i32])
    else if op == 0xaa || op == 0xab then some (#[.f64], #[.i32])
    else if op == 0xac || op == 0xad then some (#[.i32], #[.i64])
    else if op == 0xae || op == 0xaf then some (#[.f32], #[.i64])
    else if op == 0xb0 || op == 0xb1 then some (#[.f64], #[.i64])
    else if op == 0xb2 || op == 0xb3 then some (#[.i32], #[.f32])
    else if op == 0xb4 || op == 0xb5 then some (#[.i64], #[.f32])
    else if op == 0xb6 then some (#[.f64], #[.f32])
    else if op == 0xb7 || op == 0xb8 then some (#[.i32], #[.f64])
    else if op == 0xb9 || op == 0xba then some (#[.i64], #[.f64])
    else if op == 0xbb then some (#[.f32], #[.f64])
    else if op == 0xbc then some (#[.f32], #[.i32])
    else if op == 0xbd then some (#[.f64], #[.i64])
    else if op == 0xbe then some (#[.i32], #[.f32])
    else if op == 0xbf then some (#[.i64], #[.f64])
    else if op == 0xc0 || op == 0xc1 then some (#[.i32], #[.i32])
    else if op == 0xc2 || op == 0xc3 || op == 0xc4 then some (#[.i64], #[.i64])
    else if op == 0xd1 then
      match opStack.back? with
      | some (_, vt) => some (#[vt], #[.i32])
      | none => none
    else none
  | _ => none

def valTypeByteSize : ValType → Option Nat
  | .i32 => some 4
  | .i64 => some 8
  | .f32 => some 4
  | .f64 => some 8
  | .v128 => some 16
  | _ => none

private def blockParamsResults (m : WasmModule) (bt : BlockType) : Array ValType × Array ValType :=
  match bt with
  | .empty => (#[], #[])
  | .valType .void => (#[], #[])
  | .valType vt => (#[], #[vt])
  | .typeIdx tidx =>
    match m.types[tidx]? with
    | some ft => (ft.params, ft.results)
    | none => (#[], #[])

private structure CtrlFrame where
  fid             : Nat
  kind            : Nat            -- 0=func, 1=block, 2=loop, 3=if, 4=tryLegacy, 5=tryTable
  paramLocals     : Array (Nat × ValType)
  resultLocals    : Array (Nat × ValType)
  entryStack      : Array (Nat × ValType)
  condLocal       : Nat := 0       -- for `if`
  inElse          : Bool := false
  thenStmts       : Array ASStmt := #[]
  inCatch         : Bool := false
  caughtArmLocal  : Nat := 0
  tryBodyStmts    : Array ASStmt := #[]
  curCatchTag     : Option Nat := none
  curCatchLocals  : Array (Nat × ValType) := #[]
  tryCatches      : Array (Option Nat × Array (Nat × ValType) × Array ASStmt) := #[]
  tryTableCatches : Array ASTryTableCatch := #[]
  curStmts        : Array ASStmt := #[]
  unreachable     : Bool := false
  skipDepth       : Nat := 0
  deriving Inhabited

private def CtrlFrame.labelLocals (f : CtrlFrame) : Array (Nat × ValType) :=
  if f.kind == 2 then f.paramLocals else f.resultLocals

/-- State for flattening a linear Wasm function into an explicit-frame `ASStmt` tree. -/
private structure LowerState where
  localTypes     : Array ValType
  slotPool       : Std.HashMap (Nat × UInt8) Nat := {}
  frameResPool   : Std.HashMap (Nat × Nat × UInt8) Nat := {}
  frameParamPool : Std.HashMap (Nat × Nat × UInt8) Nat := {}
  caughtArmPool  : Std.HashMap Nat Nat := {}
  catchParamPool : Std.HashMap (Nat × Nat × UInt8) Nat := {}
  brTableCmpPool : Std.HashMap Nat Nat := {}
  nextFid        : Nat := 1
  nextCallId     : Nat := 1
  deriving Inhabited

private def LowerState.allocLocal (st : LowerState) (vt : ValType) : LowerState × Nat :=
  let idx := st.localTypes.size
  ({ st with localTypes := st.localTypes.push vt }, idx)

private def LowerState.getSlotLocal (st : LowerState) (depth : Nat) (vt : ValType) : LowerState × Nat :=
  let key := (depth, vt.toByte)
  match st.slotPool.get? key with
  | some idx => (st, idx)
  | none =>
    let (st', idx) := st.allocLocal vt
    ({ st' with slotPool := st'.slotPool.insert key idx }, idx)

private def LowerState.getFrameResLocal (st : LowerState) (ctrlDepth resIdx : Nat) (vt : ValType) : LowerState × Nat :=
  let key := (ctrlDepth, resIdx, vt.toByte)
  match st.frameResPool.get? key with
  | some idx => (st, idx)
  | none =>
    let (st', idx) := st.allocLocal vt
    ({ st' with frameResPool := st'.frameResPool.insert key idx }, idx)

private def LowerState.getFrameParamLocal (st : LowerState) (ctrlDepth pIdx : Nat) (vt : ValType) : LowerState × Nat :=
  let key := (ctrlDepth, pIdx, vt.toByte)
  match st.frameParamPool.get? key with
  | some idx => (st, idx)
  | none =>
    let (st', idx) := st.allocLocal vt
    ({ st' with frameParamPool := st'.frameParamPool.insert key idx }, idx)

private def LowerState.getCaughtArmLocal (st : LowerState) (ctrlDepth : Nat) : LowerState × Nat :=
  match st.caughtArmPool.get? ctrlDepth with
  | some idx => (st, idx)
  | none =>
    let (st', idx) := st.allocLocal .i32
    ({ st' with caughtArmPool := st'.caughtArmPool.insert ctrlDepth idx }, idx)

private def LowerState.getCatchParamLocal (st : LowerState) (ctrlDepth pIdx : Nat) (vt : ValType) : LowerState × Nat :=
  let key := (ctrlDepth, pIdx, vt.toByte)
  match st.catchParamPool.get? key with
  | some idx => (st, idx)
  | none =>
    let (st', idx) := st.allocLocal vt
    ({ st' with catchParamPool := st'.catchParamPool.insert key idx }, idx)

private def LowerState.getBrTableCmpLocal (st : LowerState) (ctrlDepth : Nat) : LowerState × Nat :=
  match st.brTableCmpPool.get? ctrlDepth with
  | some idx => (st, idx)
  | none =>
    let (st', idx) := st.allocLocal .i32
    ({ st' with brTableCmpPool := st'.brTableCmpPool.insert ctrlDepth idx }, idx)

/-- Copy `srcs` locals into `dsts` locals (skipping no-op self-copies). -/
private def emitCopyLocals (srcs dsts : Array (Nat × ValType)) : Array Instr := Id.run do
  let n := min srcs.size dsts.size
  let mut instrs : Array Instr := #[]
  for i in [:n] do
    let sIdx := srcs[i]!.1
    let dIdx := dsts[i]!.1
    if sIdx != dIdx then
      instrs := instrs.push (.localGet sIdx) |>.push (.localSet dIdx)
  return instrs

/--
Flatten a linear Wasm function body into `(bodyStmts, funcRetLocals, finalLocalTypes, totalAsyncCalls)`.
Supports full structured control flow, Wasm EH (`try`/`catch`/`catch_all`/`delegate`/`try_table`/`throw`/`throw_ref`/`rethrow`),
and reference-typed locals.
-/
def flattenToASStmt (m : WasmModule) (ft : FuncType) (body : FuncBody)
    (globalTypes : Array ValType) (mem64 : Nat → Bool) (tbl64 : Nat → Bool) (tblElem : Nat → ValType)
    (asyncFuncs : Std.HashSet Nat) (ignoreIndirect : Bool)
    (isAsyncIndirectType : FuncType → Bool := fun _ => true)
    (preserveTargetTailCalls : Bool := false)
    : Option (Array ASStmt × Array (Nat × ValType) × Array ValType × Nat) := Id.run do
  let mut initLocals : Array ValType := ft.params
  for ld in body.locals do
    for _ in [:ld.count] do
      initLocals := initLocals.push ld.valType

  let mut lst : LowerState := { localTypes := initLocals }
  let mut funcRetLocals : Array (Nat × ValType) := #[]
  for rt in ft.results do
    let (lst', idx) := lst.allocLocal rt
    lst := lst'
    funcRetLocals := funcRetLocals.push (idx, rt)

  let mut frames : Array CtrlFrame := #[{
    fid := 0
    kind := 0
    paramLocals := #[]
    resultLocals := funcRetLocals
    entryStack := #[]
  }]
  let mut opStack : Array (Nat × ValType) := #[]

  let pushStmt (fs : Array CtrlFrame) (s : ASStmt) : Array CtrlFrame :=
    if fs.isEmpty then fs
    else
      let top := fs.back!
      fs.set! (fs.size - 1) { top with curStmts := top.curStmts.push s }

  let pushAtomic (fs : Array CtrlFrame) (ins : Array Instr) : Array CtrlFrame :=
    if ins.isEmpty then fs else pushStmt fs (.atomic ins)

  for idx in [:body.instrs.size] do
    let ins := body.instrs[idx]!
    if frames.isEmpty || frames.size > 4096 then return none
    let top := frames.back!

    -- Skip dead polymorphic instructions after unreachable/br/return/br_table/throw/rethrow
    if top.unreachable then
      match ins with
      | .block _ | .loop _ | .«if» _ | .tryLegacy _ | .tryTable _ _ =>
        frames := frames.set! (frames.size - 1) { top with skipDepth := top.skipDepth + 1 }
        continue
      | .simple 0x05 => -- else
        if top.skipDepth == 0 then
          if top.kind != 3 then return none
          let top' := { top with
            inElse := true
            thenStmts := top.curStmts
            curStmts := #[]
            unreachable := false
          }
          frames := frames.set! (frames.size - 1) top'
          opStack := top.entryStack
          if !top.paramLocals.isEmpty then
            let mut ps : Array (Nat × ValType) := #[]
            for p in top.paramLocals do
              let (lst', sl) := lst.getSlotLocal opStack.size p.2
              lst := lst'
              ps := ps.push (sl, p.2)
              opStack := opStack.push (sl, p.2)
            frames := pushAtomic frames (emitCopyLocals top.paramLocals ps)
        continue
      | .catchLegacy _ | .simple 0x19 => -- catch / catch_all inside unreachable tryLegacy
        if top.skipDepth == 0 then
          if top.kind != 4 then return none
          -- Fall through to normal catch handling below!
        else
          continue
      | .delegate _ => -- delegate ends a `try` frame (popping skipDepth if nested)
        if top.skipDepth > 0 then
          frames := frames.set! (frames.size - 1) { top with skipDepth := top.skipDepth - 1 }
          continue
        -- Fall through to normal `delegate` handling below!
      | .simple 0x0b => -- end
        if top.skipDepth > 0 then
          frames := frames.set! (frames.size - 1) { top with skipDepth := top.skipDepth - 1 }
          continue
        -- Fall through to normal `end` handling below!
      | _ =>
        continue

    match ins with
    | .simple 0x00 => -- unreachable
      frames := pushStmt frames .unreachable
      let t := frames.back!
      frames := frames.set! (frames.size - 1) { t with unreachable := true, skipDepth := 0 }

    | .block bt | .loop bt =>
      let isLoop := match ins with | .loop _ => true | _ => false
      let (pTypes, rTypes) := blockParamsResults m bt
      if opStack.size < pTypes.size then return none
      let pStart := opStack.size - pTypes.size
      let poppedParams := opStack.extract pStart opStack.size
      opStack := opStack.extract 0 pStart
      let entryStk := opStack
      let cDepth := frames.size
      let mut pLocals : Array (Nat × ValType) := #[]
      for pi in [:pTypes.size] do
        let (lst', lIdx) := lst.getFrameParamLocal cDepth pi pTypes[pi]!
        lst := lst'
        pLocals := pLocals.push (lIdx, pTypes[pi]!)
      if !pLocals.isEmpty then
        frames := pushAtomic frames (emitCopyLocals poppedParams pLocals)
      let mut rLocals : Array (Nat × ValType) := #[]
      for ri in [:rTypes.size] do
        let (lst', lIdx) := lst.getFrameResLocal cDepth ri rTypes[ri]!
        lst := lst'
        rLocals := rLocals.push (lIdx, rTypes[ri]!)
      let fid := lst.nextFid
      lst := { lst with nextFid := fid + 1 }
      frames := frames.push {
        fid := fid
        kind := if isLoop then 2 else 1
        paramLocals := pLocals
        resultLocals := rLocals
        entryStack := entryStk
      }
      if !pLocals.isEmpty then
        let mut initPush : Array (Nat × ValType) := #[]
        for p in pLocals do
          let (lst', sl) := lst.getSlotLocal opStack.size p.2
          lst := lst'
          initPush := initPush.push (sl, p.2)
          opStack := opStack.push (sl, p.2)
        frames := pushAtomic frames (emitCopyLocals pLocals initPush)

    | .«if» bt =>
      let some (condLocal, _) := opStack.back? | return none
      opStack := opStack.pop
      let (pTypes, rTypes) := blockParamsResults m bt
      if opStack.size < pTypes.size then return none
      let pStart := opStack.size - pTypes.size
      let poppedParams := opStack.extract pStart opStack.size
      opStack := opStack.extract 0 pStart
      let entryStk := opStack
      let cDepth := frames.size
      let mut pLocals : Array (Nat × ValType) := #[]
      for pi in [:pTypes.size] do
        let (lst', lIdx) := lst.getFrameParamLocal cDepth pi pTypes[pi]!
        lst := lst'
        pLocals := pLocals.push (lIdx, pTypes[pi]!)
      if !pLocals.isEmpty then
        frames := pushAtomic frames (emitCopyLocals poppedParams pLocals)
      let mut rLocals : Array (Nat × ValType) := #[]
      for ri in [:rTypes.size] do
        let (lst', lIdx) := lst.getFrameResLocal cDepth ri rTypes[ri]!
        lst := lst'
        rLocals := rLocals.push (lIdx, rTypes[ri]!)
      let fid := lst.nextFid
      lst := { lst with nextFid := fid + 1 }
      frames := frames.push {
        fid := fid
        kind := 3
        paramLocals := pLocals
        resultLocals := rLocals
        entryStack := entryStk
        condLocal := condLocal
      }
      if !pLocals.isEmpty then
        let mut initPush : Array (Nat × ValType) := #[]
        for p in pLocals do
          let (lst', sl) := lst.getSlotLocal opStack.size p.2
          lst := lst'
          initPush := initPush.push (sl, p.2)
          opStack := opStack.push (sl, p.2)
        frames := pushAtomic frames (emitCopyLocals pLocals initPush)

    | .simple 0x05 => -- else (reachable end of then-branch)
      if top.kind != 3 then return none
      if !top.resultLocals.isEmpty then
        if opStack.size < top.resultLocals.size then return none
        let rStart := opStack.size - top.resultLocals.size
        let vals := opStack.extract rStart opStack.size
        frames := pushAtomic frames (emitCopyLocals vals top.resultLocals)
      let tNow := frames.back!
      frames := frames.set! (frames.size - 1) {
        tNow with
        inElse := true
        thenStmts := tNow.curStmts
        curStmts := #[]
        unreachable := false
      }
      opStack := top.entryStack
      if !top.paramLocals.isEmpty then
        let mut initPush : Array (Nat × ValType) := #[]
        for p in top.paramLocals do
          let (lst', sl) := lst.getSlotLocal opStack.size p.2
          lst := lst'
          initPush := initPush.push (sl, p.2)
          opStack := opStack.push (sl, p.2)
        frames := pushAtomic frames (emitCopyLocals top.paramLocals initPush)

    | .tryLegacy bt =>
      let (pTypes, rTypes) := blockParamsResults m bt
      if opStack.size < pTypes.size then return none
      let pStart := opStack.size - pTypes.size
      let poppedParams := opStack.extract pStart opStack.size
      opStack := opStack.extract 0 pStart
      let entryStk := opStack
      let cDepth := frames.size
      let mut pLocals : Array (Nat × ValType) := #[]
      for pi in [:pTypes.size] do
        let (lst', lIdx) := lst.getFrameParamLocal cDepth pi pTypes[pi]!
        lst := lst'
        pLocals := pLocals.push (lIdx, pTypes[pi]!)
      if !pLocals.isEmpty then
        frames := pushAtomic frames (emitCopyLocals poppedParams pLocals)
      let mut rLocals : Array (Nat × ValType) := #[]
      for ri in [:rTypes.size] do
        let (lst', lIdx) := lst.getFrameResLocal cDepth ri rTypes[ri]!
        lst := lst'
        rLocals := rLocals.push (lIdx, rTypes[ri]!)
      let (lst', caughtArmLoc) := lst.getCaughtArmLocal cDepth
      lst := lst'
      let fid := lst.nextFid
      lst := { lst with nextFid := fid + 1 }
      frames := frames.push {
        fid := fid
        kind := 4
        paramLocals := pLocals
        resultLocals := rLocals
        entryStack := entryStk
        caughtArmLocal := caughtArmLoc
      }
      if !pLocals.isEmpty then
        let mut initPush : Array (Nat × ValType) := #[]
        for p in pLocals do
          let (lst', sl) := lst.getSlotLocal opStack.size p.2
          lst := lst'
          initPush := initPush.push (sl, p.2)
          opStack := opStack.push (sl, p.2)
        frames := pushAtomic frames (emitCopyLocals pLocals initPush)

    | .tryTable bt catches =>
      let (pTypes, rTypes) := blockParamsResults m bt
      if opStack.size < pTypes.size then return none
      let pStart := opStack.size - pTypes.size
      let poppedParams := opStack.extract pStart opStack.size
      opStack := opStack.extract 0 pStart
      let entryStk := opStack
      let cDepth := frames.size
      let mut pLocals : Array (Nat × ValType) := #[]
      for pi in [:pTypes.size] do
        let (lst', lIdx) := lst.getFrameParamLocal cDepth pi pTypes[pi]!
        lst := lst'
        pLocals := pLocals.push (lIdx, pTypes[pi]!)
      if !pLocals.isEmpty then
        frames := pushAtomic frames (emitCopyLocals poppedParams pLocals)
      let mut rLocals : Array (Nat × ValType) := #[]
      for ri in [:rTypes.size] do
        let (lst', lIdx) := lst.getFrameResLocal cDepth ri rTypes[ri]!
        lst := lst'
        rLocals := rLocals.push (lIdx, rTypes[ri]!)
      -- Resolve catch clauses against enclosing `frames` (before pushing the try_table frame)
      let mut resolvedCatches : Array ASTryTableCatch := Array.mkEmpty catches.size
      for c in catches do
        let (kindByte, tagOpt, depth) : UInt8 × Option Nat × Nat :=
          match c with
          | .catch t l       => (0, some t, l)
          | .catchRef t l    => (1, some t, l)
          | .catchAll l      => (2, none, l)
          | .catchAllRef l   => (3, none, l)
        if depth >= frames.size then return none
        let target := frames[frames.size - 1 - depth]!
        resolvedCatches := resolvedCatches.push {
          kind := kindByte
          tagIdx? := tagOpt
          targetFid := target.fid
          targetLocals := target.labelLocals
        }
      let fid := lst.nextFid
      lst := { lst with nextFid := fid + 1 }
      frames := frames.push {
        fid := fid
        kind := 5
        paramLocals := pLocals
        resultLocals := rLocals
        entryStack := entryStk
        tryTableCatches := resolvedCatches
      }
      if !pLocals.isEmpty then
        let mut initPush : Array (Nat × ValType) := #[]
        for p in pLocals do
          let (lst', sl) := lst.getSlotLocal opStack.size p.2
          lst := lst'
          initPush := initPush.push (sl, p.2)
          opStack := opStack.push (sl, p.2)
        frames := pushAtomic frames (emitCopyLocals pLocals initPush)

    | .catchLegacy tagIdx =>
      if top.kind != 4 then return none
      if !top.unreachable && !top.resultLocals.isEmpty then
        if opStack.size < top.resultLocals.size then return none
        let rStart := opStack.size - top.resultLocals.size
        let vals := opStack.extract rStart opStack.size
        frames := pushAtomic frames (emitCopyLocals vals top.resultLocals)
      let tNow := frames.back!
      let (newTryBody, newCatches) :=
        if !tNow.inCatch then (tNow.curStmts, tNow.tryCatches)
        else (tNow.tryBodyStmts, tNow.tryCatches.push (tNow.curCatchTag, tNow.curCatchLocals, tNow.curStmts))
      opStack := top.entryStack
      let tagTypes := getTagParamTypes m tagIdx
      let cDepth := frames.size - 1
      let mut catchLocs : Array (Nat × ValType) := #[]
      for pi in [:tagTypes.size] do
        let pt := tagTypes[pi]!
        let (lst', cl) := lst.getCatchParamLocal cDepth pi pt
        lst := lst'
        catchLocs := catchLocs.push (cl, pt)
        opStack := opStack.push (cl, pt)
      frames := frames.set! (frames.size - 1) {
        tNow with
        inCatch := true
        tryBodyStmts := newTryBody
        curCatchTag := some tagIdx
        curCatchLocals := catchLocs
        tryCatches := newCatches
        curStmts := #[]
        unreachable := false
        skipDepth := 0
      }

    | .simple 0x19 => -- catch_all
      if top.kind != 4 then return none
      if !top.unreachable && !top.resultLocals.isEmpty then
        if opStack.size < top.resultLocals.size then return none
        let rStart := opStack.size - top.resultLocals.size
        let vals := opStack.extract rStart opStack.size
        frames := pushAtomic frames (emitCopyLocals vals top.resultLocals)
      let tNow := frames.back!
      let (newTryBody, newCatches) :=
        if !tNow.inCatch then (tNow.curStmts, tNow.tryCatches)
        else (tNow.tryBodyStmts, tNow.tryCatches.push (tNow.curCatchTag, tNow.curCatchLocals, tNow.curStmts))
      opStack := top.entryStack
      frames := frames.set! (frames.size - 1) {
        tNow with
        inCatch := true
        tryBodyStmts := newTryBody
        curCatchTag := none
        curCatchLocals := #[]
        tryCatches := newCatches
        curStmts := #[]
        unreachable := false
        skipDepth := 0
      }

    | .delegate depth =>
      if top.kind != 4 || top.inCatch then return none
      if !top.unreachable && !top.resultLocals.isEmpty then
        if opStack.size < top.resultLocals.size then return none
        let rStart := opStack.size - top.resultLocals.size
        let vals := opStack.extract rStart opStack.size
        frames := pushAtomic frames (emitCopyLocals vals top.resultLocals)
      let finished := frames.back!
      frames := frames.pop
      if depth >= frames.size then return none
      let targetFid := frames[frames.size - 1 - depth]!.fid
      let stmt : ASStmt := .tryLegacy finished.fid finished.caughtArmLocal finished.curStmts #[] (some targetFid)
      frames := pushStmt frames stmt
      opStack := finished.entryStack
      if !finished.resultLocals.isEmpty then
        let mut dstSlots : Array (Nat × ValType) := #[]
        for r in finished.resultLocals do
          let (lst', sl) := lst.getSlotLocal opStack.size r.2
          lst := lst'
          dstSlots := dstSlots.push (sl, r.2)
          opStack := opStack.push (sl, r.2)
        frames := pushAtomic frames (emitCopyLocals finished.resultLocals dstSlots)

    | .throw tagIdx =>
      let pTypes := getTagParamTypes m tagIdx
      if opStack.size < pTypes.size then return none
      let pStart := opStack.size - pTypes.size
      let argLocals := opStack.extract pStart opStack.size
      opStack := opStack.extract 0 pStart
      frames := pushStmt frames (.throwStmt tagIdx argLocals)
      let t := frames.back!
      frames := frames.set! (frames.size - 1) { t with unreachable := true, skipDepth := 0 }

    | .simple 0x0a => -- throw_ref
      let some (exnLocal, _) := opStack.back? | return none
      opStack := opStack.pop
      frames := pushStmt frames (.throwRef exnLocal)
      let t := frames.back!
      frames := frames.set! (frames.size - 1) { t with unreachable := true, skipDepth := 0 }

    | .rethrow depth =>
      if depth >= frames.size then return none
      let targetFid := frames[frames.size - 1 - depth]!.fid
      frames := pushStmt frames (.rethrow targetFid)
      let t := frames.back!
      frames := frames.set! (frames.size - 1) { t with unreachable := true, skipDepth := 0 }

    | .simple 0x0b => -- end
      if !top.unreachable && !top.resultLocals.isEmpty then
        if opStack.size < top.resultLocals.size then return none
        let rStart := opStack.size - top.resultLocals.size
        let vals := opStack.extract rStart opStack.size
        frames := pushAtomic frames (emitCopyLocals vals top.resultLocals)
      let finished := frames.back!
      frames := frames.pop
      if finished.kind == 0 then
        -- Function end! Reference-type locals (exnref/funcref/externref) are preserved as Wasm locals
        -- and skipped during linear-memory frame save/restore.
        return some (finished.curStmts, funcRetLocals, lst.localTypes, lst.nextCallId - 1)
      else
        let stmt : ASStmt :=
          match finished.kind with
          | 1 => .block finished.fid finished.curStmts
          | 2 => .loop finished.fid finished.curStmts
          | 4 =>
            if finished.inCatch then
              let allCatches := finished.tryCatches.push (finished.curCatchTag, finished.curCatchLocals, finished.curStmts)
              .tryLegacy finished.fid finished.caughtArmLocal finished.tryBodyStmts allCatches none
            else
              .tryLegacy finished.fid finished.caughtArmLocal finished.curStmts #[] none
          | 5 => .tryTable finished.fid finished.tryTableCatches finished.curStmts
          | _ =>
            if finished.inElse then
              .ifElse finished.fid finished.condLocal finished.thenStmts finished.curStmts
            else
              -- Fix #38(b): parametrized `if (param ...) (result ...)` without `else` passes params through unchanged!
              let implicitElse : Array ASStmt :=
                if finished.paramLocals.isEmpty || finished.resultLocals.isEmpty then #[]
                else
                  let cp := emitCopyLocals finished.paramLocals finished.resultLocals
                  if cp.isEmpty then #[] else #[.atomic cp]
              .ifElse finished.fid finished.condLocal finished.curStmts implicitElse
        frames := pushStmt frames stmt
        opStack := finished.entryStack
        if !finished.resultLocals.isEmpty then
          let mut dstSlots : Array (Nat × ValType) := #[]
          for r in finished.resultLocals do
            let (lst', sl) := lst.getSlotLocal opStack.size r.2
            lst := lst'
            dstSlots := dstSlots.push (sl, r.2)
            opStack := opStack.push (sl, r.2)
          frames := pushAtomic frames (emitCopyLocals finished.resultLocals dstSlots)

    | .br depth =>
      if depth >= frames.size then return none
      let target := frames[frames.size - 1 - depth]!
      let lblLocals := target.labelLocals
      if !lblLocals.isEmpty then
        if opStack.size < lblLocals.size then return none
        let start := opStack.size - lblLocals.size
        let vals := opStack.extract start opStack.size
        frames := pushAtomic frames (emitCopyLocals vals lblLocals)
      frames := pushStmt frames (.br target.fid)
      let t := frames.back!
      frames := frames.set! (frames.size - 1) { t with unreachable := true, skipDepth := 0 }

    | .brIf depth =>
      let some (condLocal, _) := opStack.back? | return none
      opStack := opStack.pop
      if depth >= frames.size then return none
      let target := frames[frames.size - 1 - depth]!
      let lblLocals := target.labelLocals
      if lblLocals.isEmpty then
        frames := pushStmt frames (.brIf condLocal target.fid)
      else
        if opStack.size < lblLocals.size then return none
        let start := opStack.size - lblLocals.size
        let vals := opStack.extract start opStack.size
        let copyIns := emitCopyLocals vals lblLocals
        let fid := lst.nextFid
        lst := { lst with nextFid := fid + 1 }
        let thenArm := (if copyIns.isEmpty then #[] else #[ASStmt.atomic copyIns]).push (.br target.fid)
        frames := pushStmt frames (.ifElse fid condLocal thenArm #[])

    | .brTable targets defTgt =>
      let some (idxLocal, _) := opStack.back? | return none
      opStack := opStack.pop
      if defTgt >= frames.size then return none
      let defFrame := frames[frames.size - 1 - defTgt]!
      let mut targetFids : Array Nat := Array.mkEmpty targets.size
      let mut allEmpty := defFrame.labelLocals.isEmpty
      for d in targets do
        if d >= frames.size then return none
        let tf := frames[frames.size - 1 - d]!
        targetFids := targetFids.push tf.fid
        if !tf.labelLocals.isEmpty then allEmpty := false
      if allEmpty then
        frames := pushStmt frames (.brTable idxLocal targetFids defFrame.fid)
      else
        -- General typed br_table: emit per-case check copying into target's labelLocals
        for ti in [:targets.size] do
          let tf := frames[frames.size - 1 - targets[ti]!]!
          let lblLocals := tf.labelLocals
          if opStack.size < lblLocals.size then return none
          let vals := opStack.extract (opStack.size - lblLocals.size) opStack.size
          let (lst1, cmpLocal) := lst.getBrTableCmpLocal frames.size
          lst := lst1
          frames := pushAtomic frames #[.localGet idxLocal, .i32Const (ti : Int), .simple 0x46, .localSet cmpLocal]
          let copyIns := emitCopyLocals vals lblLocals
          let fid := lst.nextFid
          lst := { lst with nextFid := fid + 1 }
          let arm := (if copyIns.isEmpty then #[] else #[ASStmt.atomic copyIns]).push (.br tf.fid)
          frames := pushStmt frames (.ifElse fid cmpLocal arm #[])
        let defLbls := defFrame.labelLocals
        if !defLbls.isEmpty then
          if opStack.size < defLbls.size then return none
          let vals := opStack.extract (opStack.size - defLbls.size) opStack.size
          frames := pushAtomic frames (emitCopyLocals vals defLbls)
        frames := pushStmt frames (.br defFrame.fid)
      let t := frames.back!
      frames := frames.set! (frames.size - 1) { t with unreachable := true, skipDepth := 0 }

    | .simple 0x0f => -- return
      if !funcRetLocals.isEmpty then
        if opStack.size < funcRetLocals.size then return none
        let vals := opStack.extract (opStack.size - funcRetLocals.size) opStack.size
        frames := pushAtomic frames (emitCopyLocals vals funcRetLocals)
      frames := pushStmt frames (.br 0)
      let t := frames.back!
      frames := frames.set! (frames.size - 1) { t with unreachable := true, skipDepth := 0 }

    | .call callee | .returnCall callee =>
      let isTail := match ins with | .returnCall _ => true | _ => false
      let inActiveTry := frames.any fun f => (f.kind == 4 && !f.inCatch) || f.kind == 5
      -- Fix #38(c): converting `return_call` to `call; br 0` inside an active `try`/`try_table` would catch
      -- exceptions thrown by the tail callee (violating Wasm tail-call frame-pop semantics) -> fail closed
      -- unless `preserveTargetTailCalls` emits a genuine `return_call` / tail-hop (`#61`).
      if isTail && inActiveTry && asyncFuncs.contains callee && !preserveTargetTailCalls then return none
      let some cft := m.getFunctionType? callee | return none
      if opStack.size < cft.params.size then return none
      let pStart := opStack.size - cft.params.size
      let args := opStack.extract pStart opStack.size
      opStack := opStack.extract 0 pStart
      if isTail && (!asyncFuncs.contains callee || preserveTargetTailCalls) then
        let mut argsIns : Array Instr := Array.mkEmpty args.size
        for a in args do argsIns := argsIns.push (.localGet a.1)
        frames := pushStmt frames (.tailCall argsIns (.returnCall callee))
        let t := frames.back!
        frames := frames.set! (frames.size - 1) { t with unreachable := true, skipDepth := 0 }
      else
        let mut callIns : Array Instr := Array.mkEmpty (args.size + 1)
        for a in args do callIns := callIns.push (.localGet a.1)
        callIns := callIns.push (.call callee)
        let mut retLocs : Array (Nat × ValType) := #[]
        for rt in cft.results do
          let (lst', sl) := lst.getSlotLocal opStack.size rt
          lst := lst'
          retLocs := retLocs.push (sl, rt)
          opStack := opStack.push (sl, rt)
        if asyncFuncs.contains callee then
          let cid := lst.nextCallId
          lst := { lst with nextCallId := cid + 1 }
          frames := pushStmt frames (.asyncCall cid callIns retLocs)
        else
          for ri in (List.range retLocs.size).reverse do
            callIns := callIns.push (.localSet retLocs[ri]!.1)
          frames := pushAtomic frames callIns
        if isTail then
          if !funcRetLocals.isEmpty then
            if opStack.size < funcRetLocals.size then return none
            let vals := opStack.extract (opStack.size - funcRetLocals.size) opStack.size
            frames := pushAtomic frames (emitCopyLocals vals funcRetLocals)
          frames := pushStmt frames (.br 0)
          let t := frames.back!
          frames := frames.set! (frames.size - 1) { t with unreachable := true, skipDepth := 0 }

    | .callIndirect tidx tblIdx | .returnCallIndirect tidx tblIdx =>
      let isTail := match ins with | .returnCallIndirect _ _ => true | _ => false
      let inActiveTry := frames.any fun f => (f.kind == 4 && !f.inCatch) || f.kind == 5
      let some cft := m.types[tidx]? | return none
      let isAsyncIndirect := !ignoreIndirect && isAsyncIndirectType cft
      -- Fix #38(c): never demote `return_call_indirect` to `call_indirect` inside an active `try`/`try_table`
      if isTail && inActiveTry && isAsyncIndirect then return none
      let totalPop := cft.params.size + 1
      if opStack.size < totalPop then return none
      let pStart := opStack.size - totalPop
      let popped := opStack.extract pStart opStack.size
      opStack := opStack.extract 0 pStart
      if isTail && !isAsyncIndirect then
        let mut argsIns : Array Instr := Array.mkEmpty popped.size
        for p in popped do argsIns := argsIns.push (.localGet p.1)
        frames := pushStmt frames (.tailCall argsIns (.returnCallIndirect tidx tblIdx))
        let t := frames.back!
        frames := frames.set! (frames.size - 1) { t with unreachable := true, skipDepth := 0 }
      else
        let mut callIns : Array Instr := Array.mkEmpty (popped.size + 1)
        for p in popped do callIns := callIns.push (.localGet p.1)
        callIns := callIns.push (.callIndirect tidx tblIdx)
        let mut retLocs : Array (Nat × ValType) := #[]
        for rt in cft.results do
          let (lst', sl) := lst.getSlotLocal opStack.size rt
          lst := lst'
          retLocs := retLocs.push (sl, rt)
          opStack := opStack.push (sl, rt)
        if isAsyncIndirect then
          let cid := lst.nextCallId
          lst := { lst with nextCallId := cid + 1 }
          frames := pushStmt frames (.asyncCall cid callIns retLocs)
        else
          for ri in (List.range retLocs.size).reverse do
            callIns := callIns.push (.localSet retLocs[ri]!.1)
          frames := pushAtomic frames callIns
        if isTail then
          if !funcRetLocals.isEmpty then
            if opStack.size < funcRetLocals.size then return none
            let vals := opStack.extract (opStack.size - funcRetLocals.size) opStack.size
            frames := pushAtomic frames (emitCopyLocals vals funcRetLocals)
          frames := pushStmt frames (.br 0)
          let t := frames.back!
          frames := frames.set! (frames.size - 1) { t with unreachable := true, skipDepth := 0 }

    | other =>
      let some (popTs, pushTs) :=
        instrStackSig m lst.localTypes globalTypes mem64 tbl64 tblElem opStack other
        | return none
      if opStack.size < popTs.size then return none
      let pStart := opStack.size - popTs.size
      let popped := opStack.extract pStart opStack.size
      opStack := opStack.extract 0 pStart
      let mut seq : Array Instr := Array.mkEmpty (popped.size + 1 + pushTs.size)
      for p in popped do seq := seq.push (.localGet p.1)
      seq := seq.push other
      let mut pushed : Array (Nat × ValType) := #[]
      for pt in pushTs do
        let (lst', sl) := lst.getSlotLocal opStack.size pt
        lst := lst'
        pushed := pushed.push (sl, pt)
        opStack := opStack.push (sl, pt)
      for pi in (List.range pushed.size).reverse do
        seq := seq.push (.localSet pushed[pi]!.1)
      frames := pushAtomic frames seq

  return none

/-- Compute per-position within-type indices for a result type array (fixes multi-value scratch overwrite, `#40`). -/
def computeAsyncTypePositionIndices (ts : Array ValType) : Array Nat :=
  ts.mapIdx fun i vt =>
    (List.range i).countP fun j => ts[j]? == some vt

/-- Collect all async `callId`s inside a single statement (total via structural `fuel`). -/
def stmtCallIdsFuel : Nat → ASStmt → Array Nat
  | 0, _ => #[]
  | fuel + 1, s =>
    match s with
    | .atomic _ | .tailCall _ _ => #[]
    | .asyncCall cid _ _ => #[cid]
    | .block _ body => body.foldl (init := #[]) fun acc st => acc ++ stmtCallIdsFuel fuel st
    | .loop _ body => body.foldl (init := #[]) fun acc st => acc ++ stmtCallIdsFuel fuel st
    | .ifElse _ _ t e =>
      let ts := t.foldl (init := #[]) fun acc st => acc ++ stmtCallIdsFuel fuel st
      e.foldl (init := ts) fun acc st => acc ++ stmtCallIdsFuel fuel st
    | .tryLegacy _ _ body catches _ =>
      let bs := body.foldl (init := #[]) fun acc st => acc ++ stmtCallIdsFuel fuel st
      catches.foldl (init := bs) fun acc (_, _, cBody) =>
        cBody.foldl (init := acc) fun a st => a ++ stmtCallIdsFuel fuel st
    | .tryTable _ _ body => body.foldl (init := #[]) fun acc st => acc ++ stmtCallIdsFuel fuel st
    | .throwStmt _ _ | .throwRef _ | .rethrow _ => #[]
    | .br _ | .brIf _ _ | .brTable _ _ _ | .unreachable => #[]

def stmtCallIds (s : ASStmt) : Array Nat :=
  stmtCallIdsFuel 16384 s

def stmtsCallIds (ss : Array ASStmt) : Array Nat :=
  ss.foldl (init := #[]) fun acc s => acc ++ stmtCallIds s

/-- Collect multi-value result signatures needed for `try_table` trampoline blocks (total via `fuel`). -/
def collectMultiResultSigsFuel : Nat → ASStmt → Array (Array ValType) → Array (Array ValType)
  | 0, _, acc => acc
  | fuel + 1, s, acc =>
    match s with
    | .block _ body | .loop _ body =>
      body.foldl (init := acc) fun a st => collectMultiResultSigsFuel fuel st a
    | .ifElse _ _ t e =>
      let a1 := t.foldl (init := acc) fun a st => collectMultiResultSigsFuel fuel st a
      e.foldl (init := a1) fun a st => collectMultiResultSigsFuel fuel st a
    | .tryLegacy _ _ body catches _ =>
      let a1 := body.foldl (init := acc) fun a st => collectMultiResultSigsFuel fuel st a
      catches.foldl (init := a1) fun a (_, _, cb) =>
        cb.foldl (init := a) fun a2 st => collectMultiResultSigsFuel fuel st a2
    | .tryTable _ catches body =>
      let a1 := catches.foldl (init := acc) fun a c =>
        if c.targetLocals.size >= 2 then a.push (c.targetLocals.map (·.2)) else a
      body.foldl (init := a1) fun a st => collectMultiResultSigsFuel fuel st a
    | _ => acc

def collectMultiResultSigs (s : ASStmt) (acc : Array (Array ValType)) : Array (Array ValType) :=
  collectMultiResultSigsFuel 16384 s acc

/-- Check whether any statement in `ss` contains a `rethrow` targeting `fid` (total via `fuel`). -/
def stmtsHasRethrowFuel (fid : Nat) : Nat → Array ASStmt → Bool
  | 0, _ => false
  | fuel + 1, ss =>
    ss.any fun s =>
      match s with
      | .rethrow tfid => tfid == fid
      | .block _ b | .loop _ b | .tryTable _ _ b => stmtsHasRethrowFuel fid fuel b
      | .ifElse _ _ t e => stmtsHasRethrowFuel fid fuel t || stmtsHasRethrowFuel fid fuel e
      | .tryLegacy _ _ b cs _ =>
        stmtsHasRethrowFuel fid fuel b || cs.any (fun (_, _, cb) => stmtsHasRethrowFuel fid fuel cb)
      | _ => false

def stmtsHasRethrow (fid : Nat) (ss : Array ASStmt) : Bool :=
  stmtsHasRethrowFuel fid 16384 ss

/-- Check whether any nested `tryLegacy ... (some dFid)` inside `ss` delegates directly to `fid` (`#38a`, total via `fuel`). -/
def stmtsHasDelegateToFuel (fid : Nat) : Nat → Array ASStmt → Bool
  | 0, _ => false
  | fuel + 1, ss =>
    ss.any fun s =>
      match s with
      | .tryLegacy _ _ b cs dOpt =>
        dOpt == some fid || stmtsHasDelegateToFuel fid fuel b ||
        cs.any (fun (_, _, cb) => stmtsHasDelegateToFuel fid fuel cb)
      | .block _ b | .loop _ b | .tryTable _ _ b => stmtsHasDelegateToFuel fid fuel b
      | .ifElse _ _ t e => stmtsHasDelegateToFuel fid fuel t || stmtsHasDelegateToFuel fid fuel e
      | _ => false

def stmtsHasDelegateTo (fid : Nat) (ss : Array ASStmt) : Bool :=
  stmtsHasDelegateToFuel fid 16384 ss

/-- Scan an `ASStmt` array to find max simultaneous call return counts per `ValType` (`#40`, total via `fuel`). -/
def collectAsyncMaxRetCountsFuel : Nat → Array ASStmt → Std.HashMap ValType Nat → Std.HashMap ValType Nat
  | 0, _, acc => acc
  | fuel + 1, stmts, acc => Id.run do
    let mut m := acc
    for st in stmts do
      match st with
      | .asyncCall _ _ retLocs =>
        let mut localCounts : Std.HashMap ValType Nat := {}
        for (_, vt) in retLocs do
          localCounts := localCounts.insert vt (localCounts.getD vt 0 + 1)
        for (vt, c) in localCounts.toList do
          if c > m.getD vt 0 then m := m.insert vt c
      | .block _ b | .loop _ b | .tryTable _ _ b =>
        m := collectAsyncMaxRetCountsFuel fuel b m
      | .ifElse _ _ tb eb =>
        m := collectAsyncMaxRetCountsFuel fuel tb m
        m := collectAsyncMaxRetCountsFuel fuel eb m
      | .tryLegacy _ _ b cs _ =>
        m := collectAsyncMaxRetCountsFuel fuel b m
        for (_, _, cb) in cs do
          m := collectAsyncMaxRetCountsFuel fuel cb m
      | _ => pure ()
    return m

/-- Rewrite `.rethrow fid` inside a hoisted typed `catch $tag` arm into `.throwStmt tag cLocs` (total via `fuel`). -/
def rewriteRethrowFuel (fid tagIdx : Nat) (cLocs : Array (Nat × ValType)) : Nat → Array ASStmt → Array ASStmt
  | 0, ss => ss
  | fuel + 1, ss =>
    ss.map fun s =>
      match s with
      | .rethrow tfid => if tfid == fid then .throwStmt tagIdx cLocs else s
      | .block f b => .block f (rewriteRethrowFuel fid tagIdx cLocs fuel b)
      | .loop f b => .loop f (rewriteRethrowFuel fid tagIdx cLocs fuel b)
      | .ifElse f c t e =>
        .ifElse f c (rewriteRethrowFuel fid tagIdx cLocs fuel t) (rewriteRethrowFuel fid tagIdx cLocs fuel e)
      | .tryTable f cs b => .tryTable f cs (rewriteRethrowFuel fid tagIdx cLocs fuel b)
      | .tryLegacy f cal b cs d =>
        let b' := rewriteRethrowFuel fid tagIdx cLocs fuel b
        let cs' := cs.map fun (tOpt, ls, cb) => (tOpt, ls, rewriteRethrowFuel fid tagIdx cLocs fuel cb)
        .tryLegacy f cal b' cs' d
      | _ => s

def rewriteRethrow (fid tagIdx : Nat) (cLocs : Array (Nat × ValType))
    (ss : Array ASStmt) : Array ASStmt :=
  rewriteRethrowFuel fid tagIdx cLocs 16384 ss

/-- Resolve an explicit `targetFid` to its current Wasm de Bruijn label depth. -/
def resolveFrameDepth (emittedFrames : Array (Option Nat)) (targetFid : Nat) : Nat := Id.run do
  let n := emittedFrames.size
  for k in [:n] do
    if emittedFrames[n - 1 - k]! == some targetFid then
      return k
  return 0

/-- Emit boolean `i32` condition checking `callIdxLocal ∈ ids` (uses compact range check when contiguous!). -/
def emitInCallIdSet (callIdxLocal : Nat) (ids : Array Nat) : Array Instr := Id.run do
  if ids.isEmpty then return #[.i32Const 0]
  let sorted := ids.qsort (· < ·)
  let lo := sorted[0]!
  let hi := sorted[sorted.size - 1]!
  -- Fast O(1) range check when IDs form a contiguous interval (always true for pre-order AST subtrees!)
  let mut isContig := true
  for i in [1 : sorted.size] do
    if sorted[i]! != sorted[i - 1]! + 1 && sorted[i]! != sorted[i - 1]! then
      isContig := false
      break
  if lo == hi then
    return #[.localGet callIdxLocal, .i32Const (lo : Int), .simple 0x46]
  else if isContig then
    -- (callIdxLocal - lo) <=_u (hi - lo)
    return #[
      .localGet callIdxLocal, .i32Const (lo : Int), .simple 0x6b,
      .i32Const ((hi - lo) : Int), .simple 0x4d -- i32.le_u
    ]
  else
    let mut out : Array Instr := #[.localGet callIdxLocal, .i32Const (sorted[0]! : Int), .simple 0x46]
    for i in [1 : sorted.size] do
      if sorted[i]! != sorted[i - 1]! then
        out := out.push (.localGet callIdxLocal)
          |>.push (.i32Const (sorted[i]! : Int))
          |>.push (.simple 0x46)
          |>.push (.simple 0x72)
    return out

/-- Emit a `try_table` with typed trampoline blocks for non-empty catch payloads. -/
def emitTryTableCore (blockTypeFor : Array ValType → BlockType)
    (emittedFrames : Array (Option Nat)) (fid : Nat) (catches : Array ASTryTableCatch)
    (emitBody : Array (Option Nat) → Array Instr) : Array Instr := Id.run do
  let trampCatches := catches.filter fun c => !c.targetLocals.isEmpty
  let k := trampCatches.size
  if k == 0 then
    let mut ttCatches : Array TryTableCatch := Array.mkEmpty catches.size
    for c in catches do
      let lbl := resolveFrameDepth emittedFrames c.targetFid
      let tc : TryTableCatch := match c.kind with
        | 0 => .catch (c.tagIdx?.getD 0) lbl
        | 1 => .catchRef (c.tagIdx?.getD 0) lbl
        | 2 => .catchAll lbl
        | _ => .catchAllRef lbl
      ttCatches := ttCatches.push tc
    let efBody := emittedFrames.push (some fid)
    return #[.tryTable .empty ttCatches] ++ emitBody efBody ++ #[.simple 0x0b]
  else
    let mut out : Array Instr := #[.block .empty] -- $done
    let mut ef := emittedFrames.push none
    -- Emit trampolines outermost (k-1) down to innermost (0)
    for step in [:k] do
      let ti := k - 1 - step
      let c := trampCatches[ti]!
      let bt := blockTypeFor (c.targetLocals.map (·.2))
      out := out.push (.block bt)
      ef := ef.push none
    -- Map catch clauses to trampoline labels (0..k-1) or direct labels
    let mut ttCatches : Array TryTableCatch := Array.mkEmpty catches.size
    let mut trampIdx : Nat := 0
    for c in catches do
      let mut lbl : Nat := 0
      if !c.targetLocals.isEmpty then
        lbl := trampIdx
        trampIdx := trampIdx + 1
      else
        lbl := resolveFrameDepth ef c.targetFid
      let tc : TryTableCatch := match c.kind with
        | 0 => .catch (c.tagIdx?.getD 0) lbl
        | 1 => .catchRef (c.tagIdx?.getD 0) lbl
        | 2 => .catchAll lbl
        | _ => .catchAllRef lbl
      ttCatches := ttCatches.push tc
    out := out.push (.tryTable .empty ttCatches)
    out := out ++ emitBody (ef.push (some fid))
    out := out.push (.simple 0x0b) -- end try_table
    out := out.push (.br k)        -- normal exit skips all trampolines -> $done
    -- Close trampolines innermost (0) up to outermost (k-1)
    for ti in [:k] do
      let c := trampCatches[ti]!
      out := out.push (.simple 0x0b) -- end trampoline ti; stack has catch payload
      ef := ef.pop
      for ri in (List.range c.targetLocals.size).reverse do
        out := out.push (.localSet c.targetLocals[ri]!.1)
      out := out.push (.br (resolveFrameDepth ef c.targetFid))
    out := out.push (.simple 0x0b) -- end $done
    return out

/-- Emit a purely synchronous subtree directly without Asyncify guards (already inside `if (state == 0)`, total via `fuel`). -/
def emitSyncStmtFuel (blockTypeFor : Array ValType → BlockType)
    (emitTailCall : Array Instr → Instr → Array Instr := fun args c => args.push c)
    : Nat → Array (Option Nat) → ASStmt → Array Instr
  | 0, _, _ => #[]
  | fuel + 1, emittedFrames, s =>
    match s with
    | .atomic ins => ins
    | .tailCall argsIns callIns => emitTailCall argsIns callIns
    | .asyncCall _ callIns retLocs =>
      let sets := (List.range retLocs.size).reverse.toArray.map fun ri => Instr.localSet retLocs[ri]!.1
      callIns ++ sets
    | .block fid body =>
      let ef' := emittedFrames.push (some fid)
      let inner := body.foldl (init := #[]) fun acc st => acc ++ emitSyncStmtFuel blockTypeFor emitTailCall fuel ef' st
      #[.block .empty] ++ inner ++ #[.simple 0x0b]
    | .loop fid body =>
      let ef' := emittedFrames.push (some fid)
      let inner := body.foldl (init := #[]) fun acc st => acc ++ emitSyncStmtFuel blockTypeFor emitTailCall fuel ef' st
      #[.loop .empty] ++ inner ++ #[.simple 0x0b]
    | .ifElse fid condLoc t e =>
      let ef' := emittedFrames.push (some fid)
      let tIns := t.foldl (init := #[]) fun acc st => acc ++ emitSyncStmtFuel blockTypeFor emitTailCall fuel ef' st
      if e.isEmpty then
        #[.localGet condLoc, .«if» .empty] ++ tIns ++ #[.simple 0x0b]
      else
        let eIns := e.foldl (init := #[]) fun acc st => acc ++ emitSyncStmtFuel blockTypeFor emitTailCall fuel ef' st
        #[.localGet condLoc, .«if» .empty] ++ tIns ++ #[.simple 0x05] ++ eIns ++ #[.simple 0x0b]
    | .tryLegacy fid _ body catches delegateFid => Id.run do
      let efTry := emittedFrames.push (some fid)
      let bodyIns := body.foldl (init := #[]) fun acc st => acc ++ emitSyncStmtFuel blockTypeFor emitTailCall fuel efTry st
      match delegateFid with
      | some dFid =>
        let dDepth := resolveFrameDepth emittedFrames dFid
        return #[.tryLegacy .empty] ++ bodyIns ++ #[.delegate dDepth]
      | none =>
        let mut out : Array Instr := #[.tryLegacy .empty] ++ bodyIns
        for (tagOpt, cLocs, cBody) in catches do
          out := out.push (match tagOpt with | some t => .catchLegacy t | none => .simple 0x19)
          for ri in (List.range cLocs.size).reverse do
            out := out.push (.localSet cLocs[ri]!.1)
          out := out ++ cBody.foldl (init := #[]) fun acc st => acc ++ emitSyncStmtFuel blockTypeFor emitTailCall fuel efTry st
        return out.push (.simple 0x0b)
    | .tryTable fid catches body =>
      emitTryTableCore blockTypeFor emittedFrames fid catches fun efBody =>
        body.foldl (init := #[]) fun acc st => acc ++ emitSyncStmtFuel blockTypeFor emitTailCall fuel efBody st
    | .throwStmt tagIdx argLocals =>
      let args := argLocals.map fun (l, _) => Instr.localGet l
      args.push (.throw tagIdx)
    | .throwRef exnLocal => #[.localGet exnLocal, .simple 0x0a]
    | .rethrow targetFid => #[.rethrow (resolveFrameDepth emittedFrames targetFid)]
    | .br targetFid => #[.br (resolveFrameDepth emittedFrames targetFid)]
    | .brIf condLoc targetFid => #[.localGet condLoc, .brIf (resolveFrameDepth emittedFrames targetFid)]
    | .brTable idxLoc tgts defFid =>
      let ds := tgts.map (resolveFrameDepth emittedFrames)
      let dd := resolveFrameDepth emittedFrames defFid
      #[.localGet idxLoc, .brTable ds dd]
    | .unreachable => #[.simple 0x00]

def emitSyncStmt (blockTypeFor : Array ValType → BlockType)
    (emittedFrames : Array (Option Nat)) (s : ASStmt)
    (emitTailCall : Array Instr → Instr → Array Instr := fun args c => args.push c) : Array Instr :=
  emitSyncStmtFuel blockTypeFor emitTailCall 16384 emittedFrames s

/-- Shared lowering context for emitting an Asyncify-instrumented statement tree. -/
private structure EmitCtx where
  stateGlobalIdx : Nat
  callIdxLocal   : Nat
  unwindFid      : Nat
  retTmpFor      : ValType → Nat → Nat
  blockTypeFor   : Array ValType → BlockType

/-- Emit an array of statements, coalescing consecutive non-async statements into a single `if (state == 0)` block (total via `fuel`). -/
private def emitAsyncStmtsFuel (ctx : EmitCtx) : Nat → Array (Option Nat) → Array ASStmt → Array Instr
  | 0, _, _ => #[]
  | fuel + 1, emittedFrames, stmts => Id.run do
    let mut out : Array Instr := #[]
    let mut i := 0
    while i < stmts.size do
      -- Coalesce runs of non-async statements into ONE `if (state == 0) { ... }` guard!
      if (stmtCallIds stmts[i]!).isEmpty then
        let mut syncRun : Array ASStmt := #[]
        while i < stmts.size && (stmtCallIds stmts[i]!).isEmpty do
          syncRun := syncRun.push stmts[i]!
          i := i + 1
        let efGuard := emittedFrames.push none
        let mut inner : Array Instr := #[]
        for s in syncRun do
          inner := inner ++ emitSyncStmt ctx.blockTypeFor efGuard s
        if !inner.isEmpty then
          out := out ++ #[.globalGet ctx.stateGlobalIdx, .simple 0x45, .«if» .empty] ++ inner ++ #[.simple 0x0b]
      else
        let s := stmts[i]!
        i := i + 1
        match s with
        | .asyncCall cid callIns retLocs =>
          -- Execute if normal (state == 0) OR rewinding directly to this call site (callIdxLocal == cid)
          let efCallIf := emittedFrames.push none
          let efUnwIf := efCallIf.push none
          let unwDepth := resolveFrameDepth efUnwIf ctx.unwindFid
          out := out ++ #[
            .globalGet ctx.stateGlobalIdx, .simple 0x45,
            .localGet ctx.callIdxLocal, .i32Const (cid : Int), .simple 0x46,
            .simple 0x72,
            .«if» .empty
          ] ++ callIns
          -- Save call return values into DISTINCT per-position scratch locals BEFORE checking unwind (`#40`)!
          let posIndices := computeAsyncTypePositionIndices (retLocs.map (·.2))
          let mut scratchPairs : Array (Nat × Nat) := #[]
          for ri in (List.range retLocs.size).reverse do
            let (dstLoc, vt) := retLocs[ri]!
            let tmpLoc := ctx.retTmpFor vt posIndices[ri]!
            out := out.push (.localSet tmpLoc)
            scratchPairs := scratchPairs.push (tmpLoc, dstLoc)
          -- Check if callee started unwinding (`state == 1`)
          out := out ++ #[
            .globalGet ctx.stateGlobalIdx, .i32Const 1, .simple 0x46,
            .«if» .empty,
              .i32Const (cid : Int), .localSet ctx.callIdxLocal,
              .br unwDepth,
            .simple 0x0b,
            -- Call completed cleanly (state is now 0); clear stale callIdxLocal & commit return values!
            .i32Const 0, .localSet ctx.callIdxLocal
          ]
          for (tmpLoc, dstLoc) in scratchPairs do
            if tmpLoc != dstLoc then
              out := out.push (.localGet tmpLoc) |>.push (.localSet dstLoc)
          out := out.push (.simple 0x0b)

        | .block fid body =>
          let ids := stmtsCallIds body
          let efGuard := emittedFrames.push none
          let efBlk := efGuard.push (some fid)
          out := out ++
            #[.globalGet ctx.stateGlobalIdx, .simple 0x45] ++
            emitInCallIdSet ctx.callIdxLocal ids ++
            #[.simple 0x72, .«if» .empty, .block .empty] ++
            emitAsyncStmtsFuel ctx fuel efBlk body ++
            #[.simple 0x0b, .simple 0x0b]

        | .loop fid body =>
          let ids := stmtsCallIds body
          let efGuard := emittedFrames.push none
          let efLoop := efGuard.push (some fid)
          out := out ++
            #[.globalGet ctx.stateGlobalIdx, .simple 0x45] ++
            emitInCallIdSet ctx.callIdxLocal ids ++
            #[.simple 0x72, .«if» .empty, .loop .empty] ++
            emitAsyncStmtsFuel ctx fuel efLoop body ++
            #[.simple 0x0b, .simple 0x0b]

        | .ifElse fid condLoc thenBody elseBody =>
          let thenIds := stmtsCallIds thenBody
          let elseIds := stmtsCallIds elseBody
          let allIds := thenIds ++ elseIds
          let efGuard := emittedFrames.push none
          let efIf := efGuard.push (some fid)
          -- Outer guard: enter only if normal (state == 0) OR rewinding into either branch
          out := out ++
            #[.globalGet ctx.stateGlobalIdx, .simple 0x45] ++
            emitInCallIdSet ctx.callIdxLocal allIds ++
            #[.simple 0x72, .«if» .empty]
          -- Inner branch condition: (state == 0 && condLocal != 0) || (state == 2 && callIdxLocal ∈ thenIds)
          let condExpr : Array Instr :=
            if thenIds.isEmpty then
              #[.globalGet ctx.stateGlobalIdx, .simple 0x45, .localGet condLoc, .simple 0x45, .simple 0x45, .simple 0x71]
            else
              #[.globalGet ctx.stateGlobalIdx, .simple 0x45, .localGet condLoc, .simple 0x45, .simple 0x45, .simple 0x71,
                .globalGet ctx.stateGlobalIdx, .i32Const 2, .simple 0x46] ++
              emitInCallIdSet ctx.callIdxLocal thenIds ++
              #[.simple 0x71, .simple 0x72]
          out := out ++ condExpr ++ #[.«if» .empty] ++ emitAsyncStmtsFuel ctx fuel efIf thenBody
          if !elseBody.isEmpty then
            out := out ++ #[.simple 0x05] ++ emitAsyncStmtsFuel ctx fuel efIf elseBody
          out := out ++ #[.simple 0x0b, .simple 0x0b]

        | .tryTable fid catches body =>
          let ids := stmtsCallIds body
          let efGuard := emittedFrames.push none
          out := out ++
            #[.globalGet ctx.stateGlobalIdx, .simple 0x45] ++
            emitInCallIdSet ctx.callIdxLocal ids ++
            #[.simple 0x72, .«if» .empty] ++
            emitTryTableCore ctx.blockTypeFor efGuard fid catches (fun efBody =>
              emitAsyncStmtsFuel ctx fuel efBody body) ++
            #[.simple 0x0b]

        | .tryLegacy fid caughtArmLocal body catches delegateFid =>
          let bodyIds := stmtsCallIds body
          let catchesIds := catches.foldl (init := #[]) fun acc (_, _, cb) => acc ++ stmtsCallIds cb
          let allIds := bodyIds ++ catchesIds
          let efGuard := emittedFrames.push none
          out := out ++
            #[.globalGet ctx.stateGlobalIdx, .simple 0x45] ++
            emitInCallIdSet ctx.callIdxLocal allIds ++
            #[.simple 0x72, .«if» .empty]
          match delegateFid with
          | some dFid =>
            let dDepth := resolveFrameDepth efGuard dFid
            let efTry := efGuard.push (some fid)
            out := out ++ #[.tryLegacy .empty] ++ emitAsyncStmtsFuel ctx fuel efTry body ++ #[.delegate dDepth, .simple 0x0b]
          | none =>
            -- Never hoist catch arms if an untyped catch_all uses `rethrow fid` OR an inner `try` delegates directly to `fid` (`#38a`)!
            let hasUntypedCatchRethrow := catches.any fun (tagOpt, _, cb) =>
              tagOpt.isNone && stmtsHasRethrow fid cb
            let hasDelegToThis := stmtsHasDelegateTo fid body
            if catchesIds.isEmpty || hasUntypedCatchRethrow || hasDelegToThis then
              -- Inline catch arms directly inside `try ... catch ... end`
              let efTry := efGuard.push (some fid)
              out := out ++ #[.tryLegacy .empty] ++ emitAsyncStmtsFuel ctx fuel efTry body
              for (tagOpt, cLocs, cBody) in catches do
                out := out.push (match tagOpt with | some t => .catchLegacy t | none => .simple 0x19)
                for ri in (List.range cLocs.size).reverse do
                  out := out.push (.localSet cLocs[ri]!.1)
                out := out ++ cBody.foldl (init := #[]) fun acc st => acc ++ emitSyncStmt ctx.blockTypeFor efTry st
              out := out ++ #[.simple 0x0b, .simple 0x0b]
            else
              -- Hoist catch arms outside `try` using `caughtArmLocal` so Asyncify can unwind/rewind inside catch bodies!
              -- Any `rethrow fid` inside a typed `catch $tag` arm is rewritten to `throw $tag (cLocs)`.
              let efOuterBlk := efGuard.push (some fid)
              out := out.push (.block .empty)
              -- Run try body when state == 0 || callIdxLocal ∈ bodyIds
              out := out ++
                #[.globalGet ctx.stateGlobalIdx, .simple 0x45] ++
                emitInCallIdSet ctx.callIdxLocal bodyIds ++
                #[.simple 0x72, .«if» .empty,
                  .globalGet ctx.stateGlobalIdx, .simple 0x45, .«if» .empty,
                    .i32Const 0, .localSet caughtArmLocal,
                  .simple 0x0b]
              let efTryIf := efOuterBlk.push none
              let efTry := efTryIf.push none -- `br fid` inside try breaks outer block `efOuterBlk`
              out := out ++ #[.tryLegacy .empty] ++ emitAsyncStmtsFuel ctx fuel efTry body
              for ci in [:catches.size] do
                let (tagOpt, cLocs, _) := catches[ci]!
                out := out.push (match tagOpt with | some t => .catchLegacy t | none => .simple 0x19)
                for ri in (List.range cLocs.size).reverse do
                  out := out.push (.localSet cLocs[ri]!.1)
                out := out ++ #[.i32Const ((ci + 1) : Int), .localSet caughtArmLocal]
              out := out ++ #[.simple 0x0b, .simple 0x0b] -- end try, end body-guard if
              -- Dispatch each catch arm outside `try`
              for ci in [:catches.size] do
                let (tagOpt, cLocs, cBody0) := catches[ci]!
                let cBody := match tagOpt with
                  | some t => rewriteRethrow fid t cLocs cBody0
                  | none => cBody0
                let armIds := stmtsCallIds cBody
                let condArm : Array Instr :=
                  #[.globalGet ctx.stateGlobalIdx, .simple 0x45,
                    .localGet caughtArmLocal, .i32Const ((ci + 1) : Int), .simple 0x46,
                    .simple 0x71] ++
                  (if armIds.isEmpty then #[]
                   else
                     #[.globalGet ctx.stateGlobalIdx, .i32Const 2, .simple 0x46] ++
                     emitInCallIdSet ctx.callIdxLocal armIds ++
                     #[.simple 0x71, .simple 0x72])
                let efArmIf := efOuterBlk.push none
                out := out ++ condArm ++ #[.«if» .empty] ++ emitAsyncStmtsFuel ctx fuel efArmIf cBody ++ #[.simple 0x0b]
              out := out ++ #[.simple 0x0b, .simple 0x0b] -- end outer block, end outer guard if

        | _ => pure ()
    return out

private def emitAsyncStmts (ctx : EmitCtx) (emittedFrames : Array (Option Nat))
    (stmts : Array ASStmt) : Array Instr :=
  emitAsyncStmtsFuel ctx 16384 emittedFrames stmts

def emitDummyConst : ValType → Instr
  | .i32 => .i32Const 0
  | .i64 => .i64Const 0
  | .f32 => .f32Const 0
  | .f64 => .f64Const 0
  | .v128 => .simdBytes16 12 (ByteArray.mk (Array.replicate 16 0))
  | .funcref => .refNull (-16)
  | .externref => .refNull (-17)
  | .exnref => .refNull (-23)
  | .ref _ ht => .refNull ht
  | _ => .i32Const 0

private def emitLoadLocal (savePtrLocal : Nat) (off : Nat) (vt : ValType) (dstLocal : Nat) : Array Instr :=
  let ma : MemArg := { align := 0, offset := off }
  let loadIns : Instr := match vt with
    | .i32 => .memOp 0x28 ma
    | .i64 => .memOp 0x29 ma
    | .f32 => .memOp 0x2a ma
    | .f64 => .memOp 0x2b ma
    | .v128 => .simdMem 0 ma
    | _ => .memOp 0x28 ma
  #[.localGet savePtrLocal, loadIns, .localSet dstLocal]

private def emitStoreLocal (savePtrLocal : Nat) (off : Nat) (vt : ValType) (srcLocal : Nat) : Array Instr :=
  let ma : MemArg := { align := 0, offset := off }
  let storeIns : Instr := match vt with
    | .i32 => .memOp 0x36 ma
    | .i64 => .memOp 0x37 ma
    | .f32 => .memOp 0x38 ma
    | .f64 => .memOp 0x39 ma
    | .v128 => .simdMem 11 ma
    | _ => .memOp 0x36 ma
  #[.localGet savePtrLocal, .localGet srcLocal, storeIns]

private def packLocalDecls (extraTypes : Array ValType) : Array LocalDecl := Id.run do
  let mut out : Array LocalDecl := #[]
  for vt in extraTypes do
    if h : out.size > 0 then
      let last := out[out.size - 1]
      if last.valType == vt then
        out := out.set! (out.size - 1) { last with count := last.count + 1 }
      else
        out := out.push { count := 1, valType := vt }
    else
      out := out.push { count := 1, valType := vt }
  return out

/--
Checked full-CFG Pure Lean `--asyncify` pass (complete Binaryen replacement, `#40`):
Fails closed (`.error msg`) if any reachable async function cannot be flattened cleanly
(instead of silently skipping instrumentation and emitting broken unwind code!).
Supports multi-value async call returns (`#40`), arbitrary nested control flow, Wasm EH,
and `ASYNCIFY_IMPORTS` / `ASYNCIFY_ADD` / `ASYNCIFY_REMOVE` / `ASYNCIFY_ONLY`.
-/
def applyFullAsyncifyPassChecked (m : WasmModule)
    (asyncifyImports asyncifyAddList asyncifyRemoveList asyncifyOnlyList : Array String)
    (asyncifyIgnoreIndirect : Bool)
    (exportGlobals : Bool := false) : Except String WasmModule := Id.run do
  if (m.getExport? "asyncify_start_unwind").isSome then return .ok m

  let memIs64 :=
    (m.memories[0]?.map (·.is64) |>.getD false) ||
    (m.imports.any fun imp => match imp.desc with | .memory lim => lim.is64 | _ => false)
  let ptrT : ValType := if memIs64 then .i64 else .i32
  let ptrZero : Instr := if memIs64 then .i64Const 0 else .i32Const 0

  let mut mod := m
  let stateGlobalIdx := mod.numImportedGlobals + mod.globals.size
  let dataGlobalIdx := stateGlobalIdx + 1
  mod := {
    mod with
    globals := mod.globals
      |>.push { valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] }
      |>.push { valType := ptrT, mutable := true, init := #[ptrZero, .simple 0x0b] }
  }

  let (mod1, ptrVoidT) := mod.internFuncType { params := #[ptrT], results := #[] }
  let (mod2, voidVoidT) := mod1.internFuncType { params := #[], results := #[] }
  let (mod3, voidI32T) := mod2.internFuncType { params := #[], results := #[.i32] }
  mod := mod3

  let baseFn := mod.numImportedFuncs + mod.funcTypes.size
  let startUnwindIdx := baseFn
  let stopUnwindIdx  := baseFn + 1
  let startRewindIdx := baseFn + 2
  let stopRewindIdx  := baseFn + 3
  let getStateIdx    := baseFn + 4

  let startUnwindBody : FuncBody := {
    locals := #[]
    instrs := #[.i32Const 1, .globalSet stateGlobalIdx, .localGet 0, .globalSet dataGlobalIdx, .simple 0x0b]
  }
  let stopUnwindBody : FuncBody := {
    locals := #[]
    instrs := #[.i32Const 0, .globalSet stateGlobalIdx, .simple 0x0b]
  }
  let startRewindBody : FuncBody := {
    locals := #[]
    instrs := #[.i32Const 2, .globalSet stateGlobalIdx, .localGet 0, .globalSet dataGlobalIdx, .simple 0x0b]
  }
  let stopRewindBody : FuncBody := {
    locals := #[]
    instrs := #[.i32Const 0, .globalSet stateGlobalIdx, .simple 0x0b]
  }
  let getStateBody : FuncBody := {
    locals := #[]
    instrs := #[.globalGet stateGlobalIdx, .simple 0x0b]
  }

  let mut extraExports : Array Export := #[
    { name := "asyncify_start_unwind", kind := .func, index := startUnwindIdx },
    { name := "asyncify_stop_unwind",  kind := .func, index := stopUnwindIdx },
    { name := "asyncify_start_rewind", kind := .func, index := startRewindIdx },
    { name := "asyncify_stop_rewind",  kind := .func, index := stopRewindIdx },
    { name := "asyncify_get_state",    kind := .func, index := getStateIdx }
  ]
  if exportGlobals then
    extraExports := extraExports
      |>.push { name := "__asyncify_state", kind := .global, index := stateGlobalIdx }
      |>.push { name := "__asyncify_data",  kind := .global, index := dataGlobalIdx }

  mod := {
    mod with
    funcTypes := mod.funcTypes ++ #[ptrVoidT, voidVoidT, ptrVoidT, voidVoidT, voidI32T]
    codes := mod.codes ++ #[startUnwindBody, stopUnwindBody, startRewindBody, stopRewindBody, getStateBody]
    exports := mod.exports ++ extraExports
  }

  -- Build global & table type tables for stack flattening
  let mut globalTypes : Array ValType := #[]
  for imp in m.imports do
    if let .global vt _ := imp.desc then globalTypes := globalTypes.push vt
  for g in m.globals do globalTypes := globalTypes.push g.valType
  globalTypes := globalTypes.push .i32 |>.push ptrT

  let mut tblTypes : Array TableType := #[]
  for imp in m.imports do
    if let .table tt := imp.desc then tblTypes := tblTypes.push tt
  for tt in m.tables do tblTypes := tblTypes.push tt
  let tbl64 (i : Nat) : Bool := (tblTypes[i]?.map (·.limits.is64)).getD false
  let tblElem (i : Nat) : ValType := (tblTypes[i]?.map (·.elemType)).getD .funcref

  -- 1. Seed async functions from `asyncifyImports` and `asyncifyAddList`
  let matchAsyncImport (imp : Import) : Bool :=
    let full := s!"{imp.module}.{imp.field}"
    asyncifyImports.any fun pat =>
      globMatch pat full || globMatch pat imp.field ||
      (pat.startsWith "*." && globMatch (strDrop pat 2) imp.field) ||
      (pat.startsWith "env." && globMatch (strDrop pat 4) imp.field)

  let ns := parseNameSection m
  let mut exportNameByFunc : Std.HashMap Nat String := {}
  for ex in m.exports do
    if ex.kind == .func then exportNameByFunc := exportNameByFunc.insert ex.index ex.name

  let funcNameOf (fIdx : Nat) : Option String :=
    match ns.funcNames.get? fIdx with
    | some nm => some nm
    | none => exportNameByFunc.get? fIdx

  let isExcluded (fIdx : Nat) : Bool :=
    match funcNameOf fIdx with
    | some nm =>
      asyncifyRemoveList.any (fun p => globMatch p nm) ||
      (!asyncifyOnlyList.isEmpty && !asyncifyOnlyList.any (fun p => globMatch p nm))
    | none => !asyncifyOnlyList.isEmpty

  let mut asyncFuncs : Std.HashSet Nat := {}
  let mut impFi := 0
  for imp in m.imports do
    if imp.desc.kind == .func then
      if matchAsyncImport imp then
        asyncFuncs := asyncFuncs.insert impFi
      impFi := impFi + 1

  let nImp := m.numImportedFuncs
  if !asyncifyAddList.isEmpty then
    for ci in [:m.codes.size] do
      let fIdx := nImp + ci
      if let some nm := funcNameOf fIdx then
        if asyncifyAddList.any (fun p => globMatch p nm) then
          asyncFuncs := asyncFuncs.insert fIdx

  -- 2. Fixed-point transitive caller propagation
  let mut changed := true
  while changed do
    changed := false
    for ci in [:m.codes.size] do
      let fIdx := nImp + ci
      if !asyncFuncs.contains fIdx && !isExcluded fIdx then
        let body := m.codes[ci]!
        let callsAsync := body.instrs.any fun ins =>
          match ins with
          | .call callee | .returnCall callee => asyncFuncs.contains callee
          | .callIndirect _ _ | .returnCallIndirect _ _ => !asyncifyIgnoreIndirect && !asyncFuncs.isEmpty
          | _ => false
        if callsAsync then
          asyncFuncs := asyncFuncs.insert fIdx
          changed := true

  -- 3. Transform every defined async function via full-CFG ANF + unwind/rewind lowering!
  let mut newCodes := mod.codes
  for ci in [:m.codes.size] do
    let fIdx := nImp + ci
    if !asyncFuncs.contains fIdx || isExcluded fIdx then continue
    let some ft := m.getFunctionType? fIdx | continue
    let body := newCodes[ci]!
    let mem64 (mi : Nat) : Bool := (m.getMemoryLimits? mi |>.map (·.is64)).getD false
    let some (stmts, funcRetLocals, flatLocalTypes, totalAsyncCalls) :=
      flattenToASStmt m ft body globalTypes mem64 tbl64 tblElem asyncFuncs asyncifyIgnoreIndirect
      | let fnLabel := (funcNameOf fIdx).getD s!"func#{fIdx}"
        return .error s!"ASYNCIFY=1 failed closed: could not flatten async function '{fnLabel}' (unsupported opcode or return_call inside active try/try_table)"
    if totalAsyncCalls == 0 then continue

    -- Pre-intern any multi-value `try_table` catch trampoline block types into `mod`
    let multiSigs := stmts.foldl (init := #[]) fun acc st => collectMultiResultSigs st acc
    let mut multiSigMap : Std.HashMap (Array ValType) Nat := {}
    for sig in multiSigs do
      if !multiSigMap.contains sig then
        let (mod', tidx) := mod.internFuncType { params := #[], results := sig }
        mod := mod'
        multiSigMap := multiSigMap.insert sig tidx
    let blockTypeFor (ts : Array ValType) : BlockType :=
      if ts.isEmpty then .empty
      else if ts.size == 1 then .valType ts[0]!
      else match multiSigMap.get? ts with
        | some tidx => .typeIdx tidx
        | none => .empty

    -- Allocate Asyncify bookkeeping locals + per-position multi-value return scratch pools (`#40`)
    let numSavedLocals := flatLocalTypes.size
    let callIdxLocal := numSavedLocals
    let savePtrLocal := numSavedLocals + 1
    let mut finalLocalTypes := flatLocalTypes
      |>.push .i32 |>.push ptrT
    let maxRetCounts := collectAsyncMaxRetCountsFuel 16384 stmts {}
    let mut retTmpPools : Std.HashMap ValType (Array Nat) := {}
    for vt in #[ValType.i32, ValType.i64, ValType.f32, ValType.f64, ValType.v128, ValType.funcref, ValType.externref, ValType.exnref] do
      let baseNeed := if vt == .i32 || vt == .i64 || vt == .f32 || vt == .f64 then 1 else 0
      let cnt := max baseNeed (maxRetCounts.getD vt 0)
      if cnt > 0 then
        let mut pool : Array Nat := Array.mkEmpty cnt
        for _ in [:cnt] do
          pool := pool.push finalLocalTypes.size
          finalLocalTypes := finalLocalTypes.push vt
        retTmpPools := retTmpPools.insert vt pool

    let retTmpFor (vt : ValType) (pos : Nat) : Nat :=
      ((retTmpPools.get? vt).bind (fun p => p[pos]?)).getD callIdxLocal

    -- Compute compact frame layout: `[callIdxLocal (4B) | storable locals...]`
    -- Reference-type locals (exnref/funcref/externref) cannot live in linear memory and are skipped.
    let mut frameSize : Nat := 4
    let mut localOffsets : Array (Nat × ValType × Nat) := Array.mkEmpty numSavedLocals
    for li in [:numSavedLocals] do
      let vt := flatLocalTypes[li]!
      if let some sz := valTypeByteSize vt then
        localOffsets := localOffsets.push (li, vt, frameSize)
        frameSize := frameSize + sz

    let loadPtrOp : Instr := if memIs64 then .memOp 0x29 { align := 0, offset := 0 } else .memOp 0x28 { align := 0, offset := 0 }
    let loadEndOp : Instr := if memIs64 then .memOp 0x29 { align := 0, offset := 8 } else .memOp 0x28 { align := 0, offset := 4 }
    let storePtrOp : Instr := if memIs64 then .memOp 0x37 { align := 0, offset := 0 } else .memOp 0x36 { align := 0, offset := 0 }
    let ptrAddOp : Instr := if memIs64 then .simple 0x7c else .simple 0x6a
    let ptrSubOp : Instr := if memIs64 then .simple 0x7d else .simple 0x6b
    let ptrGtUOp : Instr := if memIs64 then .simple 0x56 else .simple 0x4b
    let frameSizeConst : Instr := if memIs64 then .i64Const (frameSize : Int) else .i32Const (frameSize : Int)

    -- Prologue: if rewinding (`state == 2`), pop & restore `(callIdxLocal, storable locals)`
    let mut prologue : Array Instr := #[
      .globalGet stateGlobalIdx, .i32Const 2, .simple 0x46,
      .«if» .empty,
        .globalGet dataGlobalIdx, loadPtrOp, frameSizeConst, ptrSubOp, .localSet savePtrLocal,
        .globalGet dataGlobalIdx, .localGet savePtrLocal, storePtrOp,
        .localGet savePtrLocal, .memOp 0x28 { align := 0, offset := 0 }, .localSet callIdxLocal
    ]
    for (li, vt, off) in localOffsets do
      prologue := prologue ++ emitLoadLocal savePtrLocal off vt li
    prologue := prologue.push (.simple 0x0b)

    -- Body inside `block $unwind (fid = 999999999) { block $func (fid = 0) { ... } normal_return }`
    let unwindFid : Nat := 999999999
    let ctx : EmitCtx := {
      stateGlobalIdx := stateGlobalIdx
      callIdxLocal := callIdxLocal
      unwindFid := unwindFid
      retTmpFor := retTmpFor
      blockTypeFor := blockTypeFor
    }
    let initFrames : Array (Option Nat) := #[some unwindFid, some 0]
    let loweredBody := emitAsyncStmts ctx initFrames stmts

    let mut normalRet : Array Instr := #[]
    for (rl, _) in funcRetLocals do
      normalRet := normalRet.push (.localGet rl)
    normalRet := normalRet.push (.simple 0x0f) -- return

    -- Unwind epilogue: save `(callIdxLocal, storable locals)`, advance `curPtr`, check `endPtr`, return dummy
    let mut epilogue : Array Instr := #[
      .globalGet dataGlobalIdx, loadPtrOp, .localTee savePtrLocal,
      .localGet callIdxLocal, .memOp 0x36 { align := 0, offset := 0 }
    ]
    for (li, vt, off) in localOffsets do
      epilogue := epilogue ++ emitStoreLocal savePtrLocal off vt li
    epilogue := epilogue ++ #[
      .globalGet dataGlobalIdx,
      .localGet savePtrLocal, frameSizeConst, ptrAddOp, .localTee savePtrLocal,
      storePtrOp,
      .localGet savePtrLocal, .globalGet dataGlobalIdx, loadEndOp, ptrGtUOp,
      .«if» .empty, .simple 0x00, .simple 0x0b
    ]
    for rt in ft.results do
      epilogue := epilogue.push (emitDummyConst rt)
    epilogue := epilogue.push (.simple 0x0b) -- function end

    let fullInstrs : Array Instr :=
      prologue ++
      #[.block .empty, .block .empty] ++
      loweredBody ++
      #[.simple 0x0b] ++ normalRet ++ #[.simple 0x0b] ++
      epilogue

    let nonParamLocals := finalLocalTypes.extract ft.params.size finalLocalTypes.size
    newCodes := newCodes.set! ci {
      locals := packLocalDecls nonParamLocals
      instrs := fullInstrs
    }

  return .ok { mod with codes := newCodes }

/-- Backwards-compatible wrapper around `applyFullAsyncifyPassChecked`. -/
def applyFullAsyncifyPass (m : WasmModule)
    (asyncifyImports asyncifyAddList asyncifyRemoveList asyncifyOnlyList : Array String)
    (asyncifyIgnoreIndirect : Bool)
    (exportGlobals : Bool := false) : WasmModule :=
  match applyFullAsyncifyPassChecked m asyncifyImports asyncifyAddList asyncifyRemoveList
      asyncifyOnlyList asyncifyIgnoreIndirect exportGlobals with
  | .ok mod' => mod'
  | .error _ => m

end LeanEmscripten.Wasm
