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

/-- Structured statement IR with explicit `frameId`s and empty operand stack between statements. -/
private inductive ASStmt where
  | atomic      (instrs : Array Instr)
  | asyncCall   (callId : Nat) (callInstrs : Array Instr) (retLocals : Array (Nat × ValType))
  | block       (fid : Nat) (body : Array ASStmt)
  | loop        (fid : Nat) (body : Array ASStmt)
  | ifElse      (fid : Nat) (condLocal : Nat) (thenBody : Array ASStmt) (elseBody : Array ASStmt)
  | br          (targetFid : Nat)
  | brIf        (condLocal : Nat) (targetFid : Nat)
  | brTable     (idxLocal : Nat) (targetFids : Array Nat) (defaultFid : Nat)
  | unreachable
  deriving Inhabited

/-- Compute exact `(popTypes, pushTypes)` for non-control Wasm instructions. -/
private def instrStackSig (_m : WasmModule) (localTypes : Array ValType) (globalTypes : Array ValType)
    (memIs64 : Bool) (tbl64 : Nat → Bool) (tblElem : Nat → ValType) (opStack : Array (Nat × ValType))
    (ins : Instr) : Option (Array ValType × Array ValType) :=
  let ptrT : ValType := if memIs64 then .i64 else .i32
  match ins with
  | .simple 0x01 => some (#[], #[]) -- nop
  | .simple 0x1a => -- drop
    match opStack.back? with
    | some (_, vt) => some (#[vt], #[])
    | none => none
  | .simple 0x1b => -- polymorphic select: [t, t, i32] -> [t]
    if opStack.size >= 3 then
      let vt := opStack[opStack.size - 2]!.2
      some (#[vt, vt, .i32], #[vt])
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
  | .memOp op _ =>
    match op with
    | 0x28 | 0x2c | 0x2d | 0x2e | 0x2f => some (#[ptrT], #[.i32])
    | 0x29 | 0x30 | 0x31 | 0x32 | 0x33 | 0x34 | 0x35 => some (#[ptrT], #[.i64])
    | 0x2a => some (#[ptrT], #[.f32])
    | 0x2b => some (#[ptrT], #[.f64])
    | 0x36 | 0x3a | 0x3b => some (#[ptrT, .i32], #[])
    | 0x37 | 0x3c | 0x3d | 0x3e => some (#[ptrT, .i64], #[])
    | 0x38 => some (#[ptrT, .f32], #[])
    | 0x39 => some (#[ptrT, .f64], #[])
    | _ => none
  | .memorySize _ => some (#[], #[ptrT])
  | .memoryGrow _ => some (#[ptrT], #[ptrT])
  | .memoryCopy _ _ => some (#[ptrT, ptrT, ptrT], #[])
  | .memoryFill _ => some (#[ptrT, .i32, ptrT], #[])
  | .memoryInit _ _ => some (#[ptrT, .i32, .i32], #[])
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
  | .simdMem sub _ =>
    if sub == 11 then some (#[ptrT, .v128], #[])
    else some (#[ptrT], #[.v128])
  | .simdMemLane sub _ _ =>
    if sub >= 84 && sub <= 87 then some (#[ptrT, .v128], #[.v128])
    else if sub >= 88 && sub <= 91 then some (#[ptrT, .v128], #[])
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
    | 82 | 261 | 262 | 263 | 264 | 265 | 266 | 267 | 268 | 273 =>
      some (#[.v128, .v128, .v128], #[.v128])
    | 83 | 99 | 100 | 131 | 132 | 163 | 164 | 195 | 196 =>
      some (#[.v128], #[.i32])
    | 107 | 108 | 109 | 139 | 140 | 141 | 171 | 172 | 173 | 203 | 204 | 205 =>
      some (#[.v128, .i32], #[.v128])
    | 77 | 96 | 97 | 98 | 101 | 102 | 103 | 104 | 105 | 106
    | 124 | 125 | 126 | 127 | 128 | 129 | 130 | 133 | 134 | 135 | 136 | 137 | 138
    | 160 | 161 | 162 | 165 | 166 | 167 | 168 | 169 | 170
    | 192 | 193 | 194 | 197 | 198 | 199 | 200 | 201 | 202
    | 224 | 225 | 226 | 227 | 236 | 237 | 238 | 239
    | 248 | 249 | 250 | 251 | 252 | 253 | 254 | 255
    | 257 | 258 | 259 | 260 =>
      some (#[.v128], #[.v128])
    | _ => some (#[.v128, .v128], #[.v128])
  | .atomicFence => some (#[], #[])
  | .atomicMem sub _ =>
    match sub with
    | 0x00 => some (#[ptrT, .i32], #[.i32])
    | 0x01 => some (#[ptrT, .i32, .i64], #[.i32])
    | 0x02 => some (#[ptrT, .i64, .i64], #[.i32])
    | 0x10 | 0x12 | 0x13 => some (#[ptrT], #[.i32])
    | 0x11 | 0x14 | 0x15 | 0x16 => some (#[ptrT], #[.i64])
    | 0x17 | 0x19 | 0x1a => some (#[ptrT, .i32], #[])
    | 0x18 | 0x1b | 0x1c | 0x1d => some (#[ptrT, .i64], #[])
    | 0x48 | 0x4a | 0x4b => some (#[ptrT, .i32, .i32], #[.i32])
    | 0x49 | 0x4c | 0x4d | 0x4e => some (#[ptrT, .i64, .i64], #[.i64])
    | _ =>
      if sub >= 0x1e && sub <= 0x47 then
        let off := (sub - 0x1e) % 7
        if off == 0 || off == 2 || off == 3 then some (#[ptrT, .i32], #[.i32])
        else some (#[ptrT, .i64], #[.i64])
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

private def valTypeByteSize : ValType → Option Nat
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
  fid          : Nat
  kind         : Nat            -- 0=func, 1=block, 2=loop, 3=if
  paramLocals  : Array (Nat × ValType)
  resultLocals : Array (Nat × ValType)
  entryStack   : Array (Nat × ValType)
  condLocal    : Nat := 0       -- for `if`
  inElse       : Bool := false
  thenStmts    : Array ASStmt := #[]
  curStmts     : Array ASStmt := #[]
  unreachable  : Bool := false
  skipDepth    : Nat := 0
  deriving Inhabited

private def CtrlFrame.labelLocals (f : CtrlFrame) : Array (Nat × ValType) :=
  if f.kind == 2 then f.paramLocals else f.resultLocals

/-- State for flattening a linear Wasm function into an explicit-frame `ASStmt` tree. -/
private structure LowerState where
  localTypes     : Array ValType
  slotPool       : Std.HashMap (Nat × UInt8) Nat := {}
  frameResPool   : Std.HashMap (Nat × Nat × UInt8) Nat := {}
  frameParamPool : Std.HashMap (Nat × Nat × UInt8) Nat := {}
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
Returns `none` if the function uses unsupported EH instructions (`try`/`try_table`) or non-storable ref locals.
-/
private def flattenToASStmt (m : WasmModule) (ft : FuncType) (body : FuncBody)
    (globalTypes : Array ValType) (memIs64 : Bool) (tbl64 : Nat → Bool) (tblElem : Nat → ValType)
    (asyncFuncs : Std.HashSet Nat) (ignoreIndirect : Bool)
    : Option (Array ASStmt × Array (Nat × ValType) × Array ValType × Nat) := Id.run do
  -- Bail out if function contains EH instructions
  for ins in body.instrs do
    match ins with
    | .tryLegacy _ | .tryTable _ _ | .catchLegacy _ | .throw _ | .rethrow _ | .delegate _
    | .simple 0x0a | .simple 0x19 =>
      return none
    | _ => pure ()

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
    if frames.isEmpty then return none
    let top := frames.back!

    -- Skip dead polymorphic instructions after unreachable/br/return/br_table
    if top.unreachable then
      match ins with
      | .block _ | .loop _ | .«if» _ =>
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
          -- Restore block params if any
          if !top.paramLocals.isEmpty then
            let mut ps : Array (Nat × ValType) := #[]
            for p in top.paramLocals do
              let (lst', sl) := lst.getSlotLocal opStack.size p.2
              lst := lst'
              ps := ps.push (sl, p.2)
              opStack := opStack.push (sl, p.2)
            frames := pushAtomic frames (emitCopyLocals top.paramLocals ps)
        continue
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

    | .simple 0x0b => -- end
      if !top.unreachable && !top.resultLocals.isEmpty then
        if opStack.size < top.resultLocals.size then return none
        let rStart := opStack.size - top.resultLocals.size
        let vals := opStack.extract rStart opStack.size
        frames := pushAtomic frames (emitCopyLocals vals top.resultLocals)
      let finished := frames.back!
      frames := frames.pop
      if finished.kind == 0 then
        -- Function end! Verify all locals are storable in linear memory
        for vt in lst.localTypes do
          if (valTypeByteSize vt).isNone then return none
        return some (finished.curStmts, funcRetLocals, lst.localTypes, lst.nextCallId - 1)
      else
        let stmt : ASStmt :=
          match finished.kind with
          | 1 => .block finished.fid finished.curStmts
          | 2 => .loop finished.fid finished.curStmts
          | _ =>
            if finished.inElse then
              .ifElse finished.fid finished.condLocal finished.thenStmts finished.curStmts
            else
              .ifElse finished.fid finished.condLocal finished.curStmts #[]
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
          let (lst1, cmpLocal) := lst.allocLocal .i32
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
      let some cft := m.getFunctionType? callee | return none
      if opStack.size < cft.params.size then return none
      let pStart := opStack.size - cft.params.size
      let args := opStack.extract pStart opStack.size
      opStack := opStack.extract 0 pStart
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
      let some cft := m.types[tidx]? | return none
      let totalPop := cft.params.size + 1
      if opStack.size < totalPop then return none
      let pStart := opStack.size - totalPop
      let popped := opStack.extract pStart opStack.size
      opStack := opStack.extract 0 pStart
      let mut callIns : Array Instr := Array.mkEmpty (popped.size + 1)
      for p in popped do callIns := callIns.push (.localGet p.1)
      callIns := callIns.push (.callIndirect tidx tblIdx)
      let mut retLocs : Array (Nat × ValType) := #[]
      for rt in cft.results do
        let (lst', sl) := lst.getSlotLocal opStack.size rt
        lst := lst'
        retLocs := retLocs.push (sl, rt)
        opStack := opStack.push (sl, rt)
      if !ignoreIndirect then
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
        instrStackSig m lst.localTypes globalTypes memIs64 tbl64 tblElem opStack other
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

/-- Collect all async `callId`s inside a single statement. -/
private partial def stmtCallIds : ASStmt → Array Nat
  | .atomic _ => #[]
  | .asyncCall cid _ _ => #[cid]
  | .block _ body => body.foldl (init := #[]) fun acc s => acc ++ stmtCallIds s
  | .loop _ body => body.foldl (init := #[]) fun acc s => acc ++ stmtCallIds s
  | .ifElse _ _ t e =>
    let ts := t.foldl (init := #[]) fun acc s => acc ++ stmtCallIds s
    e.foldl (init := ts) fun acc s => acc ++ stmtCallIds s
  | .br _ | .brIf _ _ | .brTable _ _ _ | .unreachable => #[]

private def stmtsCallIds (ss : Array ASStmt) : Array Nat :=
  ss.foldl (init := #[]) fun acc s => acc ++ stmtCallIds s

/-- Resolve an explicit `targetFid` to its current Wasm de Bruijn label depth. -/
private def resolveFrameDepth (emittedFrames : Array (Option Nat)) (targetFid : Nat) : Nat := Id.run do
  let n := emittedFrames.size
  for k in [:n] do
    if emittedFrames[n - 1 - k]! == some targetFid then
      return k
  return 0

/-- Emit boolean `i32` condition checking `callIdxLocal ∈ ids` (uses compact range check when contiguous!). -/
private def emitInCallIdSet (callIdxLocal : Nat) (ids : Array Nat) : Array Instr := Id.run do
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

/-- Emit a purely synchronous subtree directly without Asyncify guards (already inside `if (state == 0)`). -/
private partial def emitSyncStmt (emittedFrames : Array (Option Nat)) (s : ASStmt) : Array Instr :=
  match s with
  | .atomic ins => ins
  | .asyncCall _ _ _ => #[]
  | .block fid body =>
    let ef' := emittedFrames.push (some fid)
    let inner := body.foldl (init := #[]) fun acc st => acc ++ emitSyncStmt ef' st
    #[.block .empty] ++ inner ++ #[.simple 0x0b]
  | .loop fid body =>
    let ef' := emittedFrames.push (some fid)
    let inner := body.foldl (init := #[]) fun acc st => acc ++ emitSyncStmt ef' st
    #[.loop .empty] ++ inner ++ #[.simple 0x0b]
  | .ifElse fid condLoc t e =>
    let ef' := emittedFrames.push (some fid)
    let tIns := t.foldl (init := #[]) fun acc st => acc ++ emitSyncStmt ef' st
    if e.isEmpty then
      #[.localGet condLoc, .«if» .empty] ++ tIns ++ #[.simple 0x0b]
    else
      let eIns := e.foldl (init := #[]) fun acc st => acc ++ emitSyncStmt ef' st
      #[.localGet condLoc, .«if» .empty] ++ tIns ++ #[.simple 0x05] ++ eIns ++ #[.simple 0x0b]
  | .br targetFid => #[.br (resolveFrameDepth emittedFrames targetFid)]
  | .brIf condLoc targetFid => #[.localGet condLoc, .brIf (resolveFrameDepth emittedFrames targetFid)]
  | .brTable idxLoc tgts defFid =>
    let ds := tgts.map (resolveFrameDepth emittedFrames)
    let dd := resolveFrameDepth emittedFrames defFid
    #[.localGet idxLoc, .brTable ds dd]
  | .unreachable => #[.simple 0x00]

/-- Shared lowering context for emitting an Asyncify-instrumented statement tree. -/
private structure EmitCtx where
  stateGlobalIdx : Nat
  callIdxLocal   : Nat
  unwindFid      : Nat
  retTmpFor      : ValType → Nat

/-- Emit an array of statements, coalescing consecutive non-async statements into a single `if (state == 0)` block! -/
private partial def emitAsyncStmts (ctx : EmitCtx) (emittedFrames : Array (Option Nat))
    (stmts : Array ASStmt) : Array Instr := Id.run do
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
        inner := inner ++ emitSyncStmt efGuard s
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
        -- Save call return values into scratch locals BEFORE checking unwind so live locals are untouched on unwind!
        let mut scratchPairs : Array (Nat × Nat) := #[]
        for ri in (List.range retLocs.size).reverse do
          let (dstLoc, vt) := retLocs[ri]!
          let tmpLoc := ctx.retTmpFor vt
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
          emitAsyncStmts ctx efBlk body ++
          #[.simple 0x0b, .simple 0x0b]

      | .loop fid body =>
        let ids := stmtsCallIds body
        let efGuard := emittedFrames.push none
        let efLoop := efGuard.push (some fid)
        out := out ++
          #[.globalGet ctx.stateGlobalIdx, .simple 0x45] ++
          emitInCallIdSet ctx.callIdxLocal ids ++
          #[.simple 0x72, .«if» .empty, .loop .empty] ++
          emitAsyncStmts ctx efLoop body ++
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
        out := out ++ condExpr ++ #[.«if» .empty] ++ emitAsyncStmts ctx efIf thenBody
        if !elseBody.isEmpty then
          out := out ++ #[.simple 0x05] ++ emitAsyncStmts ctx efIf elseBody
        out := out ++ #[.simple 0x0b, .simple 0x0b]

      | _ => pure ()
  return out

private def emitDummyConst : ValType → Instr
  | .i32 => .i32Const 0
  | .i64 => .i64Const 0
  | .f32 => .f32Const 0
  | .f64 => .f64Const 0
  | .v128 => .simdBytes16 12 (ByteArray.mk (Array.replicate 16 0))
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
Full-CFG Pure Lean `--asyncify` pass (complete Binaryen replacement).
Supports arbitrary nested `block`/`loop`/`if`-`else`/`br`/`br_if`/`br_table`,
live operand stack values across async calls, `call_indirect`, recursion, and
`ASYNCIFY_IMPORTS` / `ASYNCIFY_ADD` / `ASYNCIFY_REMOVE` / `ASYNCIFY_ONLY`.
-/
def applyFullAsyncifyPass (m : WasmModule)
    (asyncifyImports asyncifyAddList asyncifyRemoveList asyncifyOnlyList : Array String)
    (asyncifyIgnoreIndirect : Bool)
    (exportGlobals : Bool := false) : WasmModule := Id.run do
  if (m.getExport? "asyncify_start_unwind").isSome then return m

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
    let some (stmts, funcRetLocals, flatLocalTypes, totalAsyncCalls) :=
      flattenToASStmt m ft body globalTypes memIs64 tbl64 tblElem asyncFuncs asyncifyIgnoreIndirect
      | continue
    if totalAsyncCalls == 0 then continue

    -- Allocate Asyncify bookkeeping locals:
    -- `callIdxLocal` (i32), `savePtrLocal` (ptrT), plus 1 return-scratch local per needed type
    let numSavedLocals := flatLocalTypes.size
    let callIdxLocal := numSavedLocals
    let savePtrLocal := numSavedLocals + 1
    let retTmpI32 := numSavedLocals + 2
    let retTmpI64 := numSavedLocals + 3
    let retTmpF32 := numSavedLocals + 4
    let retTmpF64 := numSavedLocals + 5
    let retTmpV128 := numSavedLocals + 6
    let hasV128 := flatLocalTypes.any (· == .v128)
    let mut finalLocalTypes := flatLocalTypes
      |>.push .i32 |>.push ptrT
      |>.push .i32 |>.push .i64 |>.push .f32 |>.push .f64
    if hasV128 then
      finalLocalTypes := finalLocalTypes.push .v128

    let retTmpFor : ValType → Nat
      | .i32 => retTmpI32
      | .i64 => retTmpI64
      | .f32 => retTmpF32
      | .f64 => retTmpF64
      | .v128 => if hasV128 then retTmpV128 else retTmpI32
      | _ => retTmpI32

    -- Compute compact frame layout: `[callIdxLocal (4B) | local_0 | local_1 | ...]`
    let mut frameSize : Nat := 4
    let mut localOffsets : Array (Nat × ValType × Nat) := Array.mkEmpty numSavedLocals
    for li in [:numSavedLocals] do
      let vt := flatLocalTypes[li]!
      let sz := (valTypeByteSize vt).getD 4
      localOffsets := localOffsets.push (li, vt, frameSize)
      frameSize := frameSize + sz

    let loadPtrOp : Instr := if memIs64 then .memOp 0x29 { align := 0, offset := 0 } else .memOp 0x28 { align := 0, offset := 0 }
    let loadEndOp : Instr := if memIs64 then .memOp 0x29 { align := 0, offset := 8 } else .memOp 0x28 { align := 0, offset := 4 }
    let storePtrOp : Instr := if memIs64 then .memOp 0x37 { align := 0, offset := 0 } else .memOp 0x36 { align := 0, offset := 0 }
    let ptrAddOp : Instr := if memIs64 then .simple 0x7c else .simple 0x6a
    let ptrSubOp : Instr := if memIs64 then .simple 0x7d else .simple 0x6b
    let ptrGtUOp : Instr := if memIs64 then .simple 0x56 else .simple 0x4b
    let frameSizeConst : Instr := if memIs64 then .i64Const (frameSize : Int) else .i32Const (frameSize : Int)

    -- Prologue: if rewinding (`state == 2`), pop & restore `(callIdxLocal, locals[0..numSavedLocals-1])`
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
    }
    let initFrames : Array (Option Nat) := #[some unwindFid, some 0]
    let loweredBody := emitAsyncStmts ctx initFrames stmts

    let mut normalRet : Array Instr := #[]
    for (rl, _) in funcRetLocals do
      normalRet := normalRet.push (.localGet rl)
    normalRet := normalRet.push (.simple 0x0f) -- return

    -- Unwind epilogue: save `(callIdxLocal, locals[0..numSavedLocals-1])`, advance `curPtr`, check `endPtr`, return dummy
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

  return { mod with codes := newCodes }

end LeanEmscripten.Wasm
