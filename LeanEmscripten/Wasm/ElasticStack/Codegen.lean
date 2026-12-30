import Std.Data.HashMap
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Asyncify
import LeanEmscripten.Wasm.ElasticStack.Target

namespace LeanEmscripten.Wasm

/-!
# Elastic Linear Stack — Codegen, Trampoline & Runtime Helpers
(`LeanEmscripten.Wasm.ElasticStack.Codegen`)

Contains:
1. Spill-memory & staging-area load/store emitters (`emitSpillLoadLocal`, `emitSpillStoreLocal`,
   `emitStageLoadVal`, `emitStageStoreLocal`).
2. Multi-value scratch-local indexing (`computeTypePositionIndices`, `collectMaxCallRetCounts`).
3. Structured `ASStmt` Elastic Stack lowering (`emitElasticStmts`, `emitElasticTryTableCore`,
   `isolateCallsForRethrow` with full block-depth exit restoration for `.simple 0x0f`/`.rethrow`/`.br`/`.brIf`/`.brTable`).
4. Memory & ref-table growth helpers (`computeEnsureGrowPlan` pure arithmetic spec +
   `buildEnsureHelperBody` + `buildEnsureRefTableBody`).
5. Chunked `br_table` dispatcher (`buildDispatchChunkBody`), flat trampoline (`buildTrampolineBody`),
   exception-safe boundary wrappers (`buildBoundaryWrapperBody` with ref-table GC nulling on unwind),
   and `gDepth`-isolation wrappers (`buildDepthIsolateWrapperBody`).
-/

/-- Emit a load from `memory[spillMemIdx]` at `[addrExpr + off]` into `dstLocal`. -/
def emitSpillLoadLocal (spillMemIdx : Nat) (ptrLocal : Nat) (off : Nat)
    (vt : ValType) (dstLocal : Nat) : Array Instr :=
  let ma : MemArg := { align := 0, offset := off, memIdx := some spillMemIdx }
  let loadIns : Instr := match vt with
    | .i32 => .memOp 0x28 ma
    | .i64 => .memOp 0x29 ma
    | .f32 => .memOp 0x2a ma
    | .f64 => .memOp 0x2b ma
    | .v128 => .simdMem 0 ma
    | _ => .memOp 0x28 ma
  #[.localGet ptrLocal, loadIns, .localSet dstLocal]

/-- Emit a store of `srcLocal` into `memory[spillMemIdx]` at `[ptrLocal + off]`. -/
def emitSpillStoreLocal (spillMemIdx : Nat) (ptrLocal : Nat) (off : Nat)
    (vt : ValType) (srcLocal : Nat) : Array Instr :=
  let ma : MemArg := { align := 0, offset := off, memIdx := some spillMemIdx }
  let storeIns : Instr := match vt with
    | .i32 => .memOp 0x36 ma
    | .i64 => .memOp 0x37 ma
    | .f32 => .memOp 0x38 ma
    | .f64 => .memOp 0x39 ma
    | .v128 => .simdMem 11 ma
    | _ => .memOp 0x36 ma
  #[.localGet ptrLocal, .localGet srcLocal, storeIns]

/-- Emit a load from constant staging-area address `off` in `memory[spillMemIdx]` onto operand stack. -/
def emitStageLoadVal (spillMemIdx : Nat) (off : Nat) (vt : ValType) : Array Instr :=
  let ma : MemArg := { align := 0, offset := off, memIdx := some spillMemIdx }
  let loadIns : Instr := match vt with
    | .i32 => .memOp 0x28 ma
    | .i64 => .memOp 0x29 ma
    | .f32 => .memOp 0x2a ma
    | .f64 => .memOp 0x2b ma
    | .v128 => .simdMem 0 ma
    | _ => .memOp 0x28 ma
  #[.i32Const 0, loadIns]

/-- Emit a store of `srcLocal` into constant staging-area address `off` in `memory[spillMemIdx]`. -/
def emitStageStoreLocal (spillMemIdx : Nat) (off : Nat) (vt : ValType) (srcLocal : Nat) : Array Instr :=
  let ma : MemArg := { align := 0, offset := off, memIdx := some spillMemIdx }
  let storeIns : Instr := match vt with
    | .i32 => .memOp 0x36 ma
    | .i64 => .memOp 0x37 ma
    | .f32 => .memOp 0x38 ma
    | .f64 => .memOp 0x39 ma
    | .v128 => .simdMem 11 ma
    | _ => .memOp 0x36 ma
  #[.i32Const 0, .localGet srcLocal, storeIns]

/-- Find the private `RefSpillTable` assigned to spillable reference type `vt`, if any. -/
def findRefTable? (refTables : Array RefSpillTable) (vt : ValType) : Option RefSpillTable :=
  refTables.find? (·.valType == vt)

/--
Compute staging layout for any spillable signature `ts` (supporting numeric/v128 types in
`memory[spillMemIdx][0..]` AND `funcref`/`externref`/`exnref` in `RefSpillTable[0..stageSlots)`, `#59`, `#61`).
Each entry is `(vt, isRef, byteOffsetOrRefSlot)`.
-/
def computeSpillableStageLayout (ts : Array ValType) : Array (ValType × Bool × Nat) × Nat := Id.run do
  let mut byteOff : Nat := 0
  let mut refCounts : Std.HashMap ValType Nat := {}
  let mut entries : Array (ValType × Bool × Nat) := Array.mkEmpty ts.size
  for vt in ts do
    match valTypeByteSize vt with
    | some sz =>
      let aligned := if sz == 0 then byteOff else ((byteOff + sz - 1) / sz) * sz
      entries := entries.push (vt, false, aligned)
      byteOff := aligned + sz
    | none =>
      let slot := refCounts.getD vt 0
      entries := entries.push (vt, true, slot)
      refCounts := refCounts.insert vt (slot + 1)
  return (entries, byteOff)

/-- Emit `rt.ensureFn(0)` once for each distinct `RefSpillTable` whose `valType` appears in `ts`,
ensuring the private table has been grown to at least `rt.gSp` (which is `≥ rt.stageSlots`). -/
def emitEnsureRefStages (ts : Array ValType) (refTables : Array RefSpillTable) : Array Instr := Id.run do
  let mut out : Array Instr := #[]
  for rt in refTables do
    if ts.any (· == rt.valType) then
      out := out ++ #[.i32Const 0, .call rt.ensureFn]
  return out

/-- Emit a load from the numeric staging area OR a private `RefSpillTable` staging slot (immediately nulling the table slot for GC safety). -/
def emitStageLoadValEx (spillMemIdx : Nat) (refTables : Array RefSpillTable)
    (vt : ValType) (isRef : Bool) (offOrSlot : Nat) : Array Instr :=
  if !isRef then
    emitStageLoadVal spillMemIdx offOrSlot vt
  else
    match findRefTable? refTables vt with
    | some rt =>
      #[.i32Const (offOrSlot : Int), .tableGet rt.tableIdx,
        .i32Const (offOrSlot : Int), .refNull rt.heapType, .tableSet rt.tableIdx]
    | none => #[emitDummyConst vt]

/-- Emit a store of `srcLocal` into the numeric staging area OR a private `RefSpillTable` staging slot. -/
def emitStageStoreLocalEx (spillMemIdx : Nat) (refTables : Array RefSpillTable)
    (vt : ValType) (isRef : Bool) (offOrSlot : Nat) (srcLocal : Nat) : Array Instr :=
  if !isRef then
    emitStageStoreLocal spillMemIdx offOrSlot vt srcLocal
  else
    match findRefTable? refTables vt with
    | some rt =>
      #[.i32Const (offOrSlot : Int), .localGet srcLocal, .tableSet rt.tableIdx]
    | none => #[]

/-- Compute per-position within-type indices for a result type array (fixes multi-value scratch overwrite, Bug B6). -/
def computeTypePositionIndices (ts : Array ValType) : Array Nat := Id.run do
  let mut counts : Std.HashMap ValType Nat := {}
  let mut out : Array Nat := Array.mkEmpty ts.size
  for vt in ts do
    let c := counts.getD vt 0
    out := out.push c
    counts := counts.insert vt (c + 1)
  return out

/-- Scan an `ASStmt` tree to find the maximum number of simultaneous results of each `ValType` at any `.asyncCall` (total via `fuel`). -/
def collectMaxCallRetCountsFuel : Nat → Array ASStmt → Std.HashMap ValType Nat → Std.HashMap ValType Nat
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
        m := collectMaxCallRetCountsFuel fuel b m
      | .ifElse _ _ tb eb =>
        m := collectMaxCallRetCountsFuel fuel tb m
        m := collectMaxCallRetCountsFuel fuel eb m
      | .tryLegacy _ _ b cs _ =>
        m := collectMaxCallRetCountsFuel fuel b m
        for (_, _, cb) in cs do
          m := collectMaxCallRetCountsFuel fuel cb m
      | _ => pure ()
    return m

def collectMaxCallRetCounts (stmts : Array ASStmt) (acc : Std.HashMap ValType Nat)
    : Std.HashMap ValType Nat :=
  collectMaxCallRetCountsFuel 16384 stmts acc

/-- Emit instructions to rethrow the pending exception during leaf rewind (`state == 3`). -/
def emitRewindPendingThrow (spillMemIdx : Nat) (exnMode : ElasticExnMode) : Array Instr := Id.run do
  match exnMode with
  | .none => return #[]
  | .exnref gPendingExn =>
    return #[
      .globalGet gPendingExn,
      .refNull (-23), .globalSet gPendingExn,
      .simple 0x0a -- throw_ref
    ]
  | .legacy tags gPendingTag =>
    if tags.isEmpty then return #[.simple 0x00]
    let mut out : Array Instr := #[]
    for ti in [:tags.size] do
      let (tagIdx, ps) := tags[ti]!
      let (pOffs, _) := computeStageOffsets ps
      out := out ++ #[.globalGet gPendingTag, .i32Const (ti : Int), .simple 0x46, .«if» .empty]
      for pi in [:ps.size] do
        let (off, vt) := pOffs[pi]!
        out := out ++ emitStageLoadVal spillMemIdx off vt
      out := out ++ #[.throw tagIdx, .simple 0x0b]
    out := out.push (.simple 0x00)
    return out

/-- Context for lowering an `ASStmt` tree into Elastic-Stack unwind/rewind Wasm bytecode. -/
structure ElasticEmitCtx where
  spillMemIdx        : Nat
  gState             : Nat
  gDepth             : Nat
  gIsLeaf            : Nat
  callIdxLocal       : Nat
  isLeafLocal        : Nat
  entryDepthLocal    : Nat
  unwindFid          : Nat
  retTmpFor          : ValType → Nat → Nat
  blockTypeFor       : Array ValType → BlockType
  exnMode            : ElasticExnMode
  exportWrapOf       : Std.HashMap Nat Nat -- used to isolate calls inside non-hoisted catch_all+rethrow
  rethrowPendingFn?  : Option Nat := none  -- shared `() -> ()` helper for `emitRewindPendingThrow`
  depthIsoWrapOf     : Std.HashMap Nat Nat := {}
  depthIsoIndirectOf : Std.HashMap (Nat × Nat) Nat := {}
  selfFuncIdx        : Nat := 0            -- enables O(1) native self `return_call` (`#61`)
  tailHopFnOf        : Std.HashMap Nat Nat := {} -- enables O(1) cross-target `return_call` via tail hop (`#61`)
  rethrowExportIsoOf : Std.HashMap Nat Nat := {} -- guarantees `exportWrap` enters with `gDepth == 0` (`#57`)
  refTables          : Array RefSpillTable := #[] -- private ref staging tables (`#59`, `#61`)
  gAllowFastTable    : Nat := 0            -- one-shot token distinguishing live target `call_indirect` from post-trap entry (`#57`)

/-- Emit instructions restoring `$__elastic_depth = entryDepthLocal + 1` and clearing `gAllowFastTable` inside a catch handler. -/
def emitRestoreDepthInCatch (ctx : ElasticEmitCtx) : Array Instr :=
  #[.localGet ctx.entryDepthLocal, .i32Const 1, .simple 0x6a, .globalSet ctx.gDepth,
    .i32Const 0, .globalSet ctx.gAllowFastTable]

/--
Emit a true O(1)-space tail call (`return_call` / `return_call_indirect`) from an instrumented
target function, ALWAYS beginning with `gDepth := entryDepthLocal` (proved by Theorem ES-10):
- Self tail call (`g == ctx.selfFuncIdx`): jumps directly via native `return_call g` at full CPU speed!
- Cross-target tail call (`ctx.tailHopFnOf[g] = some th`): tail-calls `$__elastic_tail_hop_g` which
  stages `g`'s args and signals an O(1)-space trampoline hop (`gIsLeaf = 1`, 0 spill frames pushed, `#61`)!
- Non-target tail call with `depthIsoWrapOf[g]`: when `entryDepthLocal == 0` jumps directly to `g`
  with zero wrapper frame; when `entryDepthLocal > 0` tail-calls `depthIsoWrap`.
- Non-spillable/root-isolated `return_call_indirect`: same `entryDepthLocal == 0` fast path + `depthIsoIndirect`.
-/
def emitElasticTailCall (ctx : ElasticEmitCtx) (argsIns : Array Instr) (callIns : Instr) : Array Instr :=
  let restoreDepth : Array Instr := #[.localGet ctx.entryDepthLocal, .globalSet ctx.gDepth]
  match callIns with
  | .returnCall g =>
    if g == ctx.selfFuncIdx then
      restoreDepth ++ argsIns ++ #[.returnCall g]
    else
      match ctx.tailHopFnOf.get? g with
      | some th =>
        restoreDepth ++ argsIns ++ #[.returnCall th]
      | none =>
        match ctx.depthIsoWrapOf.get? g with
        | some w =>
          restoreDepth ++ #[
            .localGet ctx.entryDepthLocal, .simple 0x45, -- i32.eqz
            .«if» .empty
          ] ++ argsIns ++ #[.returnCall g, .simple 0x0b] ++
            argsIns ++ #[.returnCall w]
        | none =>
          restoreDepth ++ argsIns ++ #[.returnCall g]
  | .returnCallIndirect tidx tblIdx =>
    match ctx.depthIsoIndirectOf.get? (tidx, tblIdx) with
    | some h =>
      restoreDepth ++ #[
        .localGet ctx.entryDepthLocal, .simple 0x45,
        .«if» .empty
      ] ++ argsIns ++ #[.returnCallIndirect tidx tblIdx, .simple 0x0b] ++
        argsIns ++ #[.returnCall h]
    | none =>
      restoreDepth ++ argsIns ++ #[.returnCallIndirect tidx tblIdx]
  | other =>
    restoreDepth ++ argsIns ++ #[other]

/--
Emit `try_table` where EVERY catch arm (including 0-payload `catch`/`catch_all` arms!) routes through
a trampoline that executes `onCatch` (`emitRestoreDepthInCatch`) before branching to `c.targetFid`.
Fixes Bug B9 (`try_table` catch arms previously skipped `gDepth` restoration).
-/
def emitElasticTryTableCore (blockTypeFor : Array ValType → BlockType)
    (emittedFrames : Array (Option Nat)) (fid : Nat) (catches : Array ASTryTableCatch)
    (onCatch : Array Instr) (emitBody : Array (Option Nat) → Array Instr) : Array Instr := Id.run do
  let k := catches.size
  if k == 0 then
    let efBody := emittedFrames.push (some fid)
    return #[.tryTable .empty #[]] ++ emitBody efBody ++ #[.simple 0x0b]
  else
    let mut out : Array Instr := #[.block .empty] -- $done
    let mut ef := emittedFrames.push none
    for step in [:k] do
      let ti := k - 1 - step
      let c := catches[ti]!
      let bt := blockTypeFor (c.targetLocals.map (·.2))
      out := out.push (.block bt)
      ef := ef.push none
    let mut ttCatches : Array TryTableCatch := Array.mkEmpty k
    for ti in [:k] do
      let c := catches[ti]!
      let tc : TryTableCatch := match c.kind with
        | 0 => .catch (c.tagIdx?.getD 0) ti
        | 1 => .catchRef (c.tagIdx?.getD 0) ti
        | 2 => .catchAll ti
        | _ => .catchAllRef ti
      ttCatches := ttCatches.push tc
    out := out.push (.tryTable .empty ttCatches)
    out := out ++ emitBody (ef.push (some fid))
    out := out.push (.simple 0x0b) -- end try_table
    out := out.push (.br k)        -- normal exit skips all trampolines -> $done
    for ti in [:k] do
      let c := catches[ti]!
      out := out.push (.simple 0x0b) -- end trampoline ti; stack has catch payload
      ef := ef.pop
      for ri in (List.range c.targetLocals.size).reverse do
        out := out.push (.localSet c.targetLocals[ri]!.1)
      out := out ++ onCatch
      out := out.push (.br (resolveFrameDepth ef c.targetFid))
    out := out.push (.simple 0x0b) -- end $done
    return out

/--
Isolate calls inside a non-hoisted `catch_all + rethrow` arm (fixes B12, R2-6.3, R3-1, `#57`):
1. Direct `.call`/`.returnCall` targeting `rethrowExportIsoOf` (depth-isolated `exportWrapOf`,
   guaranteeing `exportWrap` ALWAYS enters with `gDepth == 0` for `#57`!) or `exportWrapOf` /
   `depthIsoWrapOf` are redirected to their wrapper; `.callIndirect`/`.returnCallIndirect` in
   `depthIsoIndirectOf` are redirected to their per-signature isolation helper.
2. If any unisolated `.callIndirect`/`.returnCallIndirect` remains, zeroes `gDepth` for the arm
   body so `table_wrap_f` runs a self-contained root trampoline, AND tracks structured block nesting
   `relDepth` (incrementing on block/loop/if/tryLegacy/tryTable, decrementing on `end` AND
   `delegate`) to restore:
   - `gDepth := entryDepthLocal` before `.simple 0x0f` (`return`), `.returnCall`, and `.returnCallIndirect`,
   - `gDepth := entryDepthLocal + 1` before `.rethrow`, exiting `.br` (`d ≥ relDepth`), exiting
     `.brIf` (`d ≥ relDepth`, wrapped in `if { restore; br (d + 1) }`), exiting `.brTable`
     (with inner `.loop` header / inner block `end`/`delegate` re-zero when mixed internal &
     exiting targets exist), and at normal arm exit.
-/
def isolateCallsForRethrow (ctx : ElasticEmitCtx) (ins : Array Instr) : Array Instr := Id.run do
  let restoreOnRet : Array Instr := #[.localGet ctx.entryDepthLocal, .globalSet ctx.gDepth]
  let mapped := ins.map fun i =>
    match i with
    | .call f =>
      match ctx.rethrowExportIsoOf.get? f with
      | some w => .call w
      | none =>
        match ctx.exportWrapOf.get? f with
        | some w => .call w
        | none => match ctx.depthIsoWrapOf.get? f with | some w => .call w | none => i
    | .returnCall f =>
      match ctx.rethrowExportIsoOf.get? f with
      | some w => .returnCall w
      | none =>
        match ctx.exportWrapOf.get? f with
        | some w => .returnCall w
        | none => match ctx.depthIsoWrapOf.get? f with | some w => .returnCall w | none => i
    | .callIndirect tidx tblIdx =>
      match ctx.depthIsoIndirectOf.get? (tidx, tblIdx) with | some h => .call h | none => i
    | .returnCallIndirect tidx tblIdx =>
      match ctx.depthIsoIndirectOf.get? (tidx, tblIdx) with | some h => .returnCall h | none => i
    | other => other
  let hasIndirect := mapped.any fun i =>
    match i with | .callIndirect _ _ | .returnCallIndirect _ _ => true | _ => false
  let hasTailCall := mapped.any fun i =>
    match i with | .returnCall _ | .returnCallIndirect _ _ => true | _ => false
  if !hasIndirect then
    if !hasTailCall then
      return mapped
    -- Even without indirect calls, a `.returnCall` inside a non-hoisted catch arm skips `normalRet`
    -- and must restore `gDepth := entryDepthLocal` before tail-calling out of this function!
    let mut out : Array Instr := Array.mkEmpty mapped.size
    for i in mapped do
      match i with
      | .returnCall _ => out := out ++ restoreOnRet |>.push i
      | other => out := out.push other
    return out
  let restoreInFunc := emitRestoreDepthInCatch ctx
  let zeroDepth : Array Instr := #[.i32Const 0, .globalSet ctx.gDepth]
  -- Pre-scan for mixed `br_table` or inner `try_table` (both `< scanDepth` inner targets and `≥ scanDepth`
  -- exiting targets) so inner loops and `end`/`delegate` points re-zero `gDepth` cleanly (`#42`).
  let mut hasMixedBrTable := false
  let mut hasInnerTryTable := false
  let mut scanDepth : Nat := 0
  for i in mapped do
    match i with
    | .tryTable _ _ =>
      hasInnerTryTable := true
      scanDepth := scanDepth + 1
    | .block _ | .loop _ | .«if» _ | .tryLegacy _ =>
      scanDepth := scanDepth + 1
    | .simple 0x0b | .delegate _ =>
      if scanDepth > 0 then scanDepth := scanDepth - 1
    | .brTable ts defTgt =>
      let anyExit := ts.any (· ≥ scanDepth) || defTgt ≥ scanDepth
      let anyInner := ts.any (· < scanDepth) || defTgt < scanDepth
      if anyExit && anyInner then hasMixedBrTable := true
    | _ => pure ()
  let needsInnerRezero := hasMixedBrTable || hasInnerTryTable
  let mut out : Array Instr := zeroDepth
  let mut relDepth : Nat := 0
  for i in mapped do
    match i with
    | .loop _ =>
      relDepth := relDepth + 1
      out := out.push i
      if needsInnerRezero then
        out := out ++ zeroDepth
    | .block _ | .«if» _ | .tryLegacy _ | .tryTable _ _ =>
      relDepth := relDepth + 1
      out := out.push i
    | .catchLegacy _ | .simple 0x19 =>
      out := out.push i
      if relDepth > 0 then
        out := out ++ zeroDepth
    | .simple 0x0b | .delegate _ =>
      out := out.push i
      if relDepth > 0 then
        relDepth := relDepth - 1
        if needsInnerRezero then
          out := out ++ zeroDepth
    | .rethrow d =>
      out := out ++ restoreInFunc |>.push (.rethrow d)
    | .simple 0x0f =>
      out := out ++ restoreOnRet |>.push (.simple 0x0f)
    | .returnCall _ | .returnCallIndirect _ _ =>
      out := out ++ restoreOnRet |>.push i
    | .br d =>
      if d ≥ relDepth then
        out := out ++ restoreInFunc |>.push (.br d)
      else
        out := out.push (.br d)
    | .brIf d =>
      if d ≥ relDepth then
        out := out ++ #[.«if» .empty] ++ restoreInFunc ++ #[.br (d + 1), .simple 0x0b]
      else
        out := out.push (.brIf d)
    | .brTable ts defTgt =>
      let anyExit := ts.any (· ≥ relDepth) || defTgt ≥ relDepth
      if anyExit then
        out := out ++ restoreInFunc |>.push (.brTable ts defTgt)
      else
        out := out.push (.brTable ts defTgt)
    | other =>
      out := out.push other
  out := out ++ restoreInFunc
  return out

/-- Emit an Elastic-Stack instrumented `ASStmt` list (supports state 0=normal, 1=unwind, 2=rewind-ret, 3=rewind-throw; total via `fuel`). -/
def emitElasticStmtsFuel (ctx : ElasticEmitCtx) : Nat → Array (Option Nat) → Array ASStmt → Array Instr
  | 0, _, _ => #[]
  | fuel + 1, emittedFrames, stmts => Id.run do
    let mut out : Array Instr := #[]
    let mut i := 0
    while i < stmts.size do
      if (stmtCallIds stmts[i]!).isEmpty then
        let mut syncRun : Array ASStmt := #[]
        while i < stmts.size && (stmtCallIds stmts[i]!).isEmpty do
          syncRun := syncRun.push stmts[i]!
          i := i + 1
        let efGuard := emittedFrames.push none
        let mut inner : Array Instr := #[]
        for s in syncRun do
          inner := inner ++ emitSyncStmt ctx.blockTypeFor efGuard s (emitElasticTailCall ctx)
        if !inner.isEmpty then
          out := out ++ #[.globalGet ctx.gState, .simple 0x45, .«if» .empty] ++ inner ++ #[.simple 0x0b]
      else
        let s := stmts[i]!
        i := i + 1
        match s with
        | .asyncCall cid callIns retLocs =>
          let efCallIf := emittedFrames.push none
          let efElseIf := efCallIf.push none
          let efUnwIf := efElseIf.push none
          let unwDepth := resolveFrameDepth efUnwIf ctx.unwindFid

          out := out ++ #[
            .globalGet ctx.gState, .simple 0x45,
            .localGet ctx.callIdxLocal, .i32Const (cid : Int), .simple 0x46,
            .simple 0x72,
            .«if» .empty,
              .globalGet ctx.gState, .i32Const 0, .simple 0x47,
              .localGet ctx.isLeafLocal, .i32Const 0, .simple 0x47,
              .simple 0x71,
              .«if» .empty
          ]
          match ctx.exnMode with
          | .none =>
            out := out ++ #[
              .i32Const 0, .globalSet ctx.gState,
              .i32Const 0, .localSet ctx.callIdxLocal,
              .i32Const 0, .localSet ctx.isLeafLocal
            ]
            let (retLayout, _) := computeSpillableStageLayout (retLocs.map (·.2))
            for ri in [:retLocs.size] do
              if let (some (dstLoc, _), some (vt, isRef, offOrSlot)) := (retLocs[ri]?, retLayout[ri]?) then
                out := out ++ emitStageLoadValEx ctx.spillMemIdx ctx.refTables vt isRef offOrSlot |>.push (.localSet dstLoc)
          | _ =>
            let rethrowIns : Array Instr := match ctx.rethrowPendingFn? with
              | some rf => #[.call rf]
              | none => emitRewindPendingThrow ctx.spillMemIdx ctx.exnMode
            -- Check `gState == 3` once, clear state/callIdx/isLeaf once, then call shared `rethrowPendingFn` (never returns!)
            out := out ++ #[
              .globalGet ctx.gState, .i32Const 3, .simple 0x46,
              .i32Const 0, .globalSet ctx.gState,
              .i32Const 0, .localSet ctx.callIdxLocal,
              .i32Const 0, .localSet ctx.isLeafLocal,
              .«if» .empty
            ] ++ rethrowIns ++ #[.simple 0x0b]
            let (retLayout, _) := computeSpillableStageLayout (retLocs.map (·.2))
            for ri in [:retLocs.size] do
              if let (some (dstLoc, _), some (vt, isRef, offOrSlot)) := (retLocs[ri]?, retLayout[ri]?) then
                out := out ++ emitStageLoadValEx ctx.spillMemIdx ctx.refTables vt isRef offOrSlot |>.push (.localSet dstLoc)

          let isAsyncInd : Bool := match callIns.back? with
            | some (.callIndirect _ _) => true
            | _ => false
          let wrappedCallIns : Array Instr :=
            if isAsyncInd then
              #[.i32Const 1, .globalSet ctx.gAllowFastTable] ++ callIns ++ #[.i32Const 0, .globalSet ctx.gAllowFastTable]
            else callIns
          out := out.push (.simple 0x05) ++ wrappedCallIns
          let posIndices := computeTypePositionIndices (retLocs.map (·.2))
          let mut scratchPairs : Array (Nat × Nat) := #[]
          for ri in (List.range retLocs.size).reverse do
            let (dstLoc, vt) := retLocs[ri]!
            let tmpLoc := ctx.retTmpFor vt posIndices[ri]!
            out := out.push (.localSet tmpLoc)
            scratchPairs := scratchPairs.push (tmpLoc, dstLoc)
          out := out ++ #[
            .globalGet ctx.gState, .i32Const 1, .simple 0x46,
            .«if» .empty,
              .i32Const (cid : Int), .localSet ctx.callIdxLocal,
              .globalGet ctx.gIsLeaf, .localSet ctx.isLeafLocal,
              .i32Const 0, .globalSet ctx.gIsLeaf,
              .br unwDepth,
            .simple 0x0b,
            .i32Const 0, .localSet ctx.callIdxLocal,
            .i32Const 0, .localSet ctx.isLeafLocal
          ]
          for (tmpLoc, dstLoc) in scratchPairs do
            if tmpLoc != dstLoc then
              out := out.push (.localGet tmpLoc) |>.push (.localSet dstLoc)
          out := out ++ #[.simple 0x0b, .simple 0x0b]

        | .block fid body =>
          let ids := stmtsCallIds body
          let efGuard := emittedFrames.push none
          let efBlk := efGuard.push (some fid)
          out := out ++
            #[.globalGet ctx.gState, .simple 0x45] ++
            emitInCallIdSet ctx.callIdxLocal ids ++
            #[.simple 0x72, .«if» .empty, .block .empty] ++
            emitElasticStmtsFuel ctx fuel efBlk body ++
            #[.simple 0x0b, .simple 0x0b]

        | .loop fid body =>
          let ids := stmtsCallIds body
          let efGuard := emittedFrames.push none
          let efLoop := efGuard.push (some fid)
          out := out ++
            #[.globalGet ctx.gState, .simple 0x45] ++
            emitInCallIdSet ctx.callIdxLocal ids ++
            #[.simple 0x72, .«if» .empty, .loop .empty] ++
            emitElasticStmtsFuel ctx fuel efLoop body ++
            #[.simple 0x0b, .simple 0x0b]

        | .ifElse fid condLoc thenBody elseBody =>
          let thenIds := stmtsCallIds thenBody
          let elseIds := stmtsCallIds elseBody
          let allIds := thenIds ++ elseIds
          let efGuard := emittedFrames.push none
          let efIf := efGuard.push (some fid)
          out := out ++
            #[.globalGet ctx.gState, .simple 0x45] ++
            emitInCallIdSet ctx.callIdxLocal allIds ++
            #[.simple 0x72, .«if» .empty]
          let condExpr : Array Instr :=
            if thenIds.isEmpty then
              #[.globalGet ctx.gState, .simple 0x45, .localGet condLoc, .simple 0x45, .simple 0x45, .simple 0x71]
            else
              #[.globalGet ctx.gState, .simple 0x45, .localGet condLoc, .simple 0x45, .simple 0x45, .simple 0x71,
                .globalGet ctx.gState, .i32Const 2, .simple 0x4f] ++
              emitInCallIdSet ctx.callIdxLocal thenIds ++
              #[.simple 0x71, .simple 0x72]
          out := out ++ condExpr ++ #[.«if» .empty] ++ emitElasticStmtsFuel ctx fuel efIf thenBody
          if !elseBody.isEmpty then
            out := out ++ #[.simple 0x05] ++ emitElasticStmtsFuel ctx fuel efIf elseBody
          out := out ++ #[.simple 0x0b, .simple 0x0b]

        | .tryTable fid catches body =>
          let ids := stmtsCallIds body
          let efGuard := emittedFrames.push none
          out := out ++
            #[.globalGet ctx.gState, .simple 0x45] ++
            emitInCallIdSet ctx.callIdxLocal ids ++
            #[.simple 0x72, .«if» .empty] ++
            emitElasticTryTableCore ctx.blockTypeFor efGuard fid catches (emitRestoreDepthInCatch ctx)
              (fun efBody => emitElasticStmtsFuel ctx fuel efBody body) ++
            #[.simple 0x0b]

        | .tryLegacy fid caughtArmLocal body catches delegateFid =>
          let bodyIds := stmtsCallIds body
          let catchesIds := catches.foldl (init := #[]) fun acc (_, _, cb) => acc ++ stmtsCallIds cb
          let allIds := bodyIds ++ catchesIds
          let efGuard := emittedFrames.push none
          out := out ++
            #[.globalGet ctx.gState, .simple 0x45] ++
            emitInCallIdSet ctx.callIdxLocal allIds ++
            #[.simple 0x72, .«if» .empty]
          match delegateFid with
          | some dFid =>
            let dDepth := resolveFrameDepth efGuard dFid
            let efTry := efGuard.push (some fid)
            out := out ++ #[.tryLegacy .empty] ++ emitElasticStmtsFuel ctx fuel efTry body ++ #[.delegate dDepth, .simple 0x0b]
          | none =>
            let hasUntypedCatchRethrow := catches.any fun (tagOpt, _, cb) =>
              tagOpt.isNone && stmtsHasRethrow fid cb
            let hasDelegToThis := stmtsHasDelegateTo fid body
            if catchesIds.isEmpty || hasUntypedCatchRethrow || hasDelegToThis then
              let efTry := efGuard.push (some fid)
              out := out ++ #[.tryLegacy .empty] ++ emitElasticStmtsFuel ctx fuel efTry body
              for (tagOpt, cLocs, cBody) in catches do
                out := out.push (match tagOpt with | some t => .catchLegacy t | none => .simple 0x19)
                for ri in (List.range cLocs.size).reverse do
                  out := out.push (.localSet cLocs[ri]!.1)
                out := out ++ emitRestoreDepthInCatch ctx
                let syncIns := cBody.foldl (init := #[]) fun acc st => acc ++ emitSyncStmt ctx.blockTypeFor efTry st
                out := out ++ isolateCallsForRethrow ctx syncIns
              out := out ++ #[.simple 0x0b, .simple 0x0b]
            else
              let efOuterBlk := efGuard.push (some fid)
              out := out.push (.block .empty)
              out := out ++
                #[.globalGet ctx.gState, .simple 0x45] ++
                emitInCallIdSet ctx.callIdxLocal bodyIds ++
                #[.simple 0x72, .«if» .empty,
                  .globalGet ctx.gState, .simple 0x45, .«if» .empty,
                    .i32Const 0, .localSet caughtArmLocal,
                  .simple 0x0b]
              let efTryIf := efOuterBlk.push none
              let efTry := efTryIf.push none
              out := out ++ #[.tryLegacy .empty] ++ emitElasticStmtsFuel ctx fuel efTry body
              for ci in [:catches.size] do
                let (tagOpt, cLocs, _) := catches[ci]!
                out := out.push (match tagOpt with | some t => .catchLegacy t | none => .simple 0x19)
                for ri in (List.range cLocs.size).reverse do
                  out := out.push (.localSet cLocs[ri]!.1)
                out := out ++ emitRestoreDepthInCatch ctx
                out := out ++ #[.i32Const ((ci + 1) : Int), .localSet caughtArmLocal]
              out := out ++ #[.simple 0x0b, .simple 0x0b]
              for ci in [:catches.size] do
                let (tagOpt, cLocs, cBody0) := catches[ci]!
                let cBody := match tagOpt with
                  | some t => rewriteRethrow fid t cLocs cBody0
                  | none => cBody0
                let armIds := stmtsCallIds cBody
                let condArm : Array Instr :=
                  #[.globalGet ctx.gState, .simple 0x45,
                    .localGet caughtArmLocal, .i32Const ((ci + 1) : Int), .simple 0x46,
                    .simple 0x71] ++
                  (if armIds.isEmpty then #[]
                   else
                     #[.globalGet ctx.gState, .i32Const 2, .simple 0x4f] ++
                     emitInCallIdSet ctx.callIdxLocal armIds ++
                     #[.simple 0x71, .simple 0x72])
                let efArmIf := efOuterBlk.push none
                out := out ++ condArm ++ #[.«if» .empty] ++ emitElasticStmtsFuel ctx fuel efArmIf cBody ++ #[.simple 0x0b]
              out := out ++ #[.simple 0x0b, .simple 0x0b]
        | _ => pure ()
    return out

def emitElasticStmts (ctx : ElasticEmitCtx) (emittedFrames : Array (Option Nat))
    (stmts : Array ASStmt) : Array Instr :=
  emitElasticStmtsFuel ctx 16384 emittedFrames stmts

/--
Pure arithmetic specification of `$__elastic_ensure(needed)` capacity & overflow checks
(directly proved in `Proofs/ElasticStack.lean`, replacing brittle instruction-offset proofs).
Returns `none` iff the growth helper MUST trap (`unreachable`) due to:
1. `u32` wrap (`curSp + needed ≥ 2^32`), OR
2. insufficient remaining capacity (`maxPages - curPages < pagesNeeded`).
Otherwise returns `some (growPages, newLimit)` satisfying `curPages + growPages ≤ maxPages`
and `curSp + needed ≤ newLimit`.
-/
def computeEnsureGrowPlan (curSp needed curLimit curPages slabPages maxPages : Nat)
    : Option (Nat × Nat) :=
  if curSp + needed ≥ 0x100000000 then
    none
  else
    let curEnd := curSp + needed
    if curEnd ≤ curLimit then
      some (0, curLimit)
    else
      let diff := curEnd - curLimit
      let pagesNeeded := (diff - 1) / 65536 + 1
      let availPages := maxPages - curPages
      if availPages < pagesNeeded then
        none
      else
        let desired := max pagesNeeded slabPages
        let growPages := min availPages desired
        some (growPages, (curPages + growPages) * 65536)

/--
Build the `$__elastic_ensure(needed : i32)` memory-growth helper for `memory[spillMemIdx]`.
Implements `computeEnsureGrowPlan` directly in Wasm bytecode (Bug B8):
1. `u32` wrap guard: traps (`unreachable`) if `gSp + needed <_u gSp`.
2. Overflow-free page calculation: `pagesNeeded = ((curEnd - gLimit - 1) >>>_u 16) + 1`.
3. Strict capacity guard BEFORE clamping: traps (`unreachable`) if `availPages <_u pagesNeeded`.
4. Grow failure guard: traps (`unreachable`) if `memory.grow` returns `-1`.
-/
def buildEnsureHelperBody (spillMemIdx gSp gLimit slabPages maxPages : Nat) : FuncBody :=
  let instrs : Array Instr := #[
    .globalGet gSp, .localGet 0, .simple 0x6a, .localTee 1,
    -- Guard 1: u32 overflow check `curEnd <_u gSp` -> trap!
    .globalGet gSp, .simple 0x49, -- i32.lt_u
    .«if» .empty, .simple 0x00, .simple 0x0b,
    -- Need growth iff `curEnd >_u gLimit`
    .localGet 1, .globalGet gLimit, .simple 0x4b, -- i32.gt_u
    .«if» .empty,
      -- Overflow-free pagesNeeded = ((curEnd - gLimit - 1) >>>_u 16) + 1
      .localGet 1, .globalGet gLimit, .simple 0x6b,
      .i32Const 1, .simple 0x6b,
      .i32Const 16, .simple 0x76, -- i32.shr_u
      .i32Const 1, .simple 0x6a,
      .localSet 3,
      -- availPages = maxPages - memory.size spillMemIdx
      .i32Const (maxPages : Int), .memorySize spillMemIdx, .simple 0x6b,
      .localTee 2,
      -- Guard 2: STRICT capacity check BEFORE slab clamping: `availPages <_u pagesNeeded` -> trap!
      .localGet 3, .simple 0x49, -- i32.lt_u
      .«if» .empty, .simple 0x00, .simple 0x0b,
      -- growPages = min(availPages, max(pagesNeeded, slabPages))
      .localGet 3, .i32Const (slabPages : Int), .simple 0x49,
      .«if» .empty,
        .i32Const (slabPages : Int), .localSet 3,
      .simple 0x0b,
      .localGet 2, .localGet 3, .simple 0x49,
      .«if» .empty,
        .localGet 2, .localSet 3,
      .simple 0x0b,
      -- Guard 3: `memory.grow` failure check (`oldPages == -1`) -> trap!
      .localGet 3, .memoryGrow spillMemIdx, .localTee 4,
      .i32Const (-1), .simple 0x46,
      .«if» .empty, .simple 0x00, .simple 0x0b,
      -- gLimit = (oldPages + growPages) << 16
      .localGet 4, .localGet 3, .simple 0x6a,
      .i32Const 16, .simple 0x74, -- i32.shl
      .globalSet gLimit,
    .simple 0x0b,
    .simple 0x0b
  ]
  { locals := #[{ count := 4, valType := .i32 }], instrs := instrs }

/--
Build `$__elastic_ensure_ref_tbl(needed : i32)` growth helper for a private per-reftype spill table
(fixes Bug B7: preserves `exnref`/`funcref`/`externref` locals across arbitrary segment spills).
-/
def buildEnsureRefTableBody (rt : RefSpillTable) (slabEntries : Nat := 1024) (maxEntries : Nat := 1048576) : FuncBody :=
  let instrs : Array Instr := #[
    .globalGet rt.gSp, .localGet 0, .simple 0x6a, .localTee 1,
    .globalGet rt.gSp, .simple 0x49,
    .«if» .empty, .simple 0x00, .simple 0x0b,
    .localGet 1, .globalGet rt.gLimit, .simple 0x4b,
    .«if» .empty,
      .localGet 1, .globalGet rt.gLimit, .simple 0x6b, .localSet 3,
      .i32Const (maxEntries : Int), .globalGet rt.gLimit, .simple 0x6b, .localTee 2,
      .localGet 3, .simple 0x49,
      .«if» .empty, .simple 0x00, .simple 0x0b,
      .localGet 3, .i32Const (slabEntries : Int), .simple 0x49,
      .«if» .empty,
        .i32Const (slabEntries : Int), .localSet 3,
      .simple 0x0b,
      .localGet 2, .localGet 3, .simple 0x49,
      .«if» .empty,
        .localGet 2, .localSet 3,
      .simple 0x0b,
      .refNull rt.heapType, .localGet 3, .tableGrow rt.tableIdx, .localTee 4,
      .i32Const (-1), .simple 0x46,
      .«if» .empty, .simple 0x00, .simple 0x0b,
      .localGet 4, .localGet 3, .simple 0x6a, .globalSet rt.gLimit,
    .simple 0x0b,
    .simple 0x0b
  ]
  { locals := #[{ count := 4, valType := .i32 }], instrs := instrs }

/--
Build an O(1)-space cross-target tail-call helper `$__elastic_tail_hop_f` (`ft.params -> ft.results`, `#61`):
Stages `ft.params` into `memory[spillMemIdx][0..]` / `RefSpillTable[0..]`, sets `gNextFn := fid`,
`gIsLeaf := 1`, `gState := 1`, and returns dummy values directly to the caller's caller (which either
spills itself with `isLeaf = 1` or, at `export_wrap`/`trampFn`, hops directly to `fid` with ZERO
frames pushed!). Preserves Wasm `return_call` frame-pop and O(1) space semantics even across mutual
tail-call cycles and inside `try`/`try_table`.
-/
def buildTailHopHelperBody (ft : FuncType) (fid : Nat)
    (spillMemIdx gState gNextFn gIsLeaf ensureFn : Nat)
    (refTables : Array RefSpillTable) : FuncBody :=
  let (paramLayout, _) := computeSpillableStageLayout ft.params
  let stageParamsIndexed : Array Instr :=
    (Array.range ft.params.size).foldl (init := #[]) fun acc pi =>
      match paramLayout[pi]? with
      | some (vt, isRef, offOrSlot) =>
        acc ++ emitStageStoreLocalEx spillMemIdx refTables vt isRef offOrSlot pi
      | none => acc
  let dummyRets : Array Instr := ft.results.map emitDummyConst
  let instrs : Array Instr :=
    #[.i32Const 4, .call ensureFn] ++
    emitEnsureRefStages ft.params refTables ++
    stageParamsIndexed ++
    #[.i32Const (fid : Int), .globalSet gNextFn,
      .i32Const 1, .globalSet gIsLeaf,
      .i32Const 1, .globalSet gState] ++
    dummyRets ++
    #[.simple 0x0b]
  { locals := #[], instrs := instrs }

/--
Build a single dispatch chunk function `(localIdx : i32, curState : i32) -> ()` handling
up to 64 target functions via a compact `br_table` (keeping max Wasm block nesting ≤ 65!).
Allocates distinct per-position scratch locals for every multi-value numeric, vector, and
spillable reference return `ValType` (Bug B6, `#59`, `#61`).
-/
def buildDispatchChunkBody (m : WasmModule) (spillMemIdx gState : Nat)
    (chunkTargets : Array Nat) (refTables : Array RefSpillTable := #[]) : FuncBody := Id.run do
  let k := chunkTargets.size
  let mut maxCounts : Std.HashMap ValType Nat := {}
  for fIdx in chunkTargets do
    if let some ft := m.getFunctionType? fIdx then
      let mut lc : Std.HashMap ValType Nat := {}
      for rt in ft.results do lc := lc.insert rt (lc.getD rt 0 + 1)
      for (vt, c) in lc.toList do
        if c > maxCounts.getD vt 0 then maxCounts := maxCounts.insert vt c

  let mut decls : Array LocalDecl := #[]
  let mut nextLoc : Nat := 2
  let mut tmpPools : Std.HashMap ValType (Array Nat) := {}
  for vt in #[ValType.i32, ValType.i64, ValType.f32, ValType.f64, ValType.v128,
              ValType.funcref, ValType.externref, ValType.exnref] do
    let cnt := maxCounts.getD vt 0
    if cnt > 0 then
      let mut pool : Array Nat := Array.mkEmpty cnt
      for _ in [:cnt] do
        pool := pool.push nextLoc
        nextLoc := nextLoc + 1
      decls := decls.push { count := cnt, valType := vt }
      tmpPools := tmpPools.insert vt pool

  let tmpFor (vt : ValType) (pos : Nat) : Nat :=
    ((tmpPools.get? vt).bind (fun p => p[pos]?)).getD 2

  let mut instrs : Array Instr := #[.block .empty]
  for _ in [:k] do
    instrs := instrs.push (.block .empty)
  let targets := Array.range k
  instrs := instrs ++ #[.localGet 0, .brTable targets k]

  for ci in [:k] do
    let fIdx := chunkTargets.getD ci 0
    let ft := m.getFunctionType? fIdx |>.getD { params := #[], results := #[] }
    let (paramLayout, _) := computeSpillableStageLayout ft.params
    let (retLayout, _) := computeSpillableStageLayout ft.results
    let posIndices := computeTypePositionIndices ft.results
    instrs := instrs.push (.simple 0x0b)
    if !ft.params.isEmpty then
      for pi in [:ft.params.size] do
        if let some (vt, isRef, offOrSlot) := paramLayout[pi]? then
          instrs := instrs ++ #[
            .localGet 1, .simple 0x45,
            .«if» (.valType vt)
          ] ++ emitStageLoadValEx spillMemIdx refTables vt isRef offOrSlot ++ #[
            .simple 0x05,
            emitDummyConst vt,
            .simple 0x0b
          ]
    instrs := instrs.push (.call fIdx)
    if !ft.results.isEmpty then
      for ri in (List.range ft.results.size).reverse do
        if let (some rt, some pos) := (ft.results[ri]?, posIndices[ri]?) then
          instrs := instrs.push (.localSet (tmpFor rt pos))
      instrs := instrs ++ #[.globalGet gState, .simple 0x45, .«if» .empty]
      instrs := instrs ++ emitEnsureRefStages ft.results refTables
      for ri in [:ft.results.size] do
        if let (some (vt, isRef, offOrSlot), some pos) := (retLayout[ri]?, posIndices[ri]?) then
          instrs := instrs ++ emitStageStoreLocalEx spillMemIdx refTables vt isRef offOrSlot (tmpFor vt pos)
      instrs := instrs.push (.simple 0x0b)
    instrs := instrs.push (.br (k - 1 - ci))

  instrs := instrs.push (.simple 0x0b)
  instrs := instrs.push (.simple 0x0b)
  return { locals := decls, instrs := instrs }

/-- Emit binary-search dispatch over `chunkFuncs[lo..hi)` on `chunkIdxLocal` (max nesting ≤ log2(numChunks), total via `hi - lo`!). -/
def emitChunkBinarySearch (chunkFuncs : Array Nat) (chunkIdxLocal localIdxLocal curStateLocal : Nat)
    (lo hi : Nat) : Array Instr :=
  if h1 : hi <= lo then #[.simple 0x00]
  else if h2 : lo + 1 = hi then
    #[.localGet localIdxLocal, .localGet curStateLocal, .call (chunkFuncs[lo]?.getD 0)]
  else
    let mid := (lo + hi) / 2
    #[.localGet chunkIdxLocal, .i32Const (mid : Int), .simple 0x49, .«if» .empty] ++
    emitChunkBinarySearch chunkFuncs chunkIdxLocal localIdxLocal curStateLocal lo mid ++
    #[.simple 0x05] ++
    emitChunkBinarySearch chunkFuncs chunkIdxLocal localIdxLocal curStateLocal mid hi ++
    #[.simple 0x0b]
termination_by hi - lo
decreasing_by
  all_goals simp_wf
  all_goals omega

/--
Build the flat `__elastic_trampoline(initNextFn : i32, baseSegDepth : i32) -> ()` loop.
Supports both normal segment spilling (`gIsLeaf == 0`, pushing `curFn` marker and incrementing
`gSegDepth`) AND O(1)-space cross-target tail-call hops (`gIsLeaf == 1`, zero frames pushed, `#61`).
Runs `initNextFn` and all nested segments iteratively at constant native depth until `gSegDepth`
returns to `baseSegDepth`, propagating multi-value numeric/ref return values AND exceptions:
- Under Modern Exnref EH (`-sWASM_LEGACY_EXCEPTIONS=0`), `catch_all_ref` + `throw_ref`
  propagates ALL Wasm tags (any arity, incl. `__cpp_exception` and `__c_longjmp`) AND
  foreign JS exceptions through parent-segment C++ RAII destructors.
- Under Legacy Wasm EH (`-sWASM_LEGACY_EXCEPTIONS=1`), propagates all declared Wasm tags
  (`__cpp_exception`, 2-param `__c_longjmp`, etc.); foreign JS exceptions bypass `trampFn`
  straight to the boundary wrapper.
-/
def buildTrampolineBody (spillMemIdx gDepth gState gSp gNextFn gSegDepth gIsLeaf ensureFn : Nat)
    (chunkFuncs : Array Nat) (exnMode : ElasticExnMode) (refTables : Array RefSpillTable)
    (rethrowPendingFn? : Option Nat := none) : FuncBody := Id.run do
  -- param 0 = initNextFn, param 1 = baseSegDepth
  let baseSegDepth := 1
  let curFn := 2
  let curState := 3
  let threw := 4
  let chunkIdx := 5
  let localIdx := 6
  let mut nextLoc : Nat := 7
  let mut decls : Array LocalDecl := #[{ count := 5, valType := .i32 }]

  let mut tagTmpPools : Std.HashMap ValType (Array Nat) := {}
  match exnMode with
  | .legacy tags _ =>
    let mut maxTagCounts : Std.HashMap ValType Nat := {}
    for (_, ps) in tags do
      let mut lc : Std.HashMap ValType Nat := {}
      for vt in ps do lc := lc.insert vt (lc.getD vt 0 + 1)
      for (vt, c) in lc.toList do
        if c > maxTagCounts.getD vt 0 then maxTagCounts := maxTagCounts.insert vt c
    for vt in #[ValType.i32, ValType.i64, ValType.f32, ValType.f64, ValType.v128] do
      let cnt := maxTagCounts.getD vt 0
      if cnt > 0 then
        let mut pool : Array Nat := Array.mkEmpty cnt
        for _ in [:cnt] do
          pool := pool.push nextLoc
          nextLoc := nextLoc + 1
        decls := decls.push { count := cnt, valType := vt }
        tagTmpPools := tagTmpPools.insert vt pool
  | _ => pure ()
  let tagTmpFor (vt : ValType) (pos : Nat) : Nat :=
    ((tagTmpPools.get? vt).bind (fun p => p[pos]?)).getD 1

  let dispatchCall : Array Instr :=
    #[.localGet curFn, .i32Const 6, .simple 0x76, .localSet chunkIdx,
      .localGet curFn, .i32Const 63, .simple 0x71, .localSet localIdx] ++
    emitChunkBinarySearch chunkFuncs chunkIdx localIdx curState 0 chunkFuncs.size

  let guardedDispatch : Array Instr :=
    match exnMode with
    | .none => dispatchCall
    | .exnref gPendingExn =>
      #[.block .empty, .block (.valType .exnref), .tryTable .empty #[.catchAllRef 0]] ++
      dispatchCall ++ #[
        .simple 0x0b,
        .br 1,
        .simple 0x0b,
        .globalSet gPendingExn,
        .i32Const 1, .localSet threw,
        .i32Const 0, .globalSet gState,
        .simple 0x0b
      ]
    | .legacy tags gPendingTag => Id.run do
      let mut out : Array Instr := #[.tryLegacy .empty] ++ dispatchCall
      for ti in [:tags.size] do
        if let some (tagIdx, ps) := tags[ti]? then
          let (pOffs, _) := computeStageOffsets ps
          let posIndices := computeTypePositionIndices ps
          out := out.push (.catchLegacy tagIdx)
          for pi in (List.range ps.size).reverse do
            if let (some vt, some pos) := (ps[pi]?, posIndices[pi]?) then
              out := out.push (.localSet (tagTmpFor vt pos))
          for pi in [:ps.size] do
            if let (some (off, vt), some pos) := (pOffs[pi]?, posIndices[pi]?) then
              out := out ++ emitStageStoreLocal spillMemIdx off vt (tagTmpFor vt pos)
          out := out ++ #[
            .i32Const (ti : Int), .globalSet gPendingTag,
            .i32Const 1, .localSet threw,
            .i32Const 0, .globalSet gState
          ]
      out := out.push (.simple 0x0b)
      return out

  let finishThrow : Array Instr :=
    match exnMode with
    | .none => #[]
    | _ =>
      let rethrowIns : Array Instr := match rethrowPendingFn? with
        | some rf => #[.call rf]
        | none => emitRewindPendingThrow spillMemIdx exnMode
      #[.localGet threw, .«if» .empty] ++ rethrowIns ++ #[.simple 0x0b]

  let _ := refTables
  let spStoreMa : MemArg := { align := 0, offset := 0, memIdx := some spillMemIdx }
  let spLoadMa : MemArg := { align := 0, offset := 0, memIdx := some spillMemIdx }

  let instrs : Array Instr := #[
    .localGet 0, .localSet curFn,
    .i32Const 0, .localSet curState,
    .loop .empty,
      .i32Const 0, .globalSet gDepth,
      .localGet curState, .globalSet gState,
      .i32Const 0, .localSet threw
  ] ++ guardedDispatch ++ #[
      .globalGet gState, .i32Const 1, .simple 0x46,
      .«if» .empty,
        -- Only push `curFn` marker and grow `gSegDepth` when frames were actually spilled (`gIsLeaf == 0`).
        -- When `gIsLeaf == 1`, `curFn` performed a pure O(1)-space tail hop (`#61`) with 0 frames pushed!
        .globalGet gIsLeaf, .simple 0x45,
        .«if» .empty,
          .i32Const 4, .call ensureFn,
          .globalGet gSp, .localGet curFn, .memOp 0x36 spStoreMa,
          .globalGet gSp, .i32Const 4, .simple 0x6a, .globalSet gSp,
          .globalGet gSegDepth, .i32Const 1, .simple 0x6a, .globalSet gSegDepth,
        .simple 0x0b,
        .i32Const 0, .globalSet gIsLeaf,
        .globalGet gNextFn, .localSet curFn,
        .i32Const 0, .localSet curState,
        .br 1,
      .simple 0x05,
        .globalGet gSegDepth, .localGet baseSegDepth, .simple 0x4b,
        .«if» .empty,
          .globalGet gSp, .i32Const 4, .simple 0x6b, .localTee localIdx, .globalSet gSp,
          .localGet localIdx, .memOp 0x28 spLoadMa, .localSet curFn,
          .globalGet gSegDepth, .i32Const 1, .simple 0x6b, .globalSet gSegDepth,
          .i32Const 3, .i32Const 2, .localGet threw, .simple 0x1b, .localSet curState,
          .br 2,
        .simple 0x0b,
      .simple 0x0b,
    .simple 0x0b,
    .i32Const 0, .globalSet gState
  ] ++ finishThrow ++ #[.simple 0x0b]

  return { locals := decls, instrs := instrs }

/--
Pure trap-recovery sanitization prefix emitted at the start of every root boundary wrapper (`#57`):
Because every legitimate entry into `guardedRoot` has `gState == 0 ∧ gDepth == 0` (enforced by
`depthIsoWrap`, `depthIsoIndirect`, and `rethrowExportIsoOf`), observing `gState != 0 || gDepth != 0`
uniquely identifies a prior WebAssembly trap (`unreachable` from `ELASTIC_STACK_MAX_BYTES`,
div-by-zero, OOB) that bypassed Wasm EH. Sanitizes all Elastic Stack globals (`gState`, `gDepth`,
`gSegDepth`, `gIsLeaf`, `gSp := argBufSize`) and nulls/resets every `RefSpillTable` before saving
caller state, preventing silent frame resumption corruption or spill-memory leaks on subsequent calls!
-/
def emitTrapRecoveryRefTableSanitize (rt : RefSpillTable) : Array Instr := #[
  .globalGet rt.gLimit, .i32Const 0, .simple 0x47, -- only touch table if grown (`rt.gLimit != 0`)
  .«if» .empty,
    .block .empty,
      .loop .empty,
        .globalGet rt.gSp, .simple 0x45, -- rt.gSp == 0
        .brIf 1,
        .globalGet rt.gSp, .i32Const 1, .simple 0x6b, .globalSet rt.gSp,
        .globalGet rt.gSp, .refNull rt.heapType, .tableSet rt.tableIdx,
        .br 0,
      .simple 0x0b,
    .simple 0x0b,
  .simple 0x0b,
  .i32Const (rt.stageSlots : Int), .globalSet rt.gSp
]

def emitTrapRecoverySanitize (gDepth gState gSp gSegDepth gIsLeaf gAllowFastTable argBufSize : Nat)
    (refTables : Array RefSpillTable) : Array Instr :=
  let resetGlobals : Array Instr := #[
    .i32Const 0, .globalSet gState,
    .i32Const 0, .globalSet gDepth,
    .i32Const 0, .globalSet gSegDepth,
    .i32Const 0, .globalSet gIsLeaf,
    .i32Const 0, .globalSet gAllowFastTable,
    .i32Const (u32ToSignedI32 argBufSize), .globalSet gSp
  ]
  let resetRefTables : Array Instr :=
    refTables.foldl (init := #[]) fun acc rt => acc ++ emitTrapRecoveryRefTableSanitize rt
  #[.globalGet gState, .i32Const 0, .simple 0x47,
    .globalGet gDepth, .i32Const 0, .simple 0x47,
    .simple 0x72, -- gState != 0 || gDepth != 0
    .«if» .empty] ++ resetGlobals ++ resetRefTables ++ #[.simple 0x0b]

/--
Build a boundary wrapper for instrumented function `fIdx` (with compact ID `fid`):
- When `alwaysRoot = true` (`export_wrap_f`, used for exports, `start`, ALL uninstrumented direct call
  sites, and `rethrowExportIsoOf`): FIRST runs `emitTrapRecoverySanitize` (`#57`), THEN saves
  `gDepth`/`gSegDepth`/`gSp`/`gRefSp`s, sets `gDepth := 0`, runs `rootCore` inside an exception-safe
  guard (`catch_all` or `catch_all_ref` when EH is enabled), nulls popped ref-table slots to avoid GC
  retention, and restores all globals on both normal AND exceptional exit (fixes Bugs B4, B10, `#57`, `#61`).
- When `alwaysRoot = false` (`table_wrap_f`, used for indirect table entries):
  atomically consumes the one-shot `gAllowFastTable` token (`0` after ANY prior trap inside a target!)
  and forwards directly to `fIdx` ONLY if `token != 0 && gDepth != 0 && gState != 1`; otherwise runs
  the SAME trap-safe & exception-safe `guardedRoot`!
-/
def buildBoundaryWrapperBody (ft : FuncType) (fIdx fid : Nat)
    (spillMemIdx gDepth gState gSp gNextFn gSegDepth gIsLeaf gAllowFastTable argBufSize ensureFn trampFn : Nat)
    (exnMode : ElasticExnMode) (refTables : Array RefSpillTable) (alwaysRoot : Bool) : FuncBody :=
  let nParams := ft.params.size
  let savedDepthLocal := nParams
  let savedSegDepthLocal := nParams + 1
  let savedSpLocal := nParams + 2
  let savedRefLocs : Array (Nat × RefSpillTable) :=
    refTables.mapIdx fun idx rt => (nParams + 3 + idx, rt)
  let retBase := nParams + 3 + refTables.size
  let retLocs : Array (Nat × ValType) :=
    ft.results.mapIdx fun idx rt => (retBase + idx, rt)
  let (retLayout, _) := computeSpillableStageLayout ft.results
  let spMa : MemArg := { align := 0, offset := 0, memIdx := some spillMemIdx }

  let pushArgs : Array Instr := (Array.range nParams).map .localGet
  let saveRets : Array Instr :=
    ((List.range retLocs.size).reverse).foldl (init := #[]) fun acc ri =>
      match retLocs[ri]? with
      | some (rl, _) => acc.push (.localSet rl)
      | none => acc
  let loadStagedRets : Array Instr :=
    (Array.range retLocs.size).foldl (init := #[]) fun acc ri =>
      match retLocs[ri]?, retLayout[ri]? with
      | some (dstLoc, _), some (vt, isRef, offOrSlot) =>
        acc ++ emitStageLoadValEx spillMemIdx refTables vt isRef offOrSlot |>.push (.localSet dstLoc)
      | _, _ => acc
  let pushRets : Array Instr := retLocs.map fun (rl, _) => .localGet rl

  let trapSanitize := emitTrapRecoverySanitize gDepth gState gSp gSegDepth gIsLeaf gAllowFastTable argBufSize refTables
  let saveRefSps : Array Instr :=
    savedRefLocs.foldl (init := #[]) fun acc (loc, rt) =>
      acc ++ #[.globalGet rt.gSp, .localSet loc]
  let saveAllState : Array Instr :=
    trapSanitize ++ #[
      .globalGet gDepth, .localSet savedDepthLocal,
      .globalGet gSegDepth, .localSet savedSegDepthLocal,
      .globalGet gSp, .localSet savedSpLocal
    ] ++ saveRefSps ++ #[.i32Const 0, .globalSet gDepth]

  let restoreRefsOnExn : Array Instr :=
    savedRefLocs.foldl (init := #[]) fun acc (loc, rt) =>
      acc ++ #[
        .block .empty,
          .loop .empty,
            .globalGet rt.gSp, .localGet loc, .simple 0x4d, -- i32.le_u
            .brIf 1,
            .globalGet rt.gSp, .i32Const 1, .simple 0x6b, .globalSet rt.gSp,
            .globalGet rt.gSp, .refNull rt.heapType, .tableSet rt.tableIdx,
            .br 0,
          .simple 0x0b,
        .simple 0x0b,
        .localGet loc, .globalSet rt.gSp
      ]
  let restoreOnExn : Array Instr := #[
    .localGet savedDepthLocal, .globalSet gDepth,
    .i32Const 0, .globalSet gState,
    .i32Const 0, .globalSet gIsLeaf,
    .i32Const 0, .globalSet gAllowFastTable,
    .localGet savedSegDepthLocal, .globalSet gSegDepth,
    .localGet savedSpLocal, .globalSet gSp
  ] ++ restoreRefsOnExn

  let rootCore : Array Instr :=
    pushArgs ++ #[.call fIdx] ++ saveRets ++ #[
      .globalGet gState, .i32Const 1, .simple 0x46,
      .«if» .empty,
        .globalGet gIsLeaf, .simple 0x45,
        .«if» .empty,
          .i32Const 4, .call ensureFn,
          .globalGet gSp, .i32Const (fid : Int), .memOp 0x36 spMa,
          .globalGet gSp, .i32Const 4, .simple 0x6a, .globalSet gSp,
          .globalGet gSegDepth, .i32Const 1, .simple 0x6a, .globalSet gSegDepth,
        .simple 0x0b,
        .i32Const 0, .globalSet gIsLeaf,
        .globalGet gNextFn, .localGet savedSegDepthLocal, .call trampFn
    ] ++ loadStagedRets ++ #[.simple 0x0b]

  let guardedRoot : Array Instr :=
    match exnMode with
    | .none =>
      saveAllState ++ rootCore ++ #[.localGet savedDepthLocal, .globalSet gDepth]
    | .legacy _ _ =>
      saveAllState ++ #[.tryLegacy .empty] ++ rootCore ++ #[
        .simple 0x19
      ] ++ restoreOnExn ++ #[
        .rethrow 0,
        .simple 0x0b,
        .localGet savedDepthLocal, .globalSet gDepth
      ]
    | .exnref _ =>
      saveAllState ++ #[
        .block .empty,
          .block (.valType .exnref),
            .tryTable .empty #[.catchAllRef 0]
      ] ++ rootCore ++ #[
            .simple 0x0b,
            .br 1,
          .simple 0x0b
      ] ++ restoreOnExn ++ #[
          .simple 0x0a,
        .simple 0x0b,
        .localGet savedDepthLocal, .globalSet gDepth
      ]

  let decls : Array LocalDecl :=
    #[{ count := 3 + savedRefLocs.size, valType := .i32 }] ++
    ft.results.map fun rt => { count := 1, valType := rt }

  if !alwaysRoot then
    let instrs : Array Instr := #[
      .globalGet gAllowFastTable, .i32Const 0, .simple 0x47,
      .i32Const 0, .globalSet gAllowFastTable, -- consume one-shot token immediately before anything can trap!
      .globalGet gDepth, .i32Const 0, .simple 0x47,
      .simple 0x71,
      .globalGet gState, .i32Const 1, .simple 0x47,
      .simple 0x71, -- token != 0 && gDepth != 0 && gState != 1 (`#57`: immune to post-trap stale gDepth!)
      .«if» .empty
    ] ++ pushArgs ++ #[.call fIdx, .simple 0x0f, .simple 0x0b] ++
      guardedRoot ++ pushRets ++ #[.simple 0x0b]
    { locals := decls, instrs := instrs }
  else
    { locals := decls, instrs := guardedRoot ++ pushRets ++ #[.simple 0x0b] }

/--
Build a lightweight `gDepth`-isolation wrapper for any non-target callee (import, `IGNORE_INDIRECT`
intermediary, `!isStorableFunc` helper, or `EXCLUDE` function) reachable from `finalTargetSet`:
consumes any pending `gAllowFastTable` token, saves `gDepth`, zeroes `gDepth` before leaving
`finalTargetSet` so any re-entrant call back into an instrumented function (e.g. via
`wasmTable.get(fnPtr)` or indirect/direct calls) always sees `gDepth == 0` and installs a root
trampoline (fixes Bugs B5, R2-1, R2-2, `#57`!), and restores `gDepth` on both normal and exceptional return.
-/
def buildDepthIsolateWrapperBody (ft : FuncType) (calleeIdx gDepth : Nat)
    (exnMode : ElasticExnMode) (gAllowFastTable? : Option Nat := none) : FuncBody := Id.run do
  let nParams := ft.params.size
  let savedDepthLocal := nParams
  let mut retLocs : Array (Nat × ValType) := #[]
  let mut nextLoc := nParams + 1
  for rt in ft.results do
    retLocs := retLocs.push (nextLoc, rt)
    nextLoc := nextLoc + 1

  let mut pushArgs : Array Instr := Array.mkEmpty nParams
  for p in [:nParams] do pushArgs := pushArgs.push (.localGet p)
  let mut saveRets : Array Instr := #[]
  for ri in (List.range retLocs.size).reverse do
    saveRets := saveRets.push (.localSet retLocs[ri]!.1)
  let mut pushRets : Array Instr := Array.mkEmpty retLocs.size
  for (rl, _) in retLocs do pushRets := pushRets.push (.localGet rl)

  let clearTok : Array Instr := match gAllowFastTable? with
    | some g => #[.i32Const 0, .globalSet g]
    | none => #[]
  let callCore : Array Instr := pushArgs ++ #[.call calleeIdx] ++ saveRets
  let bodyIns : Array Instr :=
    match exnMode with
    | .none =>
      clearTok ++
      #[.globalGet gDepth, .localSet savedDepthLocal,
        .i32Const 0, .globalSet gDepth] ++ callCore ++
      #[.localGet savedDepthLocal, .globalSet gDepth] ++ pushRets ++ #[.simple 0x0b]
    | .legacy _ _ =>
      clearTok ++
      #[.globalGet gDepth, .localSet savedDepthLocal,
        .i32Const 0, .globalSet gDepth,
        .tryLegacy .empty] ++ callCore ++ #[
        .simple 0x19,
          .localGet savedDepthLocal, .globalSet gDepth,
          .rethrow 0,
        .simple 0x0b,
        .localGet savedDepthLocal, .globalSet gDepth
      ] ++ pushRets ++ #[.simple 0x0b]
    | .exnref _ =>
      clearTok ++
      #[.globalGet gDepth, .localSet savedDepthLocal,
        .i32Const 0, .globalSet gDepth,
        .block .empty,
          .block (.valType .exnref),
            .tryTable .empty #[.catchAllRef 0]] ++ callCore ++ #[
            .simple 0x0b,
            .br 1,
          .simple 0x0b,
          .localGet savedDepthLocal, .globalSet gDepth,
          .simple 0x0a,
        .simple 0x0b,
        .localGet savedDepthLocal, .globalSet gDepth
      ] ++ pushRets ++ #[.simple 0x0b]

  let mut decls : Array LocalDecl := #[{ count := 1, valType := .i32 }]
  for rt in ft.results do decls := decls.push { count := 1, valType := rt }
  return { locals := decls, instrs := bodyIns }

/--
Build a per-signature `gDepth`-isolation helper for `call_indirect (type $tidx) (table $tableIdx)`
invoked from inside `finalTargetList` when `forceRootTableWrap = true` (`IGNORE_INDIRECT=1` or
`ELASTIC_STACK_ONLY`).
Signature: `(ft.params ++ #[idxType]) -> ft.results`, matching the exact operand stack contract of
`call_indirect tidx tableIdx` (and `return_call_indirect tidx tableIdx`).
Replaces O(|table|) per-callee `elements` wrappers with O(|signatures|) call-site helpers (~10-50
even on 172k-function binaries like Lean 4), leaving `m.elements` and all uninstrumented indirect
calls 100% untouched with zero extra frames and zero `try/catch_all` overhead!
-/
def buildDepthIsolateIndirectBody (ft : FuncType) (tidx tableIdx gDepth : Nat)
    (exnMode : ElasticExnMode) : FuncBody := Id.run do
  let nParams := ft.params.size
  let idxParam := nParams
  let savedDepthLocal := nParams + 1
  let mut retLocs : Array (Nat × ValType) := #[]
  let mut nextLoc := nParams + 2
  for rt in ft.results do
    retLocs := retLocs.push (nextLoc, rt)
    nextLoc := nextLoc + 1

  let mut pushArgs : Array Instr := Array.mkEmpty (nParams + 1)
  for p in [:nParams] do pushArgs := pushArgs.push (.localGet p)
  pushArgs := pushArgs.push (.localGet idxParam)
  let mut saveRets : Array Instr := #[]
  for ri in (List.range retLocs.size).reverse do
    saveRets := saveRets.push (.localSet retLocs[ri]!.1)
  let mut pushRets : Array Instr := Array.mkEmpty retLocs.size
  for (rl, _) in retLocs do pushRets := pushRets.push (.localGet rl)

  let callCore : Array Instr := pushArgs ++ #[.callIndirect tidx tableIdx] ++ saveRets
  let bodyIns : Array Instr :=
    match exnMode with
    | .none =>
      #[.globalGet gDepth, .localSet savedDepthLocal,
        .i32Const 0, .globalSet gDepth] ++ callCore ++
      #[.localGet savedDepthLocal, .globalSet gDepth] ++ pushRets ++ #[.simple 0x0b]
    | .legacy _ _ =>
      #[.globalGet gDepth, .localSet savedDepthLocal,
        .i32Const 0, .globalSet gDepth,
        .tryLegacy .empty] ++ callCore ++ #[
        .simple 0x19,
          .localGet savedDepthLocal, .globalSet gDepth,
          .rethrow 0,
        .simple 0x0b,
        .localGet savedDepthLocal, .globalSet gDepth
      ] ++ pushRets ++ #[.simple 0x0b]
    | .exnref _ =>
      #[.globalGet gDepth, .localSet savedDepthLocal,
        .i32Const 0, .globalSet gDepth,
        .block .empty,
          .block (.valType .exnref),
            .tryTable .empty #[.catchAllRef 0]] ++ callCore ++ #[
            .simple 0x0b,
            .br 1,
          .simple 0x0b,
          .localGet savedDepthLocal, .globalSet gDepth,
          .simple 0x0a,
        .simple 0x0b,
        .localGet savedDepthLocal, .globalSet gDepth
      ] ++ pushRets ++ #[.simple 0x0b]

  let mut decls : Array LocalDecl := #[{ count := 1, valType := .i32 }]
  for rt in ft.results do decls := decls.push { count := 1, valType := rt }
  return { locals := decls, instrs := bodyIns }

end LeanEmscripten.Wasm
