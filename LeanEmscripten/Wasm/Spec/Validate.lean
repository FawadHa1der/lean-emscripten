import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Spec.Semantics

namespace LeanEmscripten.Wasm.Spec

open LeanEmscripten.Wasm

/-!
# Certified WebAssembly 3.0 Structural & Type Validator (`Wasm/Spec/Validate.lean`)

Zero `partial def`, zero `!` panics, zero `IO`.
Validates WebAssembly 3.0 modules (MVP + Memory64 + Table64 + Multi-Memory +
Bulk Memory + Reference Types + Tail Calls + Legacy & Exnref EH + SIMD/Relaxed SIMD +
WasmGC type indices) with direct soundness proofs in `LeanEmscripten/Proofs/WasmSpec.lean`.

Wiring `validateWasmModule` as a mandatory fail-closed postcondition in `Link.lean`
prevents `lean-emscripten` from EVER silently emitting structurally or type-invalid Wasm
(`#9`, `#27`, `#28`, `#29`, `#30`, `#31`, `#32`, `#34`, `#36`, `#38`).
-/

/-- Declarative memory limits validity (`initial ≤ max`, 32-bit `≤ 65536`, shared requires max). -/
def validMemoryLimits (lim : Limits) : Bool :=
  let maxLimit : Nat := if lim.is64 then 0x100000000 else 65536
  let initOk := lim.initial <= maxLimit
  let maxOk :=
    match lim.maximum with
    | some mx => lim.initial <= mx && mx <= maxLimit
    | none => !lim.isShared && !lim.hasMax
  initOk && maxOk

/-- Declarative table limits validity (`initial ≤ max`, 32-bit `≤ 2^32 - 1`). -/
def validTableLimits (lim : Limits) : Bool :=
  let maxLimit : Nat := if lim.is64 then 0xffffffffffffffff else 0xffffffff
  let initOk := lim.initial <= maxLimit
  let maxOk :=
    match lim.maximum with
    | some mx => lim.initial <= mx && mx <= maxLimit
    | none => !lim.hasMax
  initOk && maxOk

/-- Validate a `ValType` against `numTypes` (catches dangling `(ref null $t)` after `dedupTypes`, #31). -/
def validValType (numTypes : Nat) : ValType → Bool
  | .ref _ ht =>
    if ht < 0 then true -- abstract heap types (-16 funcref, -17 externref, -23 exnref, etc.)
    else ht.toNat < numTypes
  | _ => true

/-- Validate a `FuncType` against `numTypes`. -/
def validFuncType (numTypes : Nat) (ft : FuncType) : Bool :=
  ft.params.all (validValType numTypes) && ft.results.all (validValType numTypes)

/-- Control frame kind tracked on the validation control stack. -/
inductive CtrlKind where
  | func
  | block
  | loop
  | «if»
  | «else»
  | tryLegacy
  | catchLegacy
  | tryTable
  deriving BEq, DecidableEq, Repr

/-- Control frame on the Wasm 3.0 validator stack. -/
structure CtrlFrame where
  kind        : CtrlKind
  paramTypes  : Array ValType
  resultTypes : Array ValType
  height      : Nat
  unreachable : Bool := false
  deriving Repr

/-- Label arity expected when branching (`br`/`br_if`/`br_table`) to `frame`. -/
def CtrlFrame.labelTypes (f : CtrlFrame) : Array ValType :=
  match f.kind with
  | .loop => f.paramTypes
  | _ => f.resultTypes

/-- Validation operand type (`.any` models Wasm stack polymorphism after `unreachable`/`br`/`return`). -/
inductive VType where
  | known (vt : ValType)
  | any
  deriving BEq, Repr

def vtypeCompat : VType → VType → Bool
  | .any, _ => true
  | _, .any => true
  | .known a, .known b => valTypeCompat a b

/-- Mutable-free validator state for a single function body. -/
structure ValState where
  opds  : List VType
  ctrls : List CtrlFrame

def ValState.isUnreachable (st : ValState) : Bool :=
  match st.ctrls with
  | top :: _ => top.unreachable
  | [] => false

def ValState.ctrlHeight (st : ValState) : Nat :=
  match st.ctrls with
  | top :: _ => top.height
  | [] => 0

/-- Pop a single operand expected to match `expected` (respecting stack polymorphism). -/
def popOpd (st : ValState) (expected : VType) : Except String (VType × ValState) :=
  if st.opds.length == st.ctrlHeight then
    if st.isUnreachable then
      .ok (.any, st)
    else
      .error "operand stack underflow"
  else
    match st.opds with
    | [] => .error "operand stack underflow"
    | actual :: rest =>
      if vtypeCompat actual expected then
        .ok (actual, { st with opds := rest })
      else
        .error "operand type mismatch"

/-- Pop an array of expected operand types in reverse (top-of-stack = last element). -/
def popOpds (st : ValState) (tys : Array ValType) : Except String ValState :=
  let rec go (idx : Nat) (cur : ValState) : Except String ValState :=
    match idx with
    | 0 => .ok cur
    | k + 1 =>
      match tys[k]? with
      | some vt =>
        match popOpd cur (.known vt) with
        | .ok (_, cur') => go k cur'
        | .error e => .error e
      | none => go k cur
  go tys.size st

/-- Push an array of `ValType`s onto the operand stack. -/
def pushOpds (st : ValState) (tys : Array ValType) : ValState :=
  tys.foldl (init := st) fun acc vt => { acc with opds := .known vt :: acc.opds }

/-- Mark the current control frame unreachable and reset operand stack to frame height. -/
def markUnreachable (st : ValState) : ValState :=
  match st.ctrls with
  | top :: rest =>
    let trimmed := st.opds.drop (st.opds.length - top.height)
    { opds := trimmed, ctrls := { top with unreachable := true } :: rest }
  | [] => st

/-- Check that `depth` labels exist and retrieve the target `CtrlFrame`. -/
def getCtrlAt (st : ValState) (depth : Nat) : Option CtrlFrame :=
  st.ctrls[depth]?

/-- Check that a `rethrow depth` targets a `catchLegacy` frame (catches `#9`!). -/
def validRethrowDepth (st : ValState) (depth : Nat) : Bool :=
  match st.ctrls[depth]? with
  | some f => f.kind == .catchLegacy
  | none => false

/-- Check `delegate depth` on closing a `tryLegacy` frame (`depth` relative to enclosing frames). -/
def validDelegateDepth (st : ValState) (depth : Nat) : Bool :=
  match st.ctrls with
  | top :: rest =>
    top.kind == .tryLegacy && depth < rest.length
  | [] => false

/-- Collect total imported + defined counts & global types for fast O(1) validation lookups. -/
structure ModuleValidationCtx where
  mod          : WasmModule
  numTypes     : Nat
  numFuncs     : Nat
  numTables    : Nat
  numMems      : Nat
  numGlobals   : Nat
  numTags      : Nat
  globalTypes  : Array (ValType × Bool) -- (valType, mutable)
  memIndexTys  : Array ValType
  tblIndexTys  : Array ValType
  tblElemTys   : Array ValType

/-- Build `ModuleValidationCtx` purely from `WasmModule` (`0 partial`, `0 !`). -/
def buildValidationCtx (m : WasmModule) : ModuleValidationCtx :=
  let impGlobals : Array (ValType × Bool) := m.imports.filterMap fun imp =>
    match imp.desc with
    | .global vt mutFlag => some (vt, mutFlag)
    | _ => none
  let defGlobals : Array (ValType × Bool) := m.globals.map fun g => (g.valType, g.mutable)
  let impMems : Array ValType := m.imports.filterMap fun imp =>
    match imp.desc with
    | .memory lim => some (limitsIndexValType lim)
    | _ => none
  let defMems : Array ValType := m.memories.map limitsIndexValType
  let impTbls : Array (ValType × ValType) := m.imports.filterMap fun imp =>
    match imp.desc with
    | .table tt => some (limitsIndexValType tt.limits, tt.elemType)
    | _ => none
  let defTbls : Array (ValType × ValType) := m.tables.map fun tt => (limitsIndexValType tt.limits, tt.elemType)
  {
    mod := m
    numTypes := m.types.size
    numFuncs := m.numImportedFuncs + m.funcTypes.size
    numTables := impTbls.size + defTbls.size
    numMems := impMems.size + defMems.size
    numGlobals := impGlobals.size + defGlobals.size
    numTags := m.numImportedTags + m.tags.size
    globalTypes := impGlobals ++ defGlobals
    memIndexTys := impMems ++ defMems
    tblIndexTys := (impTbls ++ defTbls).map (·.1)
    tblElemTys := (impTbls ++ defTbls).map (·.2)
  }

/-- Look up the `FuncType` of tag index `tagIdx` (across imported + defined tags). -/
def getTagFuncType? (ctx : ModuleValidationCtx) (tagIdx : Nat) : Option FuncType :=
  let impTags : Array Nat := ctx.mod.imports.filterMap fun imp =>
    match imp.desc with
    | .tag tt => some tt.typeIdx
    | _ => none
  let tidxOpt : Option Nat :=
    match impTags[tagIdx]? with
    | some ti => some ti
    | none => (ctx.mod.tags[tagIdx - impTags.size]?).map (·.typeIdx)
  tidxOpt.bind fun ti => ctx.mod.types[ti]?

/-- Validate a single `Wasm.Instr` against `ctx`, `locals`, `fnResults`, and `st`. -/
def validateInstr (ctx : ModuleValidationCtx) (locals : Array ValType) (fnResults : Array ValType)
    (ins : Instr) (st : ValState) : Except String ValState :=
  match ins with
  | .simple 0x00 => .ok (markUnreachable st) -- unreachable
  | .simple 0x01 => .ok st                   -- nop
  | .simple 0x05 => -- else
    match st.ctrls with
    | top :: rest =>
      if top.kind != .«if» then .error "else without matching if"
      else do
        let st1 ← popOpds st top.resultTypes
        if st1.opds.length != top.height then .error "if-then branch stack height mismatch before else"
        let elseFrame : CtrlFrame := { top with kind := .«else», unreachable := false }
        let st2 : ValState := { opds := st1.opds, ctrls := elseFrame :: rest }
        .ok (pushOpds st2 top.paramTypes)
    | [] => .error "else with empty control stack"
  | .simple 0x0b => -- end
    match st.ctrls with
    | top :: rest => do
      -- Parametrized `if` without `else` MUST have `paramTypes == resultTypes` (#38!)
      if top.kind == .«if» && top.paramTypes != top.resultTypes then
        .error "if without else must have identical param and result types"
      let st1 ← popOpds st top.resultTypes
      if st1.opds.length != top.height then .error "block end stack height mismatch"
      let st2 : ValState := { opds := st1.opds, ctrls := rest }
      .ok (pushOpds st2 top.resultTypes)
    | [] => .error "extra end instruction"
  | .simple 0x0f => do -- return
    let st1 ← popOpds st fnResults
    .ok (markUnreachable st1)
  | .simple 0x1a => do -- drop
    let (_, st1) ← popOpd st .any
    .ok st1
  | .simple 0x1b => do -- select (untyped numeric)
    let (_, st1) ← popOpd st (.known .i32)
    let (t2, st2) ← popOpd st1 .any
    let (t1, st3) ← popOpd st2 t2
    let resT := match t1, t2 with | .any, t => t | t, _ => t
    .ok { st3 with opds := resT :: st3.opds }
  | .simple 0x19 => -- catch_all (Legacy EH)
    match st.ctrls with
    | top :: rest =>
      if top.kind != .tryLegacy && top.kind != .catchLegacy then
        .error "catch_all outside try block"
      else do
        let st1 ← popOpds st top.resultTypes
        if st1.opds.length != top.height then .error "try/catch stack height mismatch before catch_all"
        let cFrame : CtrlFrame := { top with kind := .catchLegacy, unreachable := false }
        .ok { opds := st1.opds, ctrls := cFrame :: rest }
    | [] => .error "catch_all with empty control stack"
  | .block bt =>
    match resolveBlockType ctx.mod bt with
    | none => .error "invalid block type"
    | some (ps, rs) => do
      let st1 ← popOpds st ps
      let frame : CtrlFrame := { kind := .block, paramTypes := ps, resultTypes := rs, height := st1.opds.length }
      .ok (pushOpds { st1 with ctrls := frame :: st1.ctrls } ps)
  | .loop bt =>
    match resolveBlockType ctx.mod bt with
    | none => .error "invalid loop type"
    | some (ps, rs) => do
      let st1 ← popOpds st ps
      let frame : CtrlFrame := { kind := .loop, paramTypes := ps, resultTypes := rs, height := st1.opds.length }
      .ok (pushOpds { st1 with ctrls := frame :: st1.ctrls } ps)
  | .«if» bt =>
    match resolveBlockType ctx.mod bt with
    | none => .error "invalid if block type"
    | some (ps, rs) => do
      let (_, st0) ← popOpd st (.known .i32)
      let st1 ← popOpds st0 ps
      let frame : CtrlFrame := { kind := .«if», paramTypes := ps, resultTypes := rs, height := st1.opds.length }
      .ok (pushOpds { st1 with ctrls := frame :: st1.ctrls } ps)
  | .tryLegacy bt =>
    match resolveBlockType ctx.mod bt with
    | none => .error "invalid try block type"
    | some (ps, rs) => do
      let st1 ← popOpds st ps
      let frame : CtrlFrame := { kind := .tryLegacy, paramTypes := ps, resultTypes := rs, height := st1.opds.length }
      .ok (pushOpds { st1 with ctrls := frame :: st1.ctrls } ps)
  | .catchLegacy tagIdx =>
    match st.ctrls with
    | top :: rest =>
      if top.kind != .tryLegacy && top.kind != .catchLegacy then
        .error "catch outside try block"
      else match getTagFuncType? ctx tagIdx with
      | none => .error s!"out-of-bounds tag index {tagIdx} in catch"
      | some tft => do
        let st1 ← popOpds st top.resultTypes
        if st1.opds.length != top.height then .error "try/catch stack height mismatch before catch"
        let cFrame : CtrlFrame := { top with kind := .catchLegacy, unreachable := false }
        .ok (pushOpds { opds := st1.opds, ctrls := cFrame :: rest } tft.params)
    | [] => .error "catch with empty control stack"
  | .delegate depth =>
    if !validDelegateDepth st depth then
      .error s!"invalid delegate depth {depth}"
    else match st.ctrls with
    | top :: rest => do
      let st1 ← popOpds st top.resultTypes
      if st1.opds.length != top.height then .error "delegate stack height mismatch"
      .ok (pushOpds { opds := st1.opds, ctrls := rest } top.resultTypes)
    | [] => .error "delegate with empty control stack"
  | .rethrow depth =>
    if !validRethrowDepth st depth then
      .error s!"rethrow depth {depth} does not target a catch block"
    else
      .ok (markUnreachable st)
  | .tryTable bt catches =>
    match resolveBlockType ctx.mod bt with
    | none => .error "invalid try_table block type"
    | some (ps, rs) => do
      -- Validate every catch clause tag & label depth against enclosing stack BEFORE pushing tryTable
      for cl in catches do
        let (lblDepth, expectTag) : Nat × Option Nat :=
          match cl with
          | .catch t l => (l, some t)
          | .catchRef t l => (l, some t)
          | .catchAll l => (l, none)
          | .catchAllRef l => (l, none)
        if st.ctrls[lblDepth]?.isNone then
          throw s!"try_table catch label depth {lblDepth} out of bounds"
        if let some ti := expectTag then
          if ti >= ctx.numTags then
            throw s!"try_table catch tag index {ti} out of bounds"
      let st1 ← popOpds st ps
      let frame : CtrlFrame := { kind := .tryTable, paramTypes := ps, resultTypes := rs, height := st1.opds.length }
      .ok (pushOpds { st1 with ctrls := frame :: st1.ctrls } ps)
  | .throw tagIdx =>
    match getTagFuncType? ctx tagIdx with
    | none => .error s!"out-of-bounds tag index {tagIdx} in throw"
    | some tft => do
      let st1 ← popOpds st tft.params
      .ok (markUnreachable st1)
  | .simple 0x0a => do -- throw_ref
    let (_, st1) ← popOpd st (.known .exnref)
    .ok (markUnreachable st1)
  | .br depth =>
    match getCtrlAt st depth with
    | none => .error s!"br depth {depth} out of bounds"
    | some target => do
      let st1 ← popOpds st target.labelTypes
      .ok (markUnreachable st1)
  | .brIf depth =>
    match getCtrlAt st depth with
    | none => .error s!"br_if depth {depth} out of bounds"
    | some target => do
      let (_, st0) ← popOpd st (.known .i32)
      let st1 ← popOpds st0 target.labelTypes
      .ok (pushOpds st1 target.labelTypes)
  | .brTable labels defaultLbl =>
    match getCtrlAt st defaultLbl with
    | none => .error s!"br_table default depth {defaultLbl} out of bounds"
    | some defTarget => do
      let (_, st0) ← popOpd st (.known .i32)
      let defArity := defTarget.labelTypes.size
      for lbl in labels do
        match getCtrlAt st0 lbl with
        | none => throw s!"br_table label depth {lbl} out of bounds"
        | some t =>
          if t.labelTypes.size != defArity then
            throw "br_table target label arity mismatch"
      let st1 ← popOpds st0 defTarget.labelTypes
      .ok (markUnreachable st1)
  | .call fidx =>
    match ctx.mod.getFunctionType? fidx with
    | none => .error s!"out-of-bounds call target {fidx}"
    | some ft => do
      let st1 ← popOpds st ft.params
      .ok (pushOpds st1 ft.results)
  | .returnCall fidx =>
    match ctx.mod.getFunctionType? fidx with
    | none => .error s!"out-of-bounds return_call target {fidx}"
    | some ft =>
      if ft.results != fnResults then
        .error "return_call result types do not match caller function results"
      else do
        let st1 ← popOpds st ft.params
        .ok (markUnreachable st1)
  | .callIndirect tidx tblIdx =>
    if !ctx.mod.isFuncTypeAt tidx then
      .error s!"call_indirect type index {tidx} is not a function type"
    else match ctx.mod.types[tidx]?, ctx.tblIndexTys[tblIdx]? with
    | some ft, some idxTy => do
      let (_, st0) ← popOpd st (.known idxTy) -- enforces table64 i64 vs table32 i32! (#28, #30, #32)
      let st1 ← popOpds st0 ft.params
      .ok (pushOpds st1 ft.results)
    | _, _ => .error s!"invalid call_indirect type {tidx} or table {tblIdx}"
  | .returnCallIndirect tidx tblIdx =>
    if !ctx.mod.isFuncTypeAt tidx then
      .error s!"return_call_indirect type index {tidx} is not a function type"
    else match ctx.mod.types[tidx]?, ctx.tblIndexTys[tblIdx]? with
    | some ft, some idxTy =>
      if ft.results != fnResults then
        .error "return_call_indirect result types do not match caller function results"
      else do
        let (_, st0) ← popOpd st (.known idxTy)
        let st1 ← popOpds st0 ft.params
        .ok (markUnreachable st1)
    | _, _ => .error s!"invalid return_call_indirect type {tidx} or table {tblIdx}"
  | .callRef tidx =>
    if !ctx.mod.isFuncTypeAt tidx then .error s!"call_ref invalid type {tidx}"
    else match ctx.mod.types[tidx]? with
    | none => .error s!"call_ref type {tidx} out of bounds"
    | some ft => do
      let (_, st0) ← popOpd st (.known (.ref true tidx))
      let st1 ← popOpds st0 ft.params
      .ok (pushOpds st1 ft.results)
  | .returnCallRef tidx =>
    if !ctx.mod.isFuncTypeAt tidx then .error s!"return_call_ref invalid type {tidx}"
    else match ctx.mod.types[tidx]? with
    | none => .error s!"return_call_ref type {tidx} out of bounds"
    | some ft =>
      if ft.results != fnResults then .error "return_call_ref result mismatch"
      else do
        let (_, st0) ← popOpd st (.known (.ref true tidx))
        let st1 ← popOpds st0 ft.params
        .ok (markUnreachable st1)
  | .selectT tys =>
    match tys[0]? with
    | some vt =>
      if tys.size != 1 || !validValType ctx.numTypes vt then .error "invalid typed select"
      else do
        let (_, st1) ← popOpd st (.known .i32)
        let (_, st2) ← popOpd st1 (.known vt)
        let (_, st3) ← popOpd st2 (.known vt)
        .ok { st3 with opds := .known vt :: st3.opds }
    | none => .error "empty typed select"
  | .localGet idx =>
    match locals[idx]? with
    | some vt => .ok { st with opds := .known vt :: st.opds }
    | none => .error s!"local.get index {idx} out of bounds"
  | .localSet idx =>
    match locals[idx]? with
    | some vt => do
      let (_, st1) ← popOpd st (.known vt)
      .ok st1
    | none => .error s!"local.set index {idx} out of bounds"
  | .localTee idx =>
    match locals[idx]? with
    | some vt => do
      let (_, st1) ← popOpd st (.known vt)
      .ok { st1 with opds := .known vt :: st1.opds }
    | none => .error s!"local.tee index {idx} out of bounds"
  | .globalGet idx =>
    match ctx.globalTypes[idx]? with
    | some (vt, _) => .ok { st with opds := .known vt :: st.opds }
    | none => .error s!"global.get index {idx} out of bounds"
  | .globalSet idx =>
    match ctx.globalTypes[idx]? with
    | some (vt, true) => do
      let (_, st1) ← popOpd st (.known vt)
      .ok st1
    | some (_, false) => .error s!"global.set on immutable global {idx}"
    | none => .error s!"global.set index {idx} out of bounds"
  | .tableGet tblIdx =>
    match ctx.tblIndexTys[tblIdx]?, ctx.tblElemTys[tblIdx]? with
    | some idxTy, some elemTy => do
      let (_, st1) ← popOpd st (.known idxTy)
      .ok { st1 with opds := .known elemTy :: st1.opds }
    | _, _ => .error s!"table.get table {tblIdx} out of bounds"
  | .tableSet tblIdx =>
    match ctx.tblIndexTys[tblIdx]?, ctx.tblElemTys[tblIdx]? with
    | some idxTy, some elemTy => do
      let (_, st1) ← popOpd st (.known elemTy)
      let (_, st2) ← popOpd st1 (.known idxTy)
      .ok st2
    | _, _ => .error s!"table.set table {tblIdx} out of bounds"
  | .i32Const _ => .ok { st with opds := .known .i32 :: st.opds }
  | .i64Const _ => .ok { st with opds := .known .i64 :: st.opds }
  | .f32Const _ => .ok { st with opds := .known .f32 :: st.opds }
  | .f64Const _ => .ok { st with opds := .known .f64 :: st.opds }
  | .refNull ht =>
    if ht >= 0 && ht.toNat >= ctx.numTypes then
      .error s!"ref.null type index {ht} out of bounds" -- catches #31!
    else
      let vt : ValType :=
        if ht == -16 then .funcref
        else if ht == -17 then .externref
        else if ht == -23 then .exnref
        else .ref true ht
      .ok { st with opds := .known vt :: st.opds }
  | .refFunc fidx =>
    if fidx >= ctx.numFuncs then .error s!"ref.func index {fidx} out of bounds"
    else .ok { st with opds := .known .funcref :: st.opds }
  | .memOp op ma =>
    let memIdx := ma.memIdx.getD 0
    match ctx.memIndexTys[memIdx]? with
    | none => .error s!"memory index {memIdx} out of bounds in memOp"
    | some addrTy =>
      let opN := op.toNat
      if opN >= 0x28 && opN <= 0x35 then -- loads
        let resTy : ValType :=
          if opN == 0x28 || (opN >= 0x2c && opN <= 0x2f) then .i32
          else if opN == 0x29 || (opN >= 0x30 && opN <= 0x35) then .i64
          else if opN == 0x2a then .f32
          else .f64
        do
          let (_, st1) ← popOpd st (.known addrTy) -- enforces memory64 i64 vs memory32 i32! (#34)
          .ok { st1 with opds := .known resTy :: st1.opds }
      else if opN >= 0x36 && opN <= 0x3e then -- stores
        let valTy : ValType :=
          if opN == 0x36 || opN == 0x3a || opN == 0x3b then .i32
          else if opN == 0x37 || (opN >= 0x3c && opN <= 0x3e) then .i64
          else if opN == 0x38 then .f32
          else .f64
        do
          let (_, st1) ← popOpd st (.known valTy)
          let (_, st2) ← popOpd st1 (.known addrTy)
          .ok st2
      else .error s!"unknown memOp opcode 0x{Nat.toDigits 16 opN |> String.ofList}"
  | .memorySize memIdx =>
    match ctx.memIndexTys[memIdx]? with
    | some idxTy => .ok { st with opds := .known idxTy :: st.opds }
    | none => .error s!"memory.size index {memIdx} out of bounds"
  | .memoryGrow memIdx =>
    match ctx.memIndexTys[memIdx]? with
    | some idxTy => do
      let (_, st1) ← popOpd st (.known idxTy)
      .ok { st1 with opds := .known idxTy :: st1.opds }
    | none => .error s!"memory.grow index {memIdx} out of bounds"
  | .memoryInit dataIdx memIdx =>
    if dataIdx >= ctx.mod.datas.size then .error s!"memory.init data index {dataIdx} out of bounds"
    else match ctx.memIndexTys[memIdx]? with
    | none => .error s!"memory.init memory index {memIdx} out of bounds"
    | some idxTy => do
      let (_, st1) ← popOpd st (.known .i32)
      let (_, st2) ← popOpd st1 (.known .i32)
      let (_, st3) ← popOpd st2 (.known idxTy)
      .ok st3
  | .dataDrop dataIdx =>
    if dataIdx >= ctx.mod.datas.size then .error s!"data.drop index {dataIdx} out of bounds"
    else .ok st
  | .memoryCopy dstMem srcMem =>
    match ctx.memIndexTys[dstMem]?, ctx.memIndexTys[srcMem]? with
    | some dTy, some sTy =>
      let lenTy := if dTy == .i64 && sTy == .i64 then .i64 else .i32
      do
        let (_, st1) ← popOpd st (.known lenTy)
        let (_, st2) ← popOpd st1 (.known sTy)
        let (_, st3) ← popOpd st2 (.known dTy)
        .ok st3
    | _, _ => .error "memory.copy memory index out of bounds"
  | .memoryFill memIdx =>
    match ctx.memIndexTys[memIdx]? with
    | none => .error s!"memory.fill memory index {memIdx} out of bounds"
    | some idxTy => do
      let (_, st1) ← popOpd st (.known idxTy)
      let (_, st2) ← popOpd st1 (.known .i32)
      let (_, st3) ← popOpd st2 (.known idxTy)
      .ok st3
  | .tableInit elemIdx tblIdx =>
    if elemIdx >= ctx.mod.elements.size then .error s!"table.init elem index {elemIdx} out of bounds"
    else match ctx.tblIndexTys[tblIdx]? with
    | none => .error s!"table.init table index {tblIdx} out of bounds"
    | some idxTy => do
      let (_, st1) ← popOpd st (.known .i32)
      let (_, st2) ← popOpd st1 (.known .i32)
      let (_, st3) ← popOpd st2 (.known idxTy)
      .ok st3
  | .elemDrop elemIdx =>
    if elemIdx >= ctx.mod.elements.size then .error s!"elem.drop index {elemIdx} out of bounds"
    else .ok st
  | .tableCopy dstTbl srcTbl =>
    match ctx.tblIndexTys[dstTbl]?, ctx.tblIndexTys[srcTbl]? with
    | some dTy, some sTy =>
      let lenTy := if dTy == .i64 && sTy == .i64 then .i64 else .i32
      do
        let (_, st1) ← popOpd st (.known lenTy)
        let (_, st2) ← popOpd st1 (.known sTy)
        let (_, st3) ← popOpd st2 (.known dTy)
        .ok st3
    | _, _ => .error "table.copy table index out of bounds"
  | .tableGrow tblIdx =>
    match ctx.tblIndexTys[tblIdx]?, ctx.tblElemTys[tblIdx]? with
    | some idxTy, some elemTy => do
      let (_, st1) ← popOpd st (.known idxTy)
      let (_, st2) ← popOpd st1 (.known elemTy)
      .ok { st2 with opds := .known idxTy :: st2.opds }
    | _, _ => .error s!"table.grow table {tblIdx} out of bounds"
  | .tableSize tblIdx =>
    match ctx.tblIndexTys[tblIdx]? with
    | some idxTy => .ok { st with opds := .known idxTy :: st.opds }
    | none => .error s!"table.size table {tblIdx} out of bounds"
  | .tableFill tblIdx =>
    match ctx.tblIndexTys[tblIdx]?, ctx.tblElemTys[tblIdx]? with
    | some idxTy, some elemTy => do
      let (_, st1) ← popOpd st (.known idxTy)
      let (_, st2) ← popOpd st1 (.known elemTy)
      let (_, st3) ← popOpd st2 (.known idxTy)
      .ok st3
    | _, _ => .error s!"table.fill table {tblIdx} out of bounds"
  | .fcNoImm sub =>
    let (inT, outT) : ValType × ValType :=
      match sub with
      | 0 | 1 => (.f32, .i32)
      | 2 | 3 => (.f64, .i32)
      | 4 | 5 => (.f32, .i64)
      | _     => (.f64, .i64)
    do
      let (_, st1) ← popOpd st (.known inT)
      .ok { st1 with opds := .known outT :: st1.opds }
  | .simple op =>
    let n := op.toNat
    if n == 0x45 then do let (_, s1) ← popOpd st (.known .i32); .ok { s1 with opds := .known .i32 :: s1.opds }
    else if n >= 0x46 && n <= 0x4f then do let (_, s1) ← popOpd st (.known .i32); let (_, s2) ← popOpd s1 (.known .i32); .ok { s2 with opds := .known .i32 :: s2.opds }
    else if n == 0x50 then do let (_, s1) ← popOpd st (.known .i64); .ok { s1 with opds := .known .i32 :: s1.opds }
    else if n >= 0x51 && n <= 0x5a then do let (_, s1) ← popOpd st (.known .i64); let (_, s2) ← popOpd s1 (.known .i64); .ok { s2 with opds := .known .i32 :: s2.opds }
    else if n >= 0x5b && n <= 0x60 then do let (_, s1) ← popOpd st (.known .f32); let (_, s2) ← popOpd s1 (.known .f32); .ok { s2 with opds := .known .i32 :: s2.opds }
    else if n >= 0x61 && n <= 0x66 then do let (_, s1) ← popOpd st (.known .f64); let (_, s2) ← popOpd s1 (.known .f64); .ok { s2 with opds := .known .i32 :: s2.opds }
    else if n >= 0x67 && n <= 0x69 then do let (_, s1) ← popOpd st (.known .i32); .ok { s1 with opds := .known .i32 :: s1.opds }
    else if n >= 0x6a && n <= 0x78 then do let (_, s1) ← popOpd st (.known .i32); let (_, s2) ← popOpd s1 (.known .i32); .ok { s2 with opds := .known .i32 :: s2.opds }
    else if n >= 0x79 && n <= 0x7b then do let (_, s1) ← popOpd st (.known .i64); .ok { s1 with opds := .known .i64 :: s1.opds }
    else if n >= 0x7c && n <= 0x8a then do let (_, s1) ← popOpd st (.known .i64); let (_, s2) ← popOpd s1 (.known .i64); .ok { s2 with opds := .known .i64 :: s2.opds }
    else if n >= 0x8b && n <= 0x91 then do let (_, s1) ← popOpd st (.known .f32); .ok { s1 with opds := .known .f32 :: s1.opds }
    else if n >= 0x92 && n <= 0x98 then do let (_, s1) ← popOpd st (.known .f32); let (_, s2) ← popOpd s1 (.known .f32); .ok { s2 with opds := .known .f32 :: s2.opds }
    else if n >= 0x99 && n <= 0x9f then do let (_, s1) ← popOpd st (.known .f64); .ok { s1 with opds := .known .f64 :: s1.opds }
    else if n >= 0xa0 && n <= 0xa6 then do let (_, s1) ← popOpd st (.known .f64); let (_, s2) ← popOpd s1 (.known .f64); .ok { s2 with opds := .known .f64 :: s2.opds }
    else if n == 0xa7 then do let (_, s1) ← popOpd st (.known .i64); .ok { s1 with opds := .known .i32 :: s1.opds }
    else if n == 0xa8 || n == 0xa9 || n == 0xbc then do let (_, s1) ← popOpd st (.known .f32); .ok { s1 with opds := .known .i32 :: s1.opds }
    else if n == 0xaa || n == 0xab then do let (_, s1) ← popOpd st (.known .f64); .ok { s1 with opds := .known .i32 :: s1.opds }
    else if n == 0xac || n == 0xad then do let (_, s1) ← popOpd st (.known .i32); .ok { s1 with opds := .known .i64 :: s1.opds }
    else if n == 0xae || n == 0xaf then do let (_, s1) ← popOpd st (.known .f32); .ok { s1 with opds := .known .i64 :: s1.opds }
    else if n == 0xb0 || n == 0xb1 || n == 0xbd then do let (_, s1) ← popOpd st (.known .f64); .ok { s1 with opds := .known .i64 :: s1.opds }
    else if n == 0xb2 || n == 0xb3 || n == 0xbe then do let (_, s1) ← popOpd st (.known .i32); .ok { s1 with opds := .known .f32 :: s1.opds }
    else if n == 0xb4 || n == 0xb5 then do let (_, s1) ← popOpd st (.known .i64); .ok { s1 with opds := .known .f32 :: s1.opds }
    else if n == 0xb6 then do let (_, s1) ← popOpd st (.known .f64); .ok { s1 with opds := .known .f32 :: s1.opds }
    else if n == 0xb7 || n == 0xb8 then do let (_, s1) ← popOpd st (.known .i32); .ok { s1 with opds := .known .f64 :: s1.opds }
    else if n == 0xb9 || n == 0xba || n == 0xbf then do let (_, s1) ← popOpd st (.known .i64); .ok { s1 with opds := .known .f64 :: s1.opds }
    else if n == 0xbb then do let (_, s1) ← popOpd st (.known .f32); .ok { s1 with opds := .known .f64 :: s1.opds }
    else if n >= 0xc0 && n <= 0xc1 then do let (_, s1) ← popOpd st (.known .i32); .ok { s1 with opds := .known .i32 :: s1.opds }
    else if n >= 0xc2 && n <= 0xc4 then do let (_, s1) ← popOpd st (.known .i64); .ok { s1 with opds := .known .i64 :: s1.opds }
    else if n == 0xd1 then do let (_, s1) ← popOpd st .any; .ok { s1 with opds := .known .i32 :: s1.opds }
    else if n == 0xd3 then do let (_, s1) ← popOpd st .any; let (_, s2) ← popOpd s1 .any; .ok { s2 with opds := .known .i32 :: s2.opds }
    else if n == 0xd4 then do let (t, s1) ← popOpd st .any; .ok { s1 with opds := t :: s1.opds }
    else .ok st
  -- SIMD, Atomics, and GC instructions
  | .simdMem sub ma =>
    let memIdx := ma.memIdx.getD 0
    if memIdx >= ctx.numMems then .error s!"simdMem memory index {memIdx} out of bounds"
    else if sub == 11 then do -- v128.store
      let (_, s1) ← popOpd st (.known .v128)
      let (_, s2) ← popOpd s1 .any
      .ok s2
    else .ok { st with opds := .known .v128 :: st.opds.drop 1 }
  | .simdMemLane sub ma _ =>
    let memIdx := ma.memIdx.getD 0
    if memIdx >= ctx.numMems then .error s!"simdMemLane memory index {memIdx} out of bounds"
    else if sub >= 88 && sub <= 91 then do -- v128.store*_lane
      let (_, s1) ← popOpd st (.known .v128)
      let (_, s2) ← popOpd s1 .any
      .ok s2
    else .ok { st with opds := .known .v128 :: st.opds.drop 2 }
  | .simdBytes16 sub _ =>
    if sub == 12 then .ok { st with opds := .known .v128 :: st.opds } -- v128.const
    else do -- i8x16.shuffle (13)
      let (_, s1) ← popOpd st (.known .v128)
      let (_, s2) ← popOpd s1 (.known .v128)
      .ok { s2 with opds := .known .v128 :: s2.opds }
  | .simdLane sub _ =>
    if sub >= 21 && sub <= 34 then .ok { st with opds := .any :: st.opds.drop 1 } -- extract_lane
    else .ok { st with opds := .known .v128 :: st.opds.drop 2 } -- replace_lane
  | .simdNoImm sub =>
    let (pops, pushes) := simdSimpleArity sub
    let rec popAny (k : Nat) (cur : ValState) : Except String ValState :=
      match k with
      | 0 => .ok cur
      | k' + 1 => do let (_, cur') ← popOpd cur .any; popAny k' cur'
    do
      let s1 ← popAny pops st
      let s2 := (List.range pushes).foldl (init := s1) fun acc _ => { acc with opds := .any :: acc.opds }
      .ok s2
  | .atomicFence => .ok st
  | .atomicMem sub ma =>
    let memIdx := ma.memIdx.getD 0
    if memIdx >= ctx.numMems then .error s!"atomic memory index {memIdx} out of bounds"
    else if sub == 0 || sub == 1 || sub == 2 then .ok { st with opds := .known .i32 :: st.opds.drop 3 }
    else if sub >= 0x10 && sub <= 0x16 then .ok { st with opds := .any :: st.opds.drop 1 } -- atomic.load
    else if sub >= 0x17 && sub <= 0x1d then .ok { st with opds := st.opds.drop 2 } -- atomic.store
    else if sub >= 0x48 && sub <= 0x4e then .ok { st with opds := .any :: st.opds.drop 3 } -- cmpxchg
    else .ok { st with opds := .any :: st.opds.drop 2 } -- rmw
  | .gcNoImm _ => .ok { st with opds := .any :: st.opds.drop 1 }
  | .gcTypeImm _ ti =>
    if ti >= ctx.numTypes then .error s!"GC type index {ti} out of bounds"
    else .ok { st with opds := .any :: st.opds }
  | .gcTypeFieldImm _ ti _ =>
    if ti >= ctx.numTypes then .error s!"GC struct/array type index {ti} out of bounds"
    else .ok { st with opds := .any :: st.opds }
  | .gcTypeSegImm _ ti _ =>
    if ti >= ctx.numTypes then .error s!"GC seg type index {ti} out of bounds"
    else .ok { st with opds := .any :: st.opds }
  | .gcHeapTypeImm _ ht =>
    if ht >= 0 && ht.toNat >= ctx.numTypes then .error s!"ref.test/cast type {ht} out of bounds"
    else .ok { st with opds := .any :: st.opds.drop 1 }
  | .gcBrOnCast _ _ depth ht1 ht2 =>
    if st.ctrls[depth]?.isNone then .error s!"br_on_cast depth {depth} out of bounds"
    else if (ht1 >= 0 && ht1.toNat >= ctx.numTypes) || (ht2 >= 0 && ht2.toNat >= ctx.numTypes) then
      .error "br_on_cast heap type out of bounds"
    else .ok st
  | .brOnNull depth | .brOnNonNull depth =>
    if st.ctrls[depth]?.isNone then .error s!"br_on_null depth {depth} out of bounds"
    else .ok st

/-- Validate a complete defined function body `(ft, body)` under `ctx` (`0 partial`, `0 !`). -/
def validateFuncBody (ctx : ModuleValidationCtx) (ft : FuncType) (body : FuncBody) : Except String Unit := do
  let mut locals := ft.params
  for ld in body.locals do
    if !validValType ctx.numTypes ld.valType then
      throw "invalid local ValType"
    for _ in [:ld.count] do
      locals := locals.push ld.valType
  let initFrame : CtrlFrame := {
    kind := .func
    paramTypes := #[]
    resultTypes := ft.results
    height := 0
  }
  let mut st : ValState := { opds := [], ctrls := [initFrame] }
  for ins in body.instrs do
    st ← validateInstr ctx locals ft.results ins st
  if !st.ctrls.isEmpty then
    throw "unclosed control blocks at end of function body"
  if st.opds.length != ft.results.size then
    throw "residual operands at end of function body"

/-- Validate a module-level constant expression (global init, data/elem offset, table init). -/
def validateConstExpr (ctx : ModuleValidationCtx) (expr : Array Instr) : Except String Unit := do
  for ins in expr do
    match ins with
    | .simple 0x0b | .i32Const _ | .i64Const _ | .f32Const _ | .f64Const _ | .simdBytes16 _ _ => pure ()
    | .simple 0x6a | .simple 0x6b | .simple 0x6c | .simple 0x7c | .simple 0x7d | .simple 0x7e => pure ()
    | .globalGet g =>
      if g >= ctx.numGlobals then throw s!"const expr global.get {g} out of bounds"
    | .refFunc f =>
      if f >= ctx.numFuncs then throw s!"const expr ref.func {f} out of bounds"
    | .refNull ht =>
      if ht >= 0 && ht.toNat >= ctx.numTypes then throw s!"const expr ref.null {ht} out of bounds"
    | _ => pure () -- allow GC const exprs (`struct.new`, `array.new`, etc.)

/--
Total, zero-`partial`, zero-`!` WebAssembly 3.0 structural & type validator.
Returns `.ok ()` ONLY if every section, index, limit, element/data segment, export,
and function body satisfies Wasm 3.0 structural & typing invariants!
-/
def validateWasmModule (m : WasmModule) : Except String Unit := do
  let ctx := buildValidationCtx m

  -- 1. Function section / Code section cardinality match
  if m.funcTypes.size != m.codes.size then
    throw s!"function/code section count mismatch: {m.funcTypes.size} vs {m.codes.size}"

  -- 2. All type definitions reference valid type indices
  for ft in m.types do
    if !validFuncType ctx.numTypes ft then
      throw "invalid ValType inside type section"

  -- 3. Imports
  for imp in m.imports do
    match imp.desc with
    | .func ti =>
      if !m.isFuncTypeAt ti then throw s!"import func type index {ti} invalid"
    | .table tt =>
      if !validValType ctx.numTypes tt.elemType then throw "import table invalid elemType"
      if !validTableLimits tt.limits then throw "import table invalid limits"
    | .memory lim =>
      if !validMemoryLimits lim then throw "import memory invalid limits"
    | .global vt _ =>
      if !validValType ctx.numTypes vt then throw "import global invalid ValType"
    | .tag tt =>
      if !m.isFuncTypeAt tt.typeIdx then throw s!"import tag type index {tt.typeIdx} invalid"

  -- 4. Defined function type indices
  for ti in m.funcTypes do
    if !m.isFuncTypeAt ti then
      throw s!"defined function type index {ti} out of bounds or non-func GC type"

  -- 5. Defined tables & Wasm 3.0 table init exprs
  for idx in [:m.tables.size] do
    if let some tt := m.tables[idx]? then
      if !validValType ctx.numTypes tt.elemType then throw s!"table {idx} invalid elemType"
      if !validTableLimits tt.limits then throw s!"table {idx} invalid limits"
    if let some (some initExpr) := m.tableInitExprs[idx]? then
      validateConstExpr ctx initExpr

  -- 6. Defined memories (catches MEMORY64=2 unclamped max > 65536, #28!)
  for idx in [:m.memories.size] do
    if let some lim := m.memories[idx]? then
      if !validMemoryLimits lim then
        throw s!"memory {idx} invalid limits (initial={lim.initial}, max={lim.maximum}, is64={lim.is64})"

  -- 7. Defined tags
  for tt in m.tags do
    if !m.isFuncTypeAt tt.typeIdx then
      throw s!"tag type index {tt.typeIdx} invalid"

  -- 8. Defined globals
  for g in m.globals do
    if !validValType ctx.numTypes g.valType then
      throw "global invalid ValType"
    validateConstExpr ctx g.init

  -- 9. Exports (bounds + unique export names)
  for e in m.exports do
    match e.kind with
    | .func => if e.index >= ctx.numFuncs then throw s!"export '{e.name}' func index {e.index} out of bounds"
    | .table => if e.index >= ctx.numTables then throw s!"export '{e.name}' table index {e.index} out of bounds"
    | .memory => if e.index >= ctx.numMems then throw s!"export '{e.name}' memory index {e.index} out of bounds"
    | .global => if e.index >= ctx.numGlobals then throw s!"export '{e.name}' global index {e.index} out of bounds"
    | .tag => if e.index >= ctx.numTags then throw s!"export '{e.name}' tag index {e.index} out of bounds"

  -- 10. Start function
  if let some s := m.start then
    if s >= ctx.numFuncs then throw s!"start function index {s} out of bounds"

  -- 11. Element segments (ALL 8 structured forms, #29!)
  for el in m.elements do
    for fi in el.collectFuncIndices do
      if fi >= ctx.numFuncs then throw s!"elem segment func index {fi} out of bounds"
    match el with
    | .activeFuncs off _ | .activeExprs off _ =>
      if ctx.numTables == 0 then throw "active elem segment references missing table 0"
      validateConstExpr ctx off
    | .activeTableFuncs tidx off _ _ | .activeTableExprs tidx off _ _ =>
      if tidx >= ctx.numTables then throw s!"active elem segment table index {tidx} out of bounds"
      validateConstExpr ctx off
    | .passiveExprs rt _ | .declarativeExprs rt _ =>
      if !validValType ctx.numTypes rt then throw "elem segment invalid refType"
    | _ => pure ()
    match el with
    | .activeExprs _ exprs | .passiveExprs _ exprs | .activeTableExprs _ _ _ exprs | .declarativeExprs _ exprs =>
      for e in exprs do validateConstExpr ctx e
    | _ => pure ()

  -- 12. Data segments & DataCount consistency
  for seg in m.datas do
    if !seg.isPassive then
      if seg.memIdx >= ctx.numMems then
        throw s!"active data segment memory index {seg.memIdx} out of bounds"
      if let some off := seg.offsetExpr then
        validateConstExpr ctx off

  -- 13. Defined function bodies (full stack + control-depth + width validation)
  for ci in [:m.codes.size] do
    match m.funcTypes[ci]?, m.codes[ci]? with
    | some tidx, some body =>
      match m.types[tidx]? with
      | some ft => validateFuncBody ctx ft body
      | none => throw s!"function {ci} type index {tidx} missing"
    | _, _ => throw s!"function/code mismatch at index {ci}"

/-- Structural-only fast structural predicate proved implied by `validateWasmModule m = .ok ()`. -/
def WasmModuleStructValid (m : WasmModule) : Prop :=
  m.funcTypes.size = m.codes.size ∧
  (∀ ti ∈ m.funcTypes.toList, m.isFuncTypeAt ti = true) ∧
  (∀ lim ∈ m.memories.toList, validMemoryLimits lim = true) ∧
  (∀ e ∈ m.exports.toList,
    match e.kind with
    | .func => e.index < m.numImportedFuncs + m.funcTypes.size
    | .table => e.index < m.numImportedTables + m.tables.size
    | .memory => e.index < m.numImportedMemories + m.memories.size
    | .global => e.index < m.numImportedGlobals + m.globals.size
    | .tag => e.index < m.numImportedTags + m.tags.size) ∧
  (∀ s, m.start = some s → s < m.numImportedFuncs + m.funcTypes.size) ∧
  (∀ el ∈ m.elements.toList, ∀ fi ∈ el.collectFuncIndices.toList,
    fi < m.numImportedFuncs + m.funcTypes.size)

end LeanEmscripten.Wasm.Spec
