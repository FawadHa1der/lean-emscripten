import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser
import LeanEmscripten.Wasm.Encoder

namespace LeanEmscripten.Wasm

-- ============================================================================
-- Shared Fast Helpers (O(1) arity tables, O(N) structured block matching, ULEB/SLEB sizes)
-- ============================================================================

/-- Encoded byte length of an unsigned LEB128 integer. -/
@[inline] def ulebByteLen (n : Nat) : Nat :=
  if n < 128 then 1
  else if n < 16384 then 2
  else if n < 2097152 then 3
  else if n < 268435456 then 4
  else 5

/-- Exact encoded byte length of a 64-bit signed LEB128 integer. -/
@[inline] def slebByteLen (z : Int) : Nat :=
  if -64 <= z && z <= 63 then 1
  else if -8192 <= z && z <= 8191 then 2
  else if -1048576 <= z && z <= 1048575 then 3
  else if -134217728 <= z && z <= 134217727 then 4
  else if -17179869184 <= z && z <= 17179869183 then 5
  else if -2199023255552 <= z && z <= 2199023255551 then 6
  else if -281474976710656 <= z && z <= 281474976710655 then 7
  else if -36028797018963968 <= z && z <= 36028797018963967 then 8
  else if -4611686018427387904 <= z && z <= 4611686018427387903 then 9
  else 10

/-- Single run-length-packing step for `packLocalDecls`. -/
def packLocalStep (packed : Array LocalDecl) (vt : ValType) : Array LocalDecl :=
  if h : packed.size > 0 then
    let last := packed[packed.size - 1]
    if last.valType == vt then
      packed.set (packed.size - 1) { last with count := last.count + 1 } (by omega)
    else
      packed.push { count := 1, valType := vt }
  else
    packed.push { count := 1, valType := vt }

/-- Pack consecutive identical `ValType` entries into minimal `LocalDecl` runs. -/
def packLocalDecls (vts : Array ValType) : Array LocalDecl :=
  vts.foldl packLocalStep #[]

/-- Precomputed O(1) arity lookup tables `(params, results)` for fast stack-height analysis. -/
structure ModuleArities where
  funcArity : Array (Nat × Nat)
  typeArity : Array (Nat × Nat)

def buildModuleArities (m : WasmModule) : ModuleArities := Id.run do
  let typeArity := m.types.map fun ft => (ft.params.size, ft.results.size)
  let mut funcArity : Array (Nat × Nat) := Array.mkEmpty (m.numImportedFuncs + m.funcTypes.size)
  for imp in m.imports do
    if let .func tidx := imp.desc then
      funcArity := funcArity.push (typeArity[tidx]?.getD (0, 0))
  for tidx in m.funcTypes do
    funcArity := funcArity.push (typeArity[tidx]?.getD (0, 0))
  return { funcArity := funcArity, typeArity := typeArity }

/--
Exact `(pops, pushes)` operand-stack arity for straight-line (non-control-flow) WebAssembly
instructions. Conservatively returns `none` for any control-flow, exception, polymorphic,
or unrecognized opcode so passes using this table can never miscompute stack depth.
-/
def instrStackArity (ar : ModuleArities) : Instr → Option (Nat × Nat)
  | .simple op =>
    if op == 0x01 then some (0, 0) -- nop
    else if op == 0x1a then some (1, 0) -- drop
    else if op == 0x1b then some (3, 1) -- select
    else if op == 0x45 || op == 0x50 || op == 0xd1 ||
            (0x67 <= op && op <= 0x69) ||
            (0x79 <= op && op <= 0x7b) ||
            (0x8b <= op && op <= 0x91) ||
            (0x99 <= op && op <= 0x9f) ||
            (0xa7 <= op && op <= 0xc4) then
      some (1, 1) -- unary numeric / test / conversion / ref.is_null
    else if (0x46 <= op && op <= 0x4f) ||
            (0x51 <= op && op <= 0x66) ||
            (0x6a <= op && op <= 0x78) ||
            (0x7c <= op && op <= 0x8a) ||
            (0x92 <= op && op <= 0x98) ||
            (0xa0 <= op && op <= 0xa6) then
      some (2, 1) -- binary numeric / comparison
    else
      none
  | .selectT _ => some (3, 1)
  | .localGet _ | .globalGet _ | .i32Const _ | .i64Const _ | .f32Const _ | .f64Const _
  | .memorySize _ | .tableSize _ | .refNull _ | .refFunc _ => some (0, 1)
  | .localSet _ | .globalSet _ => some (1, 0)
  | .localTee _ | .memoryGrow _ => some (1, 1)
  | .tableGet _ => some (1, 1)
  | .tableSet _ => some (2, 0)
  | .tableGrow _ => some (2, 1)
  | .memOp op _ =>
    if 0x28 <= op && op <= 0x35 then some (1, 1)
    else if 0x36 <= op && op <= 0x3e then some (2, 0)
    else none
  | .call f => ar.funcArity[f]?
  | .callIndirect tidx _ =>
    (ar.typeArity[tidx]?).map fun (p, r) => (p + 1, r)
  | .fcNoImm sub =>
    if sub <= 7 then some (1, 1) else none
  | .memoryInit _ _ | .memoryCopy _ _ | .memoryFill _
  | .tableInit _ _ | .tableCopy _ _ | .tableFill _ => some (3, 0)
  | .dataDrop _ | .elemDrop _ => some (0, 0)
  | .atomicFence => some (0, 0)
  | .atomicMem sub _ =>
    if sub == 0x00 then some (2, 1)          -- memory.atomic.notify
    else if sub == 0x01 || sub == 0x02 then some (3, 1) -- wait32/wait64
    else if 0x10 <= sub && sub <= 0x16 then some (1, 1) -- atomic.load*
    else if 0x17 <= sub && sub <= 0x1d then some (2, 0) -- atomic.store*
    else if 0x1e <= sub && sub <= 0x47 then some (2, 1) -- atomic.rmw.*
    else if 0x48 <= sub && sub <= 0x4e then some (3, 1) -- atomic.rmw.cmpxchg
    else none
  | _ => none

/-- Precompute matching `end` / `delegate` index for every structured block opener in O(N) time. -/
def buildMatchEnd (instrs : Array Instr) : Array Nat := Id.run do
  let mut matchEnd : Array Nat := Array.replicate instrs.size 0
  let mut stack : Array Nat := #[]
  for i in [:instrs.size] do
    match instrs[i]! with
    | .block _ | .loop _ | .«if» _ | .tryLegacy _ | .tryTable _ _ =>
      stack := stack.push i
    | .simple 0x0b | .delegate _ =>
      if h : stack.size > 0 then
        let opener := stack[stack.size - 1]
        stack := stack.pop
        matchEnd := matchEnd.set! opener i
    | _ => pure ()
  return matchEnd

/-- Remap `funcNames` and `globalNames` inside the `name` custom section (if present). -/
def remapNameSectionFull (m : WasmModule)
    (mapFunc : Option (Nat → Option Nat) := none)
    (mapGlobal : Option (Nat → Option Nat) := none) : Array CustomSection := Id.run do
  if !m.customSections.any (fun cs => cs.name == "name") then
    return m.customSections
  let ns := parseNameSection m
  let newFuncNames := match mapFunc with
    | none => ns.funcNames
    | some fn => Id.run do
      let sorted := ns.funcNames.toList.toArray.qsort fun a b => a.1 < b.1
      let mut acc : Std.HashMap Nat String := {}
      for (oldIdx, nm) in sorted do
        if let some newIdx := fn oldIdx then
          if !acc.contains newIdx then
            acc := acc.insert newIdx nm
      return acc
  let newGlobalNames := match mapGlobal with
    | none => ns.globalNames
    | some fn => Id.run do
      let sorted := ns.globalNames.toList.toArray.qsort fun a b => a.1 < b.1
      let mut acc : Std.HashMap Nat String := {}
      for (oldIdx, nm) in sorted do
        if let some newIdx := fn oldIdx then
          if !acc.contains newIdx then
            acc := acc.insert newIdx nm
      return acc
  let newPayload := encodeNameSectionPayload { ns with funcNames := newFuncNames, globalNames := newGlobalNames }
  return m.customSections.map fun cs =>
    if cs.name == "name" then { cs with payload := newPayload } else cs

-- ============================================================================
-- Pass 1: Type Section Deduplication & Unused-Type GC (`dedupTypes`)
-- ============================================================================

def remapHeapType (mapT : Nat → Nat) (ht : Int) : Int :=
  if ht >= 0 then (mapT ht.toNat : Int) else ht

def remapValType (mapT : Nat → Nat) : ValType → ValType
  | .ref nullable ht => .ref nullable (remapHeapType mapT ht)
  | other => other

def remapFuncType (mapT : Nat → Nat) (ft : FuncType) : FuncType :=
  { params := ft.params.map (remapValType mapT), results := ft.results.map (remapValType mapT) }

def remapBlockType (mapT : Nat → Nat) : BlockType → BlockType
  | .typeIdx idx => .typeIdx (mapT idx)
  | .valType vt => .valType (remapValType mapT vt)
  | other => other

def remapInstrTypes (mapT : Nat → Nat) : Instr → Instr
  | .block bt => .block (remapBlockType mapT bt)
  | .loop bt => .loop (remapBlockType mapT bt)
  | .«if» bt => .«if» (remapBlockType mapT bt)
  | .tryLegacy bt => .tryLegacy (remapBlockType mapT bt)
  | .tryTable bt cs => .tryTable (remapBlockType mapT bt) cs
  | .callIndirect tidx tbl => .callIndirect (mapT tidx) tbl
  | .returnCallIndirect tidx tbl => .returnCallIndirect (mapT tidx) tbl
  | .callRef tidx => .callRef (mapT tidx)
  | .returnCallRef tidx => .returnCallRef (mapT tidx)
  | .refNull ht => .refNull (remapHeapType mapT ht)
  | .selectT ts => .selectT (ts.map (remapValType mapT))
  | .gcTypeImm sub t => .gcTypeImm sub (mapT t)
  | .gcTypeFieldImm sub t f =>
    -- sub == 17 is `array.copy dstType srcType`, where both immediates are type indices
    if sub == 17 then .gcTypeFieldImm sub (mapT t) (mapT f)
    else .gcTypeFieldImm sub (mapT t) f
  | .gcTypeSegImm sub t s => .gcTypeSegImm sub (mapT t) s
  | .gcHeapTypeImm sub ht => .gcHeapTypeImm sub (remapHeapType mapT ht)
  | .gcBrOnCast sub fl l h1 h2 => .gcBrOnCast sub fl l (remapHeapType mapT h1) (remapHeapType mapT h2)
  | other => other

private def collectValTypeIdx (vt : ValType) (s : Std.HashSet Nat) : Std.HashSet Nat :=
  match vt with
  | .ref _ ht => if ht >= 0 then s.insert ht.toNat else s
  | _ => s

private def collectBlockTypeIdx (bt : BlockType) (s : Std.HashSet Nat) : Std.HashSet Nat :=
  match bt with
  | .typeIdx t => s.insert t
  | .valType vt => collectValTypeIdx vt s
  | .empty => s

private def collectInstrTypeIdx (ins : Instr) (s : Std.HashSet Nat) : Std.HashSet Nat :=
  match ins with
  | .block bt | .loop bt | .«if» bt | .tryLegacy bt | .tryTable bt _ => collectBlockTypeIdx bt s
  | .callIndirect t _ | .returnCallIndirect t _ | .callRef t | .returnCallRef t => s.insert t
  | .refNull ht => if ht >= 0 then s.insert ht.toNat else s
  | .selectT ts => ts.foldl (init := s) fun acc vt => collectValTypeIdx vt acc
  | .gcTypeImm _ t | .gcTypeSegImm _ t _ => s.insert t
  | .gcTypeFieldImm sub t f => if sub == 17 then (s.insert t).insert f else s.insert t
  | .gcHeapTypeImm _ ht => if ht >= 0 then s.insert ht.toNat else s
  | .gcBrOnCast _ _ _ h1 h2 =>
    let s1 := if h1 >= 0 then s.insert h1.toNat else s
    if h2 >= 0 then s1.insert h2.toNat else s1
  | _ => s

private def remapElemSegmentTypes (mapT : Nat → Nat) (el : ElemSegment) : ElemSegment :=
  let el1 := el.mapAll (remapInstrTypes mapT) id
  match el1 with
  | .passiveExprs et exprs => .passiveExprs (remapValType mapT et) exprs
  | .activeTableExprs tidx off et exprs => .activeTableExprs tidx off (remapValType mapT et) exprs
  | .declarativeExprs et exprs => .declarativeExprs (remapValType mapT et) exprs
  | other => other

/--
Deduplicate structurally identical `FuncType` entries and drop unused types.
Skipped conservatively when explicit WasmGC `gcTypeGroups` are present so nominal
`rec` / `sub` type hierarchies are never altered.
Collects and remaps ALL type indices including `ValType.ref`, `Instr.refNull`, `selectT`,
tables, globals, element segments, and function locals (`#31`).
-/
def dedupTypes (m : WasmModule) (gcUnused : Bool := false) : WasmModule := Id.run do
  if !m.gcTypeGroups.isEmpty || m.types.size <= 1 then return m

  -- If any FuncType itself references another type index via typed funcref (`ValType.ref _ ht`),
  -- compute transitive closure when GC'ing unused types so we never orphan a referenced type (#31).
  let mut usedOld : Std.HashSet Nat := {}
  if gcUnused then
    for imp in m.imports do
      match imp.desc with
      | .func tidx => usedOld := usedOld.insert tidx
      | .tag tt => usedOld := usedOld.insert tt.typeIdx
      | .table tt => usedOld := collectValTypeIdx tt.elemType usedOld
      | .global vt _ => usedOld := collectValTypeIdx vt usedOld
      | _ => pure ()
    for tidx in m.funcTypes do usedOld := usedOld.insert tidx
    for tag in m.tags do usedOld := usedOld.insert tag.typeIdx
    for tt in m.tables do usedOld := collectValTypeIdx tt.elemType usedOld
    for tiOpt in m.tableInitExprs do
      if let some expr := tiOpt then
        for ins in expr do usedOld := collectInstrTypeIdx ins usedOld
    for g in m.globals do
      usedOld := collectValTypeIdx g.valType usedOld
      for ins in g.init do usedOld := collectInstrTypeIdx ins usedOld
    for el in m.elements do
      match el with
      | .passiveExprs et _ | .activeTableExprs _ _ et _ | .declarativeExprs et _ =>
        usedOld := collectValTypeIdx et usedOld
      | _ => pure ()
      for ins in el.collectAllInstrs do usedOld := collectInstrTypeIdx ins usedOld
    for seg in m.datas do
      if let some off := seg.offsetExpr then
        for ins in off do usedOld := collectInstrTypeIdx ins usedOld
    for body in m.codes do
      for ld in body.locals do usedOld := collectValTypeIdx ld.valType usedOld
      for ins in body.instrs do usedOld := collectInstrTypeIdx ins usedOld
    -- Fixed-point closure over FuncType param/result typed references
    let mut changedUsed := true
    while changedUsed do
      changedUsed := false
      for ti in [:m.types.size] do
        if usedOld.contains ti then
          if let some ft := m.types[ti]? then
            let before := usedOld.size
            for pt in ft.params do usedOld := collectValTypeIdx pt usedOld
            for rt in ft.results do usedOld := collectValTypeIdx rt usedOld
            if usedOld.size > before then changedUsed := true

  let mut seen : Std.HashMap FuncType Nat := {}
  let mut newTypes : Array FuncType := Array.mkEmpty m.types.size
  let mut remap : Array Nat := Array.replicate m.types.size 0
  let mut changed := false
  for ti in [:m.types.size] do
    if gcUnused && !usedOld.contains ti then
      changed := true
      continue
    let ft := m.types[ti]!
    match seen.get? ft with
    | some canonIdx =>
      remap := remap.set! ti canonIdx
      if canonIdx != ti then changed := true
    | none =>
      let newIdx := newTypes.size
      seen := seen.insert ft newIdx
      newTypes := newTypes.push ft
      remap := remap.set! ti newIdx
      if newIdx != ti then changed := true

  if !changed then return m
  let mapT (t : Nat) : Nat := remap[t]?.getD t

  let finalTypes := newTypes.map (remapFuncType mapT)
  let newImports := m.imports.map fun imp =>
    match imp.desc with
    | .func tidx => { imp with desc := .func (mapT tidx) }
    | .tag tt => { imp with desc := .tag { tt with typeIdx := mapT tt.typeIdx } }
    | .table tt => { imp with desc := .table { tt with elemType := remapValType mapT tt.elemType } }
    | .global vt isMut => { imp with desc := .global (remapValType mapT vt) isMut }
    | _ => imp
  let newFuncTypes := m.funcTypes.map mapT
  let newTags := m.tags.map fun tg => { tg with typeIdx := mapT tg.typeIdx }
  let newTables := m.tables.map fun tt => { tt with elemType := remapValType mapT tt.elemType }
  let newTableInitExprs := m.tableInitExprs.map fun exprOpt =>
    exprOpt.map (·.map (remapInstrTypes mapT))
  let newGlobals := m.globals.map fun g =>
    { g with valType := remapValType mapT g.valType, init := g.init.map (remapInstrTypes mapT) }
  let newElements := m.elements.map (remapElemSegmentTypes mapT)
  let newDatas := m.datas.map fun seg =>
    { seg with offsetExpr := seg.offsetExpr.map (·.map (remapInstrTypes mapT)) }
  let newCodes := m.codes.map fun b => {
    b with
    locals := b.locals.map fun ld => { ld with valType := remapValType mapT ld.valType }
    instrs := b.instrs.map (remapInstrTypes mapT)
  }

  return {
    m with
    types := finalTypes
    imports := newImports
    funcTypes := newFuncTypes
    tables := newTables
    tableInitExprs := newTableInitExprs
    globals := newGlobals
    tags := newTags
    elements := newElements
    datas := newDatas
    codes := newCodes
  }

-- ============================================================================
-- Pass 2: Immutable Constant Global Folding & Dead Global GC
-- ============================================================================

private def scalarGlobalConst? (init : Array Instr) : Option (Instr × Nat × Bool) :=
  if init.size == 2 && (match init[1]! with | .simple 0x0b => true | _ => false) then
    match init[0]! with
    | .i32Const v => some (.i32Const v, 1 + slebByteLen v, v == 0)
    | .i64Const v => some (.i64Const v, 1 + slebByteLen v, v == 0)
    | .f32Const b => some (.f32Const b, 5, false)
    | .f64Const b => some (.f64Const b, 9, false)
    | _ => none
  else none

/--
Propagate defined immutable constant globals (e.g. PIC `__memory_base = 0` and resolved GOT addresses)
into `global.get` sites when code-size neutral or smaller, then garbage-collect unreferenced defined globals.
-/
def foldImmutableGlobalsAndGc (m : WasmModule) : WasmModule := Id.run do
  if m.globals.isEmpty then return m
  let nImpGlobs := m.numImportedGlobals

  -- Count global.get uses per global index (for size-guarded folding)
  let mut useCounts : Std.HashMap Nat Nat := {}
  for body in m.codes do
    for ins in body.instrs do
      if let .globalGet g := ins then
        useCounts := useCounts.insert g (useCounts.getD g 0 + 1)

  -- Collect defined immutable scalar-constant globals eligible for folding
  let mut foldMap : Std.HashMap Nat Instr := {}
  for gi in [:m.globals.size] do
    let g := m.globals[gi]!
    if !g.mutable then
      if let some (constIns, constBytes, isZero) := scalarGlobalConst? g.init then
        let gIdx := nImpGlobs + gi
        let getBytes := 1 + ulebByteLen gIdx
        let uses := useCounts.getD gIdx 0
        -- Fold if zero (unlocks x+0 -> x!), smaller/equal encoding, or <= 2 uses (saves global decl!)
        if isZero || constBytes <= getBytes + 1 || uses <= 2 then
          foldMap := foldMap.insert gIdx constIns

  let substInstr (ins : Instr) : Instr :=
    match ins with
    | .globalGet g => foldMap.getD g ins
    | other => other

  let mut curCodes := m.codes
  let mut curGlobals := m.globals
  let mut curDatas := m.datas
  let mut curElems := m.elements

  if !foldMap.isEmpty then
    curCodes := curCodes.map fun b => { b with instrs := b.instrs.map substInstr }
    curGlobals := curGlobals.map fun g => { g with init := g.init.map substInstr }
    curDatas := curDatas.map fun d => { d with offsetExpr := d.offsetExpr.map (·.map substInstr) }
    curElems := curElems.map fun el => el.mapAll substInstr id

  let mut live : Std.HashSet Nat := {}
  for ex in m.exports do
    if ex.kind == .global then live := live.insert ex.index
  for body in curCodes do
    for ins in body.instrs do
      match ins with
      | .globalGet g | .globalSet g => live := live.insert g
      | _ => pure ()
  for d in curDatas do
    if let some off := d.offsetExpr then
      for ins in off do
        if let .globalGet g := ins then live := live.insert g
  for el in curElems do
    for ins in el.collectAllInstrs do
      if let .globalGet g := ins then live := live.insert g
  -- Transitive closure through surviving global initializers
  let mut work : Array Nat := live.toList.toArray
  while !work.isEmpty do
    let gIdx := work.back!
    work := work.pop
    if gIdx >= nImpGlobs then
      if let some gd := curGlobals[gIdx - nImpGlobs]? then
        for ins in gd.init do
          if let .globalGet dep := ins then
            if !live.contains dep then
              live := live.insert dep
              work := work.push dep

  let mut gRemap : Std.HashMap Nat Nat := {}
  let mut newGlobals : Array GlobalDef := #[]
  for gi in [:curGlobals.size] do
    let oldIdx := nImpGlobs + gi
    if live.contains oldIdx then
      let newIdx := nImpGlobs + newGlobals.size
      gRemap := gRemap.insert oldIdx newIdx
      newGlobals := newGlobals.push curGlobals[gi]!

  if newGlobals.size == curGlobals.size then
    return { m with codes := curCodes, globals := curGlobals, datas := curDatas, elements := curElems }

  let mapG (g : Nat) : Nat := if g < nImpGlobs then g else gRemap.getD g g
  let mapGOpt (g : Nat) : Option Nat := if g < nImpGlobs then some g else gRemap.get? g
  let remapGInstr (ins : Instr) : Instr :=
    match ins with
    | .globalGet g => .globalGet (mapG g)
    | .globalSet g => .globalSet (mapG g)
    | other => other

  let finalCodes := curCodes.map fun b => { b with instrs := b.instrs.map remapGInstr }
  let finalGlobals := newGlobals.map fun g => { g with init := g.init.map remapGInstr }
  let finalExports := m.exports.map fun ex => if ex.kind == .global then { ex with index := mapG ex.index } else ex
  let finalDatas := curDatas.map fun d => { d with offsetExpr := d.offsetExpr.map (·.map remapGInstr) }
  let finalElems := curElems.map fun el => el.mapAll remapGInstr id
  let finalCustom := remapNameSectionFull m none (some mapGOpt)

  return {
    m with
    globals := finalGlobals
    codes := finalCodes
    exports := finalExports
    datas := finalDatas
    elements := finalElems
    customSections := finalCustom
  }

-- ============================================================================
-- Pass 3: Structured `block .empty ... br_if 0 ... end` -> `if .empty` Conversion
-- ============================================================================

/-- Exact negation of total-order integer comparisons (NEVER flips IEEE-754 float ops due to NaN!). -/
def negateIntCmpOpcode? : UInt8 → Option UInt8
  | 0x46 => some 0x47 -- i32.eq   <-> i32.ne
  | 0x47 => some 0x46
  | 0x48 => some 0x4e -- i32.lt_s <-> i32.ge_s
  | 0x4e => some 0x48
  | 0x49 => some 0x4f -- i32.lt_u <-> i32.ge_u
  | 0x4f => some 0x49
  | 0x4a => some 0x4c -- i32.gt_s <-> i32.le_s
  | 0x4c => some 0x4a
  | 0x4b => some 0x4d -- i32.gt_u <-> i32.le_u
  | 0x4d => some 0x4b
  | 0x51 => some 0x52 -- i64.eq   <-> i64.ne
  | 0x52 => some 0x51
  | 0x53 => some 0x59 -- i64.lt_s <-> i64.ge_s
  | 0x59 => some 0x53
  | 0x54 => some 0x5a -- i64.lt_u <-> i64.ge_u
  | 0x5a => some 0x54
  | 0x55 => some 0x57 -- i64.gt_s <-> i64.le_s
  | 0x57 => some 0x55
  | 0x56 => some 0x58 -- i64.gt_u <-> i64.le_u
  | 0x58 => some 0x56
  | _ => none

/-- Negate the `i32` condition on top of `setup` in-place (drops `i32.eqz`, flips integer cmp, else appends `i32.eqz`). -/
private def emitNegatedCond (out : Array Instr) : Array Instr :=
  if h : out.size > 0 then
    match out[out.size - 1] with
    | .simple 0x45 => out.pop -- i32.eqz; i32.eqz -> identity for `if`!
    | .simple op =>
      match negateIntCmpOpcode? op with
      | some negOp => out.set! (out.size - 1) (.simple negOp)
      | none => out.push (.simple 0x45)
    | _ => out.push (.simple 0x45)
  else
    out.push (.simple 0x45)

/-- Check if slice `[lo, hi)` contains any branch targeting relative depth `targetRel` (0 = enclosing block). -/
private def sliceHasBranchTo (instrs : Array Instr) (lo hi targetRel : Nat) : Bool := Id.run do
  let mut relD : Nat := 0
  for k in [lo:hi] do
    let ins := instrs[k]!
    match ins with
    | .block _ | .loop _ | .«if» _ | .tryLegacy _ =>
      relD := relD + 1
    | .tryTable _ catches =>
      for c in catches do
        let lbl := match c with
          | .catch _ l | .catchRef _ l | .catchAll l | .catchAllRef l => l
        if lbl == relD + targetRel then return true
      relD := relD + 1
    | .delegate d =>
      -- Conservative: treat any delegate reaching >= relD + targetRel as targeting it
      if relD > 0 then relD := relD - 1
      if d >= relD + targetRel then return true
    | .simple 0x0b =>
      if relD > 0 then relD := relD - 1
    | .br l | .brIf l | .brOnNull l | .brOnNonNull l =>
      if l == relD + targetRel then return true
    | .gcBrOnCast _ _ l _ _ =>
      if l == relD + targetRel then return true
    | .brTable tgts defT =>
      if defT == relD + targetRel then return true
      for t in tgts do
        if t == relD + targetRel then return true
    | _ => pure ()
  return false

/-- Check if slice `[lo, hi)` contains any EH block or `.rethrow` (`#9`). -/
private def sliceHasEhBlock (instrs : Array Instr) (lo hi : Nat) : Bool := Id.run do
  for k in [lo:hi] do
    if let some ins := instrs[k]? then
      match ins with
      | .tryLegacy _ | .tryTable _ _ | .catchLegacy _ | .simple 0x19 | .delegate _ | .rethrow _ =>
        return true
      | _ => pure ()
  return false

/-- Decrement all branch & rethrow targets escaping slice `[lo, hi)` (i.e. `target > relD`) by 1 (`#9`). -/
def shiftEscapingBranchesDown1 (instrs : Array Instr) (lo hi : Nat) : Array Instr := Id.run do
  let mut out : Array Instr := Array.mkEmpty (hi - lo)
  let mut relD : Nat := 0
  for k in [lo:hi] do
    if let some ins := instrs[k]? then
      match ins with
      | .block _ | .loop _ | .«if» _ | .tryLegacy _ | .tryTable _ _ =>
        relD := relD + 1
        out := out.push ins
      | .simple 0x0b | .delegate _ =>
        if relD > 0 then relD := relD - 1
        out := out.push ins
      | .br l => out := out.push (.br (if l > relD then l - 1 else l))
      | .brIf l => out := out.push (.brIf (if l > relD then l - 1 else l))
      | .rethrow l => out := out.push (.rethrow (if l > relD then l - 1 else l))
      | .brOnNull l => out := out.push (.brOnNull (if l > relD then l - 1 else l))
      | .brOnNonNull l => out := out.push (.brOnNonNull (if l > relD then l - 1 else l))
      | .gcBrOnCast sub fl l h1 h2 =>
        out := out.push (.gcBrOnCast sub fl (if l > relD then l - 1 else l) h1 h2)
      | .brTable tgts defT =>
        let tgts' := tgts.map fun t => if t > relD then t - 1 else t
        let defT' := if defT > relD then defT - 1 else defT
        out := out.push (.brTable tgts' defT')
      | other => out := out.push other
  return out

/--
Try to find straight-line `<setup>` followed by `br_if 0` inside `block .empty` at `[start, endPos)`.
Verifies exact operand stack height never dips below 0 and equals `1` right before `br_if 0`.
Returns `some brIfPos` if valid, `none` otherwise.
-/
private def findGuardBrIf0 (ar : ModuleArities) (instrs : Array Instr) (start endPos : Nat) : Option Nat := Id.run do
  let mut stk : Nat := 0
  let mut k := start
  while k < endPos do
    let ins := instrs[k]!
    if let .brIf 0 := ins then
      if stk == 1 then return some k
      else return none
    match instrStackArity ar ins with
    | some (pops, pushes) =>
      if stk < pops then return none
      stk := stk - pops + pushes
      k := k + 1
    | none => return none
  return none

/-- Verify that `[lo, hi)` is strictly stack-balanced `0 -> 0` (so removing a trailing `br 1` leaves 0 values on the `if .empty` stack). -/
private def isVoidStackBalanced (ar : ModuleArities) (instrs : Array Instr)
    (matchEnd : Array Nat) (lo hi : Nat) : Bool := Id.run do
  let mut k := lo
  let mut stk : Nat := 0
  while k < hi do
    let ins := instrs[k]!
    match ins with
    | .block .empty | .loop .empty =>
      let ep := matchEnd[k]!
      if ep > k && ep < hi then k := ep + 1 else return false
    | .«if» .empty =>
      let ep := matchEnd[k]!
      if stk >= 1 && ep > k && ep < hi then
        stk := stk - 1; k := ep + 1
      else return false
    | _ =>
      match instrStackArity ar ins with
      | some (pops, pushes) =>
        if stk < pops then return false
        stk := stk - pops + pushes
        k := k + 1
      | none => return false
  return stk == 0

/--
Convert LLVM's `block .empty; <setup>; <cond>; br_if 0; <body>; end` into structured
`<setup>; <negated_cond>; if .empty; <body>; end` (saving 2–3 bytes per block),
and `block .empty { block .empty { <setup>; <cond>; br_if 0; <then>; br 1; } <else>; }`
into `<setup>; <negated_cond>; if .empty { <then'> } else { <else> }` (saving 6–7 bytes!).
Strictly total via explicit structural fuel (`hi - lo + 1`) and guards all EH / `.rethrow`
depth invariants (`#9`).
-/
def convertBlocksToIfRangeFuel (ar : ModuleArities) (instrs : Array Instr)
    (matchEnd : Array Nat) (lo hi : Nat) : Nat → Array Instr
  | 0 => instrs.extract lo hi
  | fuel + 1 => Id.run do
    let mut out : Array Instr := Array.mkEmpty (hi - lo)
    let mut i := lo
    while i < hi do
      let ins := instrs[i]!
      match ins with
      | .block .empty =>
        let ep := matchEnd[i]!
        if ep > i && ep < hi then
          -- Pattern 2: `block .empty { block .empty { <setup>; br_if 0; <then>; br 1 } <else> }`
          let mut matchedIfElse := false
          if i + 1 < ep then
            if let .block .empty := instrs[i + 1]! then
              let innerEp := matchEnd[i + 1]!
              if innerEp > i + 2 && innerEp + 1 < ep then
                if let .br 1 := instrs[innerEp - 1]! then
                  if let some brPos := findGuardBrIf0 ar instrs (i + 2) (innerEp - 1) then
                    let thenLo := brPos + 1
                    let thenHi := innerEp - 1
                    let elseLo := innerEp + 1
                    let elseHi := ep
                    if thenLo < thenHi && elseLo < elseHi &&
                       !sliceHasEhBlock instrs (i + 2) brPos &&
                       !sliceHasEhBlock instrs thenLo thenHi &&
                       !sliceHasBranchTo instrs thenLo thenHi 0 &&
                       isVoidStackBalanced ar instrs matchEnd thenLo thenHi then
                      -- Emit `<setup>` + negated condition
                      for s in [i + 2 : brPos] do
                        out := out.push instrs[s]!
                      out := emitNegatedCond out
                      out := out.push (.«if» .empty)
                      let shiftedThen := shiftEscapingBranchesDown1 instrs thenLo thenHi
                      let thenMatch := buildMatchEnd shiftedThen
                      let optThen := convertBlocksToIfRangeFuel ar shiftedThen thenMatch 0 shiftedThen.size fuel
                      out := out ++ optThen
                      out := out.push (.simple 0x05) -- else
                      let optElse := convertBlocksToIfRangeFuel ar instrs matchEnd elseLo elseHi fuel
                      out := out ++ optElse
                      out := out.push (.simple 0x0b) -- end
                      i := ep + 1
                      matchedIfElse := true
          if matchedIfElse then continue

          -- Pattern 1: `block .empty { <setup>; br_if 0; <body> }` -> `<setup>; <neg>; if .empty { <body> }`
          if let some brPos := findGuardBrIf0 ar instrs (i + 1) ep then
            let bodyLo := brPos + 1
            if bodyLo < ep &&
               !sliceHasEhBlock instrs (i + 1) brPos &&
               !sliceHasBranchTo instrs bodyLo ep 0 then
              for s in [i + 1 : brPos] do
                out := out.push instrs[s]!
              out := emitNegatedCond out
              out := out.push (.«if» .empty)
              let optBody := convertBlocksToIfRangeFuel ar instrs matchEnd bodyLo ep fuel
              out := out ++ optBody
              out := out.push (.simple 0x0b)
              i := ep + 1
              continue

          -- Otherwise keep block but recurse inside its body
          out := out.push ins
          let inner := convertBlocksToIfRangeFuel ar instrs matchEnd (i + 1) ep fuel
          out := out ++ inner
          out := out.push instrs[ep]!
          i := ep + 1
        else
          out := out.push ins
          i := i + 1
      | _ =>
        out := out.push ins
        i := i + 1
    return out

def convertBlocksToIfRange (ar : ModuleArities) (instrs : Array Instr)
    (matchEnd : Array Nat) (lo hi : Nat) : Array Instr :=
  convertBlocksToIfRangeFuel ar instrs matchEnd lo hi (hi - lo + 1)

def convertBlocksToIf (ar : ModuleArities) (body : FuncBody) : FuncBody :=
  let instrs := body.instrs
  if instrs.size < 4 then body
  else
    let matchEnd := buildMatchEnd instrs
    { body with instrs := convertBlocksToIfRange ar instrs matchEnd 0 instrs.size }

-- ============================================================================
-- Pass 4: Cross-Block Single-Use Local Stack Forwarding & Local Reordering/Packing
-- ============================================================================

/-- Check if a closed sub-block `[openPos, endPos]` has type `[] -> []` and NO branch escaping past it. -/
private def isSelfContainedVoidSubBlock (instrs : Array Instr) (openPos endPos : Nat) : Bool :=
  let isVoidOpener : Bool := match instrs[openPos]! with
    | .block .empty | .loop .empty | .«if» .empty => true
    | _ => false
  if !isVoidOpener then false
  else Id.run do
    let mut relD : Nat := 0
    for k in [openPos + 1 : endPos] do
      match instrs[k]! with
      | .block _ | .loop _ | .«if» _ | .tryLegacy _ => relD := relD + 1
      | .tryTable _ catches =>
        for c in catches do
          let lbl := match c with
            | .catch _ l | .catchRef _ l | .catchAll l | .catchAllRef l => l
          if lbl > relD then return false
        relD := relD + 1
      | .delegate d =>
        if relD > 0 then relD := relD - 1
        if d > relD then return false
      | .simple 0x0b => if relD > 0 then relD := relD - 1
      | .br l | .brIf l | .brOnNull l | .brOnNonNull l =>
        if l > relD then return false
      | .gcBrOnCast _ _ l _ _ =>
        if l > relD then return false
      | .brTable tgts defT =>
        if defT > relD then return false
        for t in tgts do
          if t > relD then return false
      | _ => pure ()
    return true

/--
Cross-statement single-use local stack forwarding:
When non-param local `x` has `writes[x] == 1` (`local.set x`) and `reads[x] == 1` (`local.get x`)
in the same straight-line block, and every intervening instruction / closed sub-block between
`local.set x` and `local.get x` is strictly stack-neutral (`0 -> 0`, never dipping `< 0`, with
no escaping branches), keep the value directly on the Wasm operand stack and eliminate BOTH
`local.set x` and `local.get x` (saving 4 bytes + 1 local slot!).
Enforces strict LIFO non-crossing across all forwarded spans.
-/
def stackForwardSingleUseLocals (ar : ModuleArities) (ft : FuncType) (body : FuncBody) : FuncBody := Id.run do
  let nParams := ft.params.size
  let instrs := body.instrs
  if instrs.size < 3 then return body

  let mut reads : Std.HashMap Nat Nat := {}
  let mut writes : Std.HashMap Nat Nat := {}
  let mut isSetOnly : Std.HashMap Nat Bool := {}
  for ins in instrs do
    match ins with
    | .localGet x => reads := reads.insert x (reads.getD x 0 + 1)
    | .localSet x =>
      writes := writes.insert x (writes.getD x 0 + 1)
      if !isSetOnly.contains x then isSetOnly := isSetOnly.insert x true
    | .localTee x =>
      writes := writes.insert x (writes.getD x 0 + 1)
      isSetOnly := isSetOnly.insert x false
    | _ => pure ()

  let matchEnd := buildMatchEnd instrs
  let mut spans : Array (Nat × Nat) := #[]

  for i in [:instrs.size] do
    if let .localSet x := instrs[i]! then
      if x >= nParams && writes.getD x 0 == 1 && reads.getD x 0 == 1 && isSetOnly.getD x false then
        -- Scan forward at sibling depth up to 64 top-level steps
        let mut k := i + 1
        let mut stk : Nat := 0
        let mut steps : Nat := 0
        let mut found : Option Nat := none
        let mut ok := true
        while k < instrs.size && steps < 64 && ok && found.isNone do
          let ins := instrs[k]!
          match ins with
          | .localGet y =>
            if y == x then
              if stk == 0 then found := some k
              ok := false
            else
              stk := stk + 1; k := k + 1; steps := steps + 1
          | .block .empty | .loop .empty =>
            let ep := matchEnd[k]!
            if ep > k && isSelfContainedVoidSubBlock instrs k ep then
              k := ep + 1; steps := steps + 1
            else
              ok := false
          | .«if» .empty =>
            let ep := matchEnd[k]!
            if stk >= 1 && ep > k && isSelfContainedVoidSubBlock instrs k ep then
              stk := stk - 1
              k := ep + 1; steps := steps + 1
            else
              ok := false
          | _ =>
            match instrStackArity ar ins with
            | some (pops, pushes) =>
              if stk < pops then ok := false
              else
                stk := stk - pops + pushes
                k := k + 1; steps := steps + 1
            | none => ok := false
        if let some j := found then
          -- Enforce strict LIFO nesting (reject crossing spans)
          let crosses := spans.any fun (a, b) =>
            (a < i && i < b && b < j) || (i < a && a < j && j < b) || a == i || b == j
          if !crosses then
            spans := spans.push (i, j)

  if spans.isEmpty then return body
  let mut dropPos : Std.HashSet Nat := {}
  for (i, j) in spans do
    dropPos := dropPos.insert i |>.insert j
  let mut out : Array Instr := Array.mkEmpty (instrs.size - dropPos.size)
  for idx in [:instrs.size] do
    if !dropPos.contains idx then
      out := out.push instrs[idx]!
  return { body with instrs := out }

/-- Comparator for `packAndReorderLocals`: canonical `(ValType.toByte, origIdx)` when `needsFreqOrder = false`
(<=128 locals, preserving LZ77 cross-function locality), frequency-ordered only when `>128` locals exist. -/
def localSortLess (needsFreqOrder : Bool) (typeTotals : Std.HashMap ValType Nat)
    (a b : Nat × ValType × Nat) : Bool :=
  if needsFreqOrder then
    let ta := typeTotals.getD a.2.1 0
    let tb := typeTotals.getD b.2.1 0
    if a.2.1 != b.2.1 then
      if ta != tb then ta > tb else a.2.1.toByte > b.2.1.toByte
    else if a.2.2 != b.2.2 then a.2.2 > b.2.2
    else a.1 < b.1
  else
    if a.2.1 != b.2.1 then a.2.1.toByte > b.2.1.toByte
    else a.1 < b.1

/--
Drop unused non-parameter locals, group surviving locals by `ValType` (minimizing `LocalDecl` runs
from ~3–12 runs down to 1 run per distinct type!), and use canonical declaration order when all
locals fit in 1-byte ULEB128 (`<= 128`) or frequency order only when `> 128` locals exist.
-/
def packAndReorderLocals (ft : FuncType) (body : FuncBody) : FuncBody := Id.run do
  let nParams := ft.params.size
  let mut flatLocals : Array ValType := #[]
  for ld in body.locals do
    for _ in [:ld.count] do flatLocals := flatLocals.push ld.valType
  if flatLocals.isEmpty then return body

  let mut freq : Array Nat := Array.replicate flatLocals.size 0
  for ins in body.instrs do
    match ins with
    | .localGet idx | .localSet idx | .localTee idx =>
      if idx >= nParams then
        let li := idx - nParams
        if li < freq.size then
          freq := freq.set! li (freq[li]! + 1)
    | _ => pure ()

  -- Collect surviving locals with `(oldIdx, valType, count)`
  let mut surviving : Array (Nat × ValType × Nat) := Array.mkEmpty flatLocals.size
  let mut typeTotals : Std.HashMap ValType Nat := {}
  for li in [:flatLocals.size] do
    let cnt := freq[li]!
    if cnt > 0 then
      let vt := flatLocals[li]!
      surviving := surviving.push (nParams + li, vt, cnt)
      typeTotals := typeTotals.insert vt (typeTotals.getD vt 0 + cnt)

  let needsFreqOrder := nParams + surviving.size > 128
  let sorted := surviving.qsort (localSortLess needsFreqOrder typeTotals)

  let mut remap : Array Nat := Array.replicate flatLocals.size 0
  let mut changed := surviving.size != flatLocals.size || body.locals.size > typeTotals.size
  let mut newTypes : Array ValType := Array.mkEmpty sorted.size
  for ni in [:sorted.size] do
    let (oldIdx, vt, _) := sorted[ni]!
    let newIdx := nParams + ni
    remap := remap.set! (oldIdx - nParams) newIdx
    if newIdx != oldIdx then changed := true
    newTypes := newTypes.push vt

  if !changed then return body

  let packed := packLocalDecls newTypes
  let newInstrs := body.instrs.map fun ins =>
    match ins with
    | .localGet idx => .localGet (if idx < nParams then idx else remap[idx - nParams]?.getD idx)
    | .localSet idx => .localSet (if idx < nParams then idx else remap[idx - nParams]?.getD idx)
    | .localTee idx => .localTee (if idx < nParams then idx else remap[idx - nParams]?.getD idx)
    | other => other

  return { body with locals := packed, instrs := newInstrs }

-- ============================================================================
-- Pass 5: Function Reordering by Direct Call Frequency (`reorder-functions`)
-- ============================================================================

/-- Pure 3-tier ULEB128 locality-preserving index partition:
given `tierOf : Nat → UInt8` partitioning `{0..nDef-1}` into Tier 0 (`tier1`, in rank order),
Tier 1 (filtered ascending from `0..nDef-1`), and Tier 2 (filtered ascending from `0..nDef-1`). -/
def assembleThreeTierOrder (tier1 : List Nat) (nDef : Nat) (isTier1 isTier2 : Nat → Bool) : List Nat :=
  tier1 ++ (List.range nDef).filter isTier1 ++ (List.range nDef).filter isTier2

/--
Pure bijection over defined function indices `{nImp .. nImp + nDef - 1}` placing the hottest
`< 128` functions at 1-byte ULEB128 indices and preserving exact `wasm-ld` link order within
Tier 2 (`128..16383`, 2-byte ULEB128) and Tier 3 (`>= 16384`, 3-byte ULEB128).
-/
def reorderFunctionsByFrequency (m : WasmModule) : WasmModule := Id.run do
  let nDef := m.codes.size
  if nDef <= 128 then return m
  let nImp := m.numImportedFuncs

  let mut counts : Array Nat := Array.replicate nDef 0
  for body in m.codes do
    for ins in body.instrs do
      match ins with
      | .call f | .returnCall f | .refFunc f =>
        if f >= nImp then
          let ci := f - nImp
          if ci < nDef then counts := counts.set! ci (counts[ci]! + 1)
      | _ => pure ()
  for el in m.elements do
    for f in el.collectFuncIndices do
      if f >= nImp then
        let ci := f - nImp
        if ci < nDef then counts := counts.set! ci (counts[ci]! + 1)

  -- 3-tier ULEB128 locality-preserving permutation:
  --   Tier 1 (`0 <= nImp + newCi < 128`, 1-byte ULEB128): top `k1` hottest functions descending by count.
  --   Tier 2 (`128 <= nImp + newCi < 16384`, 2-byte ULEB128): next `k2 - k1` hottest functions in ORIGINAL
  --     `wasm-ld` link order (preserves 100% of 2-byte ULEB128 savings AND compilation-unit LZ77 locality!).
  --   Tier 3 (`nImp + newCi >= 16384`, 3-byte ULEB128): remaining functions in ORIGINAL `wasm-ld` link order.
  let mut order : Array (Nat × Nat) := Array.mkEmpty nDef
  for ci in [:nDef] do
    order := order.push (ci, counts[ci]!)
  let sorted := order.qsort fun a b =>
    if a.2 != b.2 then a.2 > b.2 else a.1 < b.1

  let tier1Cap := if nImp < 128 then 128 - nImp else 0
  let tier2Cap := if nImp < 16384 then 16384 - nImp - tier1Cap else 0
  let k1 := min nDef tier1Cap
  let k2 := min nDef (tier1Cap + tier2Cap)

  let mut tierOf : Array UInt8 := Array.replicate nDef 2
  for r in [:k1] do
    tierOf := tierOf.set! sorted[r]!.1 0
  for r in [k1:k2] do
    tierOf := tierOf.set! sorted[r]!.1 1

  let tier1List := (sorted.extract 0 k1).toList.map (·.1)
  let finalOrder := (assembleThreeTierOrder tier1List nDef
    (fun ci => tierOf[ci]?.getD 2 == 1)
    (fun ci => tierOf[ci]?.getD 2 == 2)).toArray

  let mut oldToNewDef : Array Nat := Array.replicate nDef 0
  let mut anyMoved := false
  let mut newFuncTypes : Array Nat := Array.mkEmpty nDef
  let mut newCodes : Array FuncBody := Array.mkEmpty nDef
  for newCi in [:nDef] do
    let oldCi := finalOrder[newCi]!
    oldToNewDef := oldToNewDef.set! oldCi newCi
    if oldCi != newCi then anyMoved := true
    newFuncTypes := newFuncTypes.push m.funcTypes[oldCi]!
    newCodes := newCodes.push m.codes[oldCi]!

  if !anyMoved then return m

  let mapF (f : Nat) : Nat :=
    if f < nImp then f
    else
      let ci := f - nImp
      if ci < nDef then nImp + oldToNewDef[ci]! else f
  let mapFOpt (f : Nat) : Option Nat := some (mapF f)
  let mapInstr (ins : Instr) : Instr :=
    match ins with
    | .call f => .call (mapF f)
    | .returnCall f => .returnCall (mapF f)
    | .refFunc f => .refFunc (mapF f)
    | other => other

  let finalCodes := newCodes.map fun b => { b with instrs := b.instrs.map mapInstr }
  let newExports := m.exports.map fun ex => if ex.kind == .func then { ex with index := mapF ex.index } else ex
  let newStart := m.start.map mapF
  let newGlobals := m.globals.map fun g => { g with init := g.init.map mapInstr }
  let newTableInitExprs := m.tableInitExprs.map fun exprOpt => exprOpt.map (·.map mapInstr)
  let newElems := m.elements.map fun el => el.mapAll mapInstr mapF
  let newCustom := remapNameSectionFull m (some mapFOpt) none

  return {
    m with
    funcTypes := newFuncTypes
    codes := finalCodes
    exports := newExports
    start := newStart
    tableInitExprs := newTableInitExprs
    globals := newGlobals
    elements := newElems
    customSections := newCustom
  }

end LeanEmscripten.Wasm
