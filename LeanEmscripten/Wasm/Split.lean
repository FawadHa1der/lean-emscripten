import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser

namespace LeanEmscripten.Wasm

/--
Pure Lean replacement for `wasm-split --instrument`:
Injects a call-count instrumentation global per defined function and exports
`__write_profile(ptr: i32, len: i32) -> i32` so runtime profiles can be collected
for subsequent `--multi-split` runs.
-/
def instrumentForSplit (m : WasmModule) : WasmModule := Id.run do
  if (m.getExport? "__write_profile").isSome then return m
  let mut mod := m
  let nDefined := mod.codes.size
  let baseGlob := mod.numImportedGlobals + mod.globals.size
  let isMem64 := (m.getMemoryLimits? 0 |>.map (·.is64)).getD false
  let ptrTy : ValType := if isMem64 then .i64 else .i32

  -- Add one mutable i32 counter global per defined function
  let mut newGlobs := mod.globals
  for _ in [:nDefined] do
    newGlobs := newGlobs.push { valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] }

  -- Prepend counter increment (`g = g + 1`) to each defined function
  let mut newCodes := mod.codes
  for ci in [:nDefined] do
    if let some b := newCodes[ci]? then
      let gIdx := baseGlob + ci
      let inc : Array Instr := #[.globalGet gIdx, .i32Const 1, .simple 0x6a, .globalSet gIdx]
      newCodes := newCodes.set! ci { b with instrs := inc ++ b.instrs }

  -- Export `__write_profile(buf: ptrTy, size: ptrTy) -> ptrTy` writing 4-byte counts (#34)
  let (mod1, profTidx) := { mod with globals := newGlobs, codes := newCodes }.internFuncType
    { params := #[ptrTy, ptrTy], results := #[ptrTy] }
  let profFnIdx := mod1.numImportedFuncs + mod1.funcTypes.size
  let byteLen := nDefined * 4
  let lenConst : Instr := if isMem64 then .i64Const (byteLen : Int) else .i32Const (byteLen : Int)
  let geUOp : Instr := .simple (if isMem64 then 0x5a else 0x4f) -- i64.ge_u / i32.ge_u
  let mut profInstrs : Array Instr := #[
    .localGet 1, lenConst, geUOp,
    .«if» .empty
  ]
  for ci in [:nDefined] do
    profInstrs := profInstrs.push (.localGet 0)
      |>.push (.globalGet (baseGlob + ci))
      |>.push (.memOp 0x36 { align := 2, offset := ci * 4 })
  profInstrs := profInstrs.push (.simple 0x0b)
    |>.push lenConst
    |>.push (.simple 0x0b)

  return {
    mod1 with
    funcTypes := mod1.funcTypes.push profTidx
    codes := mod1.codes.push { locals := #[], instrs := profInstrs }
    exports := mod1.exports.push { name := "__write_profile", kind := .func, index := profFnIdx }
  }

/-- Output of `multiSplitModule`: primary module plus `(outputFilename, secondaryModule)` pairs. -/
structure SplitOutput where
  primary     : WasmModule
  secondaries : Array (String × WasmModule)
  deriving Inhabited

/-- Collect all function indices referenced by `call`, `return_call`, or `ref.func` in a function body. -/
private def collectReferencedFuncs (body : FuncBody) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array Nat := #[]
  for ins in body.instrs do
    match ins with
    | .call fi | .returnCall fi | .refFunc fi =>
      if !seen.contains fi then
        seen := seen.insert fi
        out := out.push fi
    | _ => pure ()
  return out

/-- Collect all global indices referenced by `global.get` / `global.set` in a function body. -/
private def collectReferencedGlobals (body : FuncBody) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array Nat := #[]
  for ins in body.instrs do
    match ins with
    | .globalGet gi | .globalSet gi =>
      if !seen.contains gi then
        seen := seen.insert gi
        out := out.push gi
    | _ => pure ()
  return out

/-- Check whether a function body uses module-local passive segments, non-0 tables, or EH tags that cannot be split without cross-module imports (#34). -/
private def bodyHasUnsplittableOps (body : FuncBody) : Bool :=
  body.instrs.any fun ins =>
    match ins with
    | .memoryInit _ _ | .dataDrop _ | .tableInit _ _ | .elemDrop _
    | .throw _ | .catchLegacy _ | .tryTable _ _ => true
    | .callIndirect _ tblIdx | .returnCallIndirect _ tblIdx => tblIdx != 0
    | _ => false

/-- Remap function and global indices inside a `FuncBody`. -/
private def remapBodyIndices (body : FuncBody) (fnMap : Std.HashMap Nat Nat)
    (globMap : Std.HashMap Nat Nat) : FuncBody :=
  let newInstrs := body.instrs.map fun ins =>
    match ins with
    | .call fi => .call (fnMap.getD fi fi)
    | .returnCall fi => .returnCall (fnMap.getD fi fi)
    | .refFunc fi => .refFunc (fnMap.getD fi fi)
    | .globalGet gi => .globalGet (globMap.getD gi gi)
    | .globalSet gi => .globalSet (globMap.getD gi gi)
    | other => other
  { body with instrs := newInstrs }

/--
Pure Lean replacement for `wasm-split --multi-split --manifest`:
Partitions defined functions into `primary` + named deferred secondary `.wasm` modules:
1. Exports shared `memory`, `__indirect_function_table` (expanding/creating table 0 with 1 reserved
   slot per deferred function), plus any primary globals/functions referenced by secondary bodies.
2. Replaces moved function bodies in `primary` with compact trampolines that dispatch through their
   reserved `__indirect_function_table` slot (`call_indirect`), shrinking `primary` while keeping
   every call site valid.
3. Builds each secondary module importing shared `memory`, `__indirect_function_table`, and all
   referenced primary functions/globals, remaps all `call`/`ref.func`/`global.*` indices cleanly,
   exports the deferred functions, and attaches an active element segment that hot-patches
   `primary.__indirect_function_table` on instantiation!
-/
def multiSplitModule (m : WasmModule) (manifestGroups : Array (String × Array String)) : SplitOutput := Id.run do
  let ns := parseNameSection m
  let nImp := m.numImportedFuncs
  let mut nameToIdx : Std.HashMap String Nat := {}
  for (fi, nm) in ns.funcNames.toList do
    nameToIdx := nameToIdx.insert nm fi
  for exp in m.exports do
    if exp.kind == .func then
      nameToIdx := nameToIdx.insert exp.name exp.index

  -- Resolve groups to unique defined function indices (skipping functions using passive data/memory.init/tags, #34)
  let mut movedSet : Std.HashSet Nat := {}
  let mut resolvedGroups : Array (String × Array (String × Nat)) := #[]
  for (outFile, fnNames) in manifestGroups do
    let mut groupFns : Array (String × Nat) := #[]
    for fn in fnNames do
      if let some fIdx := nameToIdx.get? fn then
        if fIdx >= nImp && !movedSet.contains fIdx then
          let ci := fIdx - nImp
          if ci < m.codes.size && ci < m.funcTypes.size then
            if let some body := m.codes[ci]? then
              if !bodyHasUnsplittableOps body then
                movedSet := movedSet.insert fIdx
                groupFns := groupFns.push (fn, fIdx)
    resolvedGroups := resolvedGroups.push (outFile, groupFns)

  if movedSet.isEmpty then
    return { primary := m, secondaries := #[] }

  let mut primary := m
  -- Ensure primary has a table 0 and enough capacity for `movedSet.size` new trampoline slots
  let totalMoved := movedSet.size
  let baseSlot : Nat ← Id.run do
    if primary.numImportedTables > 0 then
      for imp in primary.imports do
        if let .table tt := imp.desc then
          return tt.limits.initial
      return 0
    else if h : primary.tables.size > 0 then
      return primary.tables[0].limits.initial
    else
      return 0

  if primary.numImportedTables == 0 then
    if h : primary.tables.size > 0 then
      let t0 := primary.tables[0]
      let newInit := baseSlot + totalMoved
      let newMax := t0.limits.maximum.map fun mx => max mx newInit
      let lim' := { t0.limits with initial := newInit, maximum := newMax }
      primary := { primary with tables := primary.tables.set! 0 { t0 with limits := lim' } }
    else
      primary := {
        primary with
        tables := #[{ elemType := .funcref, limits := { flags := 0, initial := totalMoved } }]
      }

  -- Ensure primary exports memory 0 and table 0
  if !primary.memories.isEmpty && (primary.exports.find? (fun e => e.kind == .memory && e.index == 0)).isNone then
    primary := { primary with exports := primary.exports.push { name := "memory", kind := .memory, index := 0 } }
  let primaryMemExportName :=
    match primary.exports.find? (fun e => e.kind == .memory && e.index == 0) with
    | some e => e.name
    | none => "memory"
  if (primary.exports.find? (fun e => e.kind == .table && e.index == 0)).isNone then
    primary := { primary with exports := primary.exports.push { name := "__indirect_function_table", kind := .table, index := 0 } }
  let primaryTblExportName :=
    match primary.exports.find? (fun e => e.kind == .table && e.index == 0) with
    | some e => e.name
    | none => "__indirect_function_table"

  let primaryTblType : TableType :=
    if primary.numImportedTables > 0 then
      (primary.imports.findSome? fun i => match i.desc with | .table tt => some tt | _ => none).getD
        { elemType := .funcref, limits := { flags := 0, initial := baseSlot + totalMoved } }
    else
      primary.tables[0]!

  let isTbl0_64 := primaryTblType.limits.is64
  let slotConst (slot : Nat) : Instr :=
    if isTbl0_64 then .i64Const (slot : Int) else .i32Const (slot : Int)

  -- Assign each moved function a dedicated table slot and replace its primary body with a `call_indirect` trampoline!
  let mut slotMap : Std.HashMap Nat Nat := {}
  let mut nextSlot := baseSlot
  let mut primaryCodes := primary.codes
  for (_, groupFns) in resolvedGroups do
    for (_, fIdx) in groupFns do
      let slot := nextSlot
      nextSlot := nextSlot + 1
      slotMap := slotMap.insert fIdx slot
      let ci := fIdx - nImp
      let tidx := m.funcTypes[ci]!
      let ft := m.types[tidx]!
      let mut tramp : Array Instr := #[]
      for pi in [:ft.params.size] do
        tramp := tramp.push (.localGet pi)
      tramp := tramp.push (slotConst slot)
        |>.push (.callIndirect tidx 0)
        |>.push (.simple 0x0b)
      primaryCodes := primaryCodes.set! ci { locals := #[], instrs := tramp }
  primary := { primary with codes := primaryCodes }

  -- Track primary exports for cross-module functions/globals referenced by secondaries
  let mut primFnExport : Std.HashMap Nat String := {}
  for e in primary.exports do
    if e.kind == .func then primFnExport := primFnExport.insert e.index e.name
  let mut primGlobExport : Std.HashMap Nat String := {}
  for e in primary.exports do
    if e.kind == .global then primGlobExport := primGlobExport.insert e.index e.name

  let ensurePrimaryFnExport (fi : Nat) (p : WasmModule) (pMap : Std.HashMap Nat String)
      : String × WasmModule × Std.HashMap Nat String :=
    match pMap.get? fi with
    | some nm => (nm, p, pMap)
    | none =>
      let nm := s!"__split_fn_{fi}"
      (nm, { p with exports := p.exports.push { name := nm, kind := .func, index := fi } }, pMap.insert fi nm)

  let ensurePrimaryGlobExport (gi : Nat) (p : WasmModule) (gMap : Std.HashMap Nat String)
      : String × WasmModule × Std.HashMap Nat String :=
    match gMap.get? gi with
    | some nm => (nm, p, gMap)
    | none =>
      let nm := s!"__split_glob_{gi}"
      (nm, { p with exports := p.exports.push { name := nm, kind := .global, index := gi } }, gMap.insert gi nm)

  let getGlobalType (gi : Nat) : Option (ValType × Bool) := Id.run do
    let mut k := 0
    for imp in m.imports do
      if let .global vt mutb := imp.desc then
        if k == gi then return some (vt, mutb)
        k := k + 1
    let defIdx := gi - k
    if let some gd := m.globals[defIdx]? then
      return some (gd.valType, gd.mutable)
    return none

  let mut secondaries : Array (String × WasmModule) := #[]
  for (outFile, groupFns) in resolvedGroups do
    if groupFns.isEmpty then continue
    let groupIdxSet := Std.HashSet.ofList (groupFns.map (·.2)).toList

    -- Collect external functions and globals referenced by bodies in this secondary group
    let mut extFuncs : Array Nat := #[]
    let mut extFuncSeen : Std.HashSet Nat := {}
    let mut extGlobs : Array Nat := #[]
    let mut extGlobSeen : Std.HashSet Nat := {}
    for (_, fIdx) in groupFns do
      let body := m.codes[fIdx - nImp]!
      for rf in collectReferencedFuncs body do
        if !groupIdxSet.contains rf && !extFuncSeen.contains rf then
          extFuncSeen := extFuncSeen.insert rf
          extFuncs := extFuncs.push rf
      for rg in collectReferencedGlobals body do
        if !extGlobSeen.contains rg then
          extGlobSeen := extGlobSeen.insert rg
          extGlobs := extGlobs.push rg

    -- Build secondary imports: shared memory, shared table, external functions, external globals
    let mut secImports : Array Import := #[]
    if !primary.memories.isEmpty || primary.numImportedMemories > 0 then
      let memLim :=
        if primary.numImportedMemories > 0 then
          (primary.imports.findSome? fun i => match i.desc with | .memory l => some l | _ => none).getD { flags := 0, initial := 1 }
        else primary.memories[0]!
      secImports := secImports.push { module := "primary", field := primaryMemExportName, desc := .memory memLim }
    secImports := secImports.push { module := "primary", field := primaryTblExportName, desc := .table primaryTblType }

    let mut fnMap : Std.HashMap Nat Nat := {}
    let mut secImpFnCount : Nat := 0
    for ef in extFuncs do
      let (expNm, p', m') := ensurePrimaryFnExport ef primary primFnExport
      primary := p'; primFnExport := m'
      let tidx :=
        if ef < nImp then
          (Id.run do
            let mut k := 0
            for imp in m.imports do
              if let .func ti := imp.desc then
                if k == ef then return ti
                k := k + 1
            return 0)
        else m.funcTypes[ef - nImp]!
      secImports := secImports.push { module := "primary", field := expNm, desc := .func tidx }
      fnMap := fnMap.insert ef secImpFnCount
      secImpFnCount := secImpFnCount + 1

    let mut globMap : Std.HashMap Nat Nat := {}
    let mut secImpGlobCount : Nat := 0
    for eg in extGlobs do
      if let some (vt, mutb) := getGlobalType eg then
        let (expNm, p', g') := ensurePrimaryGlobExport eg primary primGlobExport
        primary := p'; primGlobExport := g'
        secImports := secImports.push { module := "primary", field := expNm, desc := .global vt mutb }
        globMap := globMap.insert eg secImpGlobCount
        secImpGlobCount := secImpGlobCount + 1

    -- Map moved functions in this group to their new defined indices in secondary
    for gi in [:groupFns.size] do
      let (_, origFIdx) := groupFns[gi]!
      fnMap := fnMap.insert origFIdx (secImpFnCount + gi)

    -- Build secondary defined functions, exports, and table-patching active element segments!
    let mut secFuncTypes : Array Nat := #[]
    let mut secCodes : Array FuncBody := #[]
    let mut secExports : Array Export := #[]
    let mut secElems : Array ElemSegment := #[]
    for gi in [:groupFns.size] do
      let (fnName, origFIdx) := groupFns[gi]!
      let ci := origFIdx - nImp
      let newFIdx := secImpFnCount + gi
      secFuncTypes := secFuncTypes.push m.funcTypes[ci]!
      secCodes := secCodes.push (remapBodyIndices m.codes[ci]! fnMap globMap)
      secExports := secExports.push { name := fnName, kind := .func, index := newFIdx }
      if let some slot := slotMap.get? origFIdx then
        secElems := secElems.push (.activeFuncs #[slotConst slot, .simple 0x0b] #[newFIdx])

    let secMod : WasmModule := {
      types := primary.types
      imports := secImports
      funcTypes := secFuncTypes
      elements := secElems
      codes := secCodes
      exports := secExports
    }
    secondaries := secondaries.push (outFile, secMod)

  return { primary := primary, secondaries := secondaries }

end LeanEmscripten.Wasm
