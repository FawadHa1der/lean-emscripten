import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser
import LeanEmscripten.Wasm.Encoder

namespace LeanEmscripten.Wasm

/-- Options controlling pure-Lean `wasm-emscripten-finalize` (`LeanEmscripten.Wasm.finalizeWasmModule`). -/
structure FinalizeOptions where
  bigint              : Bool := true
  dyncallsAll         : Bool := false
  dyncallsI64         : Bool := false
  checkStackOverflow  : Bool := false
  sideModule          : Bool := false
  standaloneWasm      : Bool := false
  exportOriginals     : Bool := false
  exportedHelpers     : Bool := true
  sourceMapUrl        : Option String := none
  deriving Repr, Inhabited

/-- Check whether a `FuncType` contains any `i64` parameter or return value. -/
def FuncType.hasI64 (ft : FuncType) : Bool :=
  ft.params.any (· == .i64) || ft.results.any (· == .i64)

/-- Legalize a `FuncType` for JS without BigInt: each `i64` param -> `(i32, i32)`, `i64` result -> `i32` (hi in tempRet0). -/
def legalizeFuncType (ft : FuncType) : FuncType :=
  let params := ft.params.foldl (init := #[]) fun acc t =>
    if t == .i64 then acc.push .i32 |>.push .i32 else acc.push t
  let results := ft.results.map fun t => if t == .i64 then .i32 else t
  { params := params, results := results }

/-- Locate or import `setTempRet0(i32)` and `getTempRet0() -> i32` function indices. -/
private def findOrEnsureTempRetHelpers (m : WasmModule) : WasmModule × Nat × Nat := Id.run do
  let findFuncByName (mod : WasmModule) (names : Array String) : Option Nat := Id.run do
    for e in mod.exports do
      if e.kind == .func && names.contains e.name then
        return some e.index
    let mut fi := 0
    for imp in mod.imports do
      if imp.desc.kind == .func then
        if names.contains imp.field then
          return some fi
        fi := fi + 1
    return none

  let mut mod := m
  let mut setIdx : Nat := 0
  let mut tempRetGlobalOpt : Option Nat := none
  match findFuncByName mod #["_emscripten_tempret_set", "setTempRet0", "__set_temp_ret"] with
  | some idx =>
    setIdx := idx
    -- If the existing setter is a trivial defined `[local.get 0, global.set g, end]`, recover its exact global `g`
    if idx >= mod.numImportedFuncs then
      if let some b := mod.codes[idx - mod.numImportedFuncs]? then
        match b.instrs.toList with
        | [.localGet 0, .globalSet g, .simple 0x0b] => tempRetGlobalOpt := some g
        | _ => pure ()
  | none =>
    let gIdx := mod.numImportedGlobals + mod.globals.size
    tempRetGlobalOpt := some gIdx
    mod := { mod with globals := mod.globals.push { valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] } }
    let (mod1, tidx) := mod.internFuncType { params := #[.i32], results := #[] }
    let fIdx := mod1.numImportedFuncs + mod1.funcTypes.size
    mod := {
      mod1 with
      funcTypes := mod1.funcTypes.push tidx
      codes := mod1.codes.push { locals := #[], instrs := #[.localGet 0, .globalSet gIdx, .simple 0x0b] }
      exports := mod1.exports.push { name := "__set_temp_ret", kind := .func, index := fIdx }
    }
    setIdx := fIdx

  let mut getIdx : Nat := 0
  match findFuncByName mod #["_emscripten_tempret_get", "getTempRet0", "__get_temp_ret"] with
  | some idx => getIdx := idx
  | none =>
    -- Never blindly bind to an unrelated existing global (`#32`); reuse only the verified tempRet global or allocate a fresh i32 global
    let mut gIdx : Nat := 0
    match tempRetGlobalOpt with
    | some g => gIdx := g
    | none =>
      let g := mod.numImportedGlobals + mod.globals.size
      mod := { mod with globals := mod.globals.push { valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] } }
      gIdx := g
    let (mod1, tidx) := mod.internFuncType { params := #[], results := #[.i32] }
    let fIdx := mod1.numImportedFuncs + mod1.funcTypes.size
    mod := {
      mod1 with
      funcTypes := mod1.funcTypes.push tidx
      codes := mod1.codes.push { locals := #[], instrs := #[.globalGet gIdx, .simple 0x0b] }
      exports := mod1.exports.push { name := "__get_temp_ret", kind := .func, index := fIdx }
    }
    getIdx := fIdx

  return (mod, setIdx, getIdx)

/--
Legalize JS-boundary `i64` exports and imports when `WASM_BIGINT=0`:
- For each exported function with `i64` in its signature, generate a legalized wrapper
  taking `(lo: i32, hi: i32)` pairs and splitting `i64` return via `setTempRet0`,
  and re-point the export to the wrapper (optionally exporting `orig$<name>`).
- For each imported function with `i64` in its signature, legalize its import type
  and wrap all internal call sites through an adapter function that packs/unpacks `i64`.
-/
def legalizeJsInterface (m : WasmModule) (exportOriginals : Bool := false) : WasmModule := Id.run do
  let mut hasAnyI64Boundary := false
  for exp in m.exports do
    if exp.kind == .func then
      if let some ft := m.getFunctionType? exp.index then
        if ft.hasI64 then hasAnyI64Boundary := true
  for imp in m.imports do
    match imp.desc with
    | .func tidx =>
      if let some ft := m.types[tidx]? then
        if ft.hasI64 then hasAnyI64Boundary := true
    | _ => pure ()
  if !hasAnyI64Boundary then
    return m

  let (mod0, setTempRetIdx, getTempRetIdx) := findOrEnsureTempRetHelpers m
  let mut mod := mod0

  -- 1. Legalize i64 imports: change import signature to legalized type, generate internal thunk, remap internal calls
  let mut importFuncIdx : Nat := 0
  let mut importRemap : Std.HashMap Nat Nat := {}
  let mut newImports : Array Import := #[]
  for imp in mod.imports do
    match imp.desc with
    | .func tidx =>
      let curIdx := importFuncIdx
      importFuncIdx := importFuncIdx + 1
      match mod.types[tidx]? with
      | some ft =>
        if ft.hasI64 then
          let legFt := legalizeFuncType ft
          let (mod1, legTidx) := mod.internFuncType legFt
          mod := mod1
          newImports := newImports.push { imp with desc := .func legTidx }
          -- Create internal thunk with original signature `ft` that calls legalized import `curIdx`
          let thunkIdx := mod.numImportedFuncs + mod.funcTypes.size
          let mut instrs : Array Instr := #[]
          for pi in [:ft.params.size] do
            if ft.params[pi]! == .i64 then
              -- lo = i32.wrap_i64(param), hi = i32.wrap_i64(i64.shr_u(param, 32))
              instrs := instrs.push (.localGet pi) |>.push (.simple 0xa7) -- i32.wrap_i64
              instrs := instrs.push (.localGet pi) |>.push (.i64Const 32) |>.push (.simple 0x88) |>.push (.simple 0xa7)
            else
              instrs := instrs.push (.localGet pi)
          instrs := instrs.push (.call curIdx)
          if ft.results[0]? == some .i64 then
            -- Stack has lo: i32; combine with getTempRet0() << 32
            -- i64.or(i64.extend_i32_u(lo), i64.shl(i64.extend_i32_u(getTempRet0()), 32))
            instrs := instrs.push (.simple 0xad) -- i64.extend_i32_u
            instrs := instrs.push (.call getTempRetIdx) |>.push (.simple 0xad)
              |>.push (.i64Const 32) |>.push (.simple 0x86) -- i64.shl
              |>.push (.simple 0x84) -- i64.or
          instrs := instrs.push (.simple 0x0b)
          mod := {
            mod with
            funcTypes := mod.funcTypes.push tidx
            codes := mod.codes.push { locals := #[], instrs := instrs }
          }
          importRemap := importRemap.insert curIdx thunkIdx
        else
          newImports := newImports.push imp
      | none =>
        newImports := newImports.push imp
    | _ =>
      newImports := newImports.push imp

  mod := { mod with imports := newImports }

  -- Remap calls to legalized imports inside original (non-thunk) defined functions & elements
  if !importRemap.isEmpty then
    let origCodeCount := m.codes.size
    let remapCall (fidx : Nat) : Nat := importRemap.getD fidx fidx
    let remapInstr : Instr → Instr
      | .call fi => .call (remapCall fi)
      | .returnCall fi => .returnCall (remapCall fi)
      | .refFunc fi => .refFunc (remapCall fi)
      | other => other
    let mut newCodes := mod.codes
    for ci in [:origCodeCount] do
      let b := newCodes[ci]!
      newCodes := newCodes.set! ci { b with instrs := b.instrs.map remapInstr }
    let newElems := mod.elements.map fun el => el.mapAll remapInstr remapCall
    mod := { mod with codes := newCodes, elements := newElems }

  -- 2. Legalize i64 exports: create wrapper with legalized signature & re-point export
  let mut newExports : Array Export := #[]
  for exp in mod.exports do
    if exp.kind == .func && !exp.name.startsWith "orig$" then
      match mod.getFunctionType? exp.index with
      | some ft =>
        if ft.hasI64 then
          let legFt := legalizeFuncType ft
          let (mod1, legTidx) := mod.internFuncType legFt
          mod := mod1
          let wrapIdx := mod.numImportedFuncs + mod.funcTypes.size
          let mut instrs : Array Instr := #[]
          let mut argPos : Nat := 0
          for pt in ft.params do
            if pt == .i64 then
              -- Combine (argPos: lo, argPos+1: hi) -> i64
              instrs := instrs.push (.localGet argPos) |>.push (.simple 0xad)
                |>.push (.localGet (argPos + 1)) |>.push (.simple 0xad)
                |>.push (.i64Const 32) |>.push (.simple 0x86) |>.push (.simple 0x84)
              argPos := argPos + 2
            else
              instrs := instrs.push (.localGet argPos)
              argPos := argPos + 1
          let targetIdx := importRemap.getD exp.index exp.index
          instrs := instrs.push (.call targetIdx)
          let mut extraLocals : Array LocalDecl := #[]
          if ft.results[0]? == some .i64 then
            let tmpLocal := legFt.params.size
            extraLocals := #[{ count := 1, valType := .i64 }]
            instrs := instrs.push (.localTee tmpLocal)
              |>.push (.i64Const 32) |>.push (.simple 0x88) |>.push (.simple 0xa7)
              |>.push (.call setTempRetIdx)
              |>.push (.localGet tmpLocal) |>.push (.simple 0xa7)
          instrs := instrs.push (.simple 0x0b)
          mod := {
            mod with
            funcTypes := mod.funcTypes.push legTidx
            codes := mod.codes.push { locals := extraLocals, instrs := instrs }
          }
          newExports := newExports.push { exp with index := wrapIdx }
          if exportOriginals then
            newExports := newExports.push { name := "orig$" ++ exp.name, kind := .func, index := targetIdx }
        else
          newExports := newExports.push exp
      | none =>
        newExports := newExports.push exp
    else
      newExports := newExports.push exp

  return { mod with exports := newExports }

/--
Generate `dynCall_<sig>` exported indirect-call trampolines for signatures in the indirect function table.
Used when `DYNCALLS=1` (`dyncallsAll`) or `WASM_BIGINT=0` (`dyncallsI64`).
-/
def generateDynCalls (m : WasmModule) (allSigs : Bool) (i64Only : Bool) (bigint : Bool) : WasmModule := Id.run do
  if !allSigs && !i64Only then return m
  -- Ensure table 0 exists and detect table64 index width (#32)
  let tbl0Opt : Option TableType :=
    match m.imports.findSome? (fun imp => match imp.desc with | .table tt => some tt | _ => none) with
    | some tt => some tt
    | none => m.tables[0]?
  let some tbl0 := tbl0Opt | return m
  let isTbl64 := tbl0.limits.is64
  let tblIdxTy : ValType := if isTbl64 then .i64 else .i32

  -- Collect function types referenced in all table-0 element segments (#29)
  let mut tableSigs : Std.HashMap String (Nat × FuncType) := {}
  for el in m.elements do
    let targetsTable0 := match el with
      | .activeFuncs _ _ | .activeExprs _ _ => true
      | .activeTableFuncs t _ _ _ | .activeTableExprs t _ _ _ => t == 0
      | _ => false
    if targetsTable0 then
      for fi in el.collectFuncIndices do
        if let some tidx := m.getFunctionTypeIdx? fi then
          if let some ft := m.types[tidx]? then
            if allSigs || (i64Only && ft.hasI64) then
              let sig := ft.toEmscriptenSig
              if !tableSigs.contains sig then
                tableSigs := tableSigs.insert sig (tidx, ft)

  if tableSigs.isEmpty then return m

  let (mod0, setTempRetIdx, _) :=
    if !bigint then findOrEnsureTempRetHelpers m else (m, 0, 0)
  let mut mod := mod0

  for (sig, (origTidx, ft)) in tableSigs.toList do
    let expName := "dynCall_" ++ sig
    if (mod.getExport? expName).isSome then continue
    -- Signature of dynCall_<sig>: (fptr: tblIdxTy, params...) -> result
    if bigint || (!ft.hasI64 && !isTbl64) then
      let dynFt : FuncType := { params := #[tblIdxTy] ++ ft.params, results := ft.results }
      let (mod1, dynTidx) := mod.internFuncType dynFt
      let fIdx := mod1.numImportedFuncs + mod1.funcTypes.size
      let mut instrs : Array Instr := #[]
      for pi in [:ft.params.size] do
        instrs := instrs.push (.localGet (pi + 1))
      instrs := instrs.push (.localGet 0)
      instrs := instrs.push (.callIndirect origTidx 0)
      instrs := instrs.push (.simple 0x0b)
      mod := {
        mod1 with
        funcTypes := mod1.funcTypes.push dynTidx
        codes := mod1.codes.push { locals := #[], instrs := instrs }
        exports := mod1.exports.push { name := expName, kind := .func, index := fIdx }
      }
    else
      -- Legalized dynCall for i64 / table64 without BigInt
      let legFt := legalizeFuncType ft
      let fptrParams : Array ValType := if isTbl64 then #[.i32, .i32] else #[.i32]
      let dynFt : FuncType := { params := fptrParams ++ legFt.params, results := legFt.results }
      let (mod1, dynTidx) := mod.internFuncType dynFt
      let fIdx := mod1.numImportedFuncs + mod1.funcTypes.size
      let mut instrs : Array Instr := #[]
      let mut argPos : Nat := fptrParams.size
      for pt in ft.params do
        if pt == .i64 then
          instrs := instrs.push (.localGet argPos) |>.push (.simple 0xad)
            |>.push (.localGet (argPos + 1)) |>.push (.simple 0xad)
            |>.push (.i64Const 32) |>.push (.simple 0x86) |>.push (.simple 0x84)
          argPos := argPos + 2
        else
          instrs := instrs.push (.localGet argPos)
          argPos := argPos + 1
      if isTbl64 then
        instrs := instrs.push (.localGet 0) |>.push (.simple 0xad)
          |>.push (.localGet 1) |>.push (.simple 0xad)
          |>.push (.i64Const 32) |>.push (.simple 0x86) |>.push (.simple 0x84)
      else
        instrs := instrs.push (.localGet 0)
      instrs := instrs.push (.callIndirect origTidx 0)
      let mut extraLocals : Array LocalDecl := #[]
      if ft.results[0]? == some .i64 then
        let tmpLocal := dynFt.params.size
        extraLocals := #[{ count := 1, valType := .i64 }]
        instrs := instrs.push (.localTee tmpLocal)
          |>.push (.i64Const 32) |>.push (.simple 0x88) |>.push (.simple 0xa7)
          |>.push (.call setTempRetIdx)
          |>.push (.localGet tmpLocal) |>.push (.simple 0xa7)
      instrs := instrs.push (.simple 0x0b)
      mod := {
        mod1 with
        funcTypes := mod1.funcTypes.push dynTidx
        codes := mod1.codes.push { locals := extraLocals, instrs := instrs }
        exports := mod1.exports.push { name := expName, kind := .func, index := fIdx }
      }

  return mod

/--
Instrument `__stack_pointer` updates with bounds checks (`--check-stack-overflow`).
Locates `__stack_pointer` via export or `name` custom section and checks against
`__stack_low` / `__stack_high` (or `_emscripten_stack_get_end` / `_emscripten_stack_get_base`).
-/
def injectStackOverflowCheck (m : WasmModule) : WasmModule := Id.run do
  let spIdxOpt : Option Nat :=
    match m.getExport? "__stack_pointer" with
    | some e => if e.kind == .global then some e.index else none
    | none =>
      let ns := parseNameSection m
      match ns.globalNames.toList.find? (fun p => p.2 == "__stack_pointer") with
      | some p => some p.1
      | none =>
        -- Fallback: global 0 is LLVM's standard `__stack_pointer` if mutable i32/i64
        if m.numImportedGlobals == 0 then
          match m.globals[0]? with
          | some g => if g.mutable && (g.valType == .i32 || g.valType == .i64) then some 0 else none
          | none => none
        else none
  let some spIdx := spIdxOpt | return m
  let isMem64 := m.memories.any (·.is64) || m.imports.any fun imp =>
    match imp.desc with | .memory mt => mt.is64 | _ => false
  let ptrTy : ValType := if isMem64 then .i64 else .i32
  let zeroConst : Instr := if isMem64 then .i64Const 0 else .i32Const 0
  let neOp : Instr := .simple (if isMem64 then 0x52 else 0x47)   -- ne
  let ltUOp : Instr := .simple (if isMem64 then 0x54 else 0x49)  -- lt_u
  let gtUOp : Instr := .simple (if isMem64 then 0x56 else 0x4b)  -- gt_u
  let geUOp : Instr := .simple (if isMem64 then 0x5a else 0x4f)  -- ge_u

  -- Add mutable `__stack_max` and `__stack_min` globals (initialized to 0 = unchecked until `__set_stack_limits` is called)
  let stackMaxG := m.numImportedGlobals + m.globals.size
  let stackMinG := stackMaxG + 1
  let mut mod := {
    m with
    globals := m.globals
      |>.push { valType := ptrTy, mutable := true, init := #[zeroConst, .simple 0x0b] }
      |>.push { valType := ptrTy, mutable := true, init := #[zeroConst, .simple 0x0b] }
  }

  -- Instrument every `global.set __stack_pointer` in existing defined functions
  let newCodes := mod.codes.map fun body => Id.run do
    let mut out : Array Instr := Array.mkEmpty body.instrs.size
    for ins in body.instrs do
      out := out.push ins
      if let .globalSet gidx := ins then
        if gidx == spIdx then
          -- if (stackMax != 0) { if (sp > stackMax || sp < stackMin) unreachable; }
          out := out
            |>.push (.globalGet stackMaxG) |>.push zeroConst |>.push neOp
            |>.push (.«if» .empty)
              |>.push (.globalGet spIdx) |>.push (.globalGet stackMaxG) |>.push gtUOp
              |>.push (.globalGet spIdx) |>.push (.globalGet stackMinG) |>.push ltUOp
              |>.push (.simple 0x72) -- i32.or
              |>.push (.«if» .empty)
                |>.push (.simple 0x00) -- unreachable
              |>.push (.simple 0x0b)
            |>.push (.simple 0x0b)
    return { body with instrs := out }
  mod := { mod with codes := newCodes }

  -- Emit & export `__set_stack_limits(a : ptrTy, b : ptrTy)` (storing max -> stackMaxG, min -> stackMinG)
  if (mod.getExport? "__set_stack_limits").isNone then
    let (mod1, setLimTidx) := mod.internFuncType { params := #[ptrTy, ptrTy], results := #[] }
    let setLimFidx := mod1.numImportedFuncs + mod1.funcTypes.size
    let setLimInstrs : Array Instr := #[
      .localGet 0, .localGet 1, geUOp,
      .«if» .empty,
        .localGet 0, .globalSet stackMaxG,
        .localGet 1, .globalSet stackMinG,
      .simple 0x05, -- else
        .localGet 1, .globalSet stackMaxG,
        .localGet 0, .globalSet stackMinG,
      .simple 0x0b,
      .simple 0x0b
    ]
    mod := {
      mod1 with
      funcTypes := mod1.funcTypes.push setLimTidx
      codes := mod1.codes.push { locals := #[], instrs := setLimInstrs }
      exports := mod1.exports.push { name := "__set_stack_limits", kind := .func, index := setLimFidx }
    }
  return mod

/--
Pure Lean replacement for `wasm-emscripten-finalize`.
Runs legalization, dynCall synthesis, stack overflow checks, and sourceMappingURL attachment.
-/
def finalizeWasmModule (m : WasmModule) (opts : FinalizeOptions) : WasmModule := Id.run do
  let mut mod := m
  if opts.dyncallsAll || opts.dyncallsI64 then
    mod := generateDynCalls mod opts.dyncallsAll opts.dyncallsI64 opts.bigint
  if !opts.bigint then
    mod := legalizeJsInterface mod opts.exportOriginals
  if opts.checkStackOverflow then
    mod := injectStackOverflowCheck mod
  if let some url := opts.sourceMapUrl then
    let filtered := mod.customSections.filter fun cs => cs.name != "sourceMappingURL"
    let utf8 := url.toUTF8
    let payload := Encoding.encodeUleb utf8.size ++ utf8
    mod := { mod with customSections := filtered.push { name := "sourceMappingURL", payload := payload } }
  return mod

end LeanEmscripten.Wasm
