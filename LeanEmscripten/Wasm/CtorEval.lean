import Std.Data.HashMap
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Metadata

namespace LeanEmscripten.Wasm

/-- Runtime value during compile-time `wasm-ctor-eval` concrete interpretation. -/
private inductive EvalVal where
  | i32 (v : UInt32)
  | i64 (v : UInt64)
  | f32 (bits : UInt32)
  | f64 (bits : UInt64)
  deriving BEq, Inhabited

private def EvalVal.default : ValType → EvalVal
  | .i32 => .i32 0
  | .i64 => .i64 0
  | .f32 => .f32 0
  | .f64 => .f64 0
  | _    => .i32 0

private def EvalVal.asU32 : EvalVal → Option UInt32
  | .i32 v => some v
  | _      => none

private def EvalVal.asU64 : EvalVal → Option UInt64
  | .i64 v => some v
  | _      => none

/-- Mutable machine state for compile-time evaluation of pure Wasm constructors. -/
private structure EvalState where
  memWrites : Std.HashMap Nat UInt8 := {}
  baseMem   : Std.HashMap Nat UInt8 := {}
  globals   : Array EvalVal := #[]
  steps     : Nat := 0
  maxSteps  : Nat := 100000

private def readByteMem (st : EvalState) (addr : Nat) : UInt8 :=
  match st.memWrites.get? addr with
  | some b => b
  | none => st.baseMem.getD addr 0

private def readU32Mem (st : EvalState) (addr : Nat) : UInt32 :=
  (readByteMem st addr).toUInt32 |||
  ((readByteMem st (addr + 1)).toUInt32 <<< 8) |||
  ((readByteMem st (addr + 2)).toUInt32 <<< 16) |||
  ((readByteMem st (addr + 3)).toUInt32 <<< 24)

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

/-- Execute a straight-line / pure-call Wasm function at compile time; returns `none` if impure/unsupported. -/
private partial def evalPureFunc (m : WasmModule) (funcIdx : Nat) (args : Array EvalVal)
    (st : EvalState) (depth : Nat := 0) : Option (EvalState × Option EvalVal) := Id.run do
  if depth > 16 || st.steps > st.maxSteps then return none
  let nImp := m.numImportedFuncs
  if funcIdx < nImp then return none  -- cannot evaluate external JS/host import!
  let some body := m.codes[funcIdx - nImp]? | return none
  let some ft := m.getFunctionType? funcIdx | return none

  -- Initialize locals
  let mut locals : Array EvalVal := args
  for ld in body.locals do
    for _ in [:ld.count] do
      locals := locals.push (EvalVal.default ld.valType)

  let mut curSt := st
  let mut stack : Array EvalVal := #[]
  let mut pc := 0
  while pc < body.instrs.size do
    curSt := { curSt with steps := curSt.steps + 1 }
    if curSt.steps > curSt.maxSteps then return none
    let ins := body.instrs[pc]!
    match ins with
    | .simple 0x01 => pc := pc + 1 -- nop
    | .simple 0x0b => -- end (only valid at final instruction in straight-line subset)
      if pc + 1 == body.instrs.size then
        let ret := if ft.results.isEmpty then none else stack.back?
        return some (curSt, ret)
      else
        return none
    | .simple 0x0f => -- return
      let ret := if ft.results.isEmpty then none else stack.back?
      return some (curSt, ret)
    | .simple 0x1a => -- drop
      if stack.isEmpty then return none
      stack := stack.pop
      pc := pc + 1
    | .i32Const v =>
      stack := stack.push (.i32 (Int32.ofInt v).toUInt32)
      pc := pc + 1
    | .i64Const v =>
      stack := stack.push (.i64 (Int64.ofInt v).toUInt64)
      pc := pc + 1
    | .f32Const bits =>
      stack := stack.push (.f32 bits)
      pc := pc + 1
    | .f64Const bits =>
      stack := stack.push (.f64 bits)
      pc := pc + 1
    | .localGet idx =>
      let some v := locals[idx]? | return none
      stack := stack.push v
      pc := pc + 1
    | .localSet idx =>
      let some v := stack.back? | return none
      stack := stack.pop
      if idx >= locals.size then return none
      locals := locals.set! idx v
      pc := pc + 1
    | .localTee idx =>
      let some v := stack.back? | return none
      if idx >= locals.size then return none
      locals := locals.set! idx v
      pc := pc + 1
    | .globalGet idx =>
      let some v := curSt.globals[idx]? | return none
      stack := stack.push v
      pc := pc + 1
    | .globalSet idx =>
      let some v := stack.back? | return none
      stack := stack.pop
      if idx >= curSt.globals.size then return none
      curSt := { curSt with globals := curSt.globals.set! idx v }
      pc := pc + 1
    | .call callee =>
      let some cft := m.getFunctionType? callee | return none
      if stack.size < cft.params.size then return none
      let startIdx := stack.size - cft.params.size
      let cArgs := stack.extract startIdx stack.size
      stack := stack.extract 0 startIdx
      match evalPureFunc m callee cArgs curSt (depth + 1) with
      | none => return none
      | some (st', retOpt) =>
        curSt := st'
        if let some rv := retOpt then
          stack := stack.push rv
        pc := pc + 1
    | .memOp 0x28 ma => -- i32.load
      let some (.i32 base) := stack.back? | return none
      stack := stack.pop
      let addr := base.toNat + ma.offset
      stack := stack.push (.i32 (readU32Mem curSt addr))
      pc := pc + 1
    | .memOp 0x36 ma => -- i32.store
      if stack.size < 2 then return none
      let some (.i32 val) := stack.back? | return none
      let some (.i32 base) := stack[stack.size - 2]? | return none
      stack := stack.pop.pop
      curSt := writeU32Mem curSt (base.toNat + ma.offset) val
      pc := pc + 1
    | .memOp 0x37 ma => -- i64.store
      if stack.size < 2 then return none
      let some (.i64 val) := stack.back? | return none
      let some (.i32 base) := stack[stack.size - 2]? | return none
      stack := stack.pop.pop
      curSt := writeU64Mem curSt (base.toNat + ma.offset) val
      pc := pc + 1
    | .memOp 0x3a ma => -- i32.store8
      if stack.size < 2 then return none
      let some (.i32 val) := stack.back? | return none
      let some (.i32 base) := stack[stack.size - 2]? | return none
      stack := stack.pop.pop
      curSt := { curSt with memWrites := curSt.memWrites.insert (base.toNat + ma.offset) val.toUInt8 }
      pc := pc + 1
    | .simple 0x6a => -- i32.add
      if stack.size < 2 then return none
      let some (.i32 b) := stack.back? | return none
      let some (.i32 a) := stack[stack.size - 2]? | return none
      stack := stack.pop.pop.push (.i32 (a + b))
      pc := pc + 1
    | .simple 0x6b => -- i32.sub
      if stack.size < 2 then return none
      let some (.i32 b) := stack.back? | return none
      let some (.i32 a) := stack[stack.size - 2]? | return none
      stack := stack.pop.pop.push (.i32 (a - b))
      pc := pc + 1
    | .simple 0x6c => -- i32.mul
      if stack.size < 2 then return none
      let some (.i32 b) := stack.back? | return none
      let some (.i32 a) := stack[stack.size - 2]? | return none
      stack := stack.pop.pop.push (.i32 (a * b))
      pc := pc + 1
    | _ => return none  -- bail out safely on complex control flow or unsupported op
  return some (curSt, if ft.results.isEmpty then none else stack.back?)

/-- Result of pure Lean `evalCtors` (`wasm-ctor-eval` replacement). -/
structure CtorEvalResult where
  wasmModule     : WasmModule
  succeededCtors : Array String
  deriving Inhabited

/--
Pure Lean replacement for `wasm-ctor-eval`.
Attempts to evaluate each requested constructor export at compile time; if evaluation
succeeds cleanly without external side effects, bakes memory writes into active data
segments, updates defined global initializers, and empties the evaluated constructor body!
-/
def evalCtors (m : WasmModule) (ctorNames : Array String) : CtorEvalResult := Id.run do
  -- Populate initial memory map from active data segments
  let mut baseMem : Std.HashMap Nat UInt8 := {}
  for seg in m.datas do
    if let some offExpr := seg.offsetExpr then
      if let some base := evalConstExpr offExpr then
        let start := if base < 0 then 0 else base.toNat
        for i in [:seg.data.size] do
          baseMem := baseMem.insert (start + i) seg.data[i]!

  -- Populate initial globals array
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

  let mut curSt : EvalState := { baseMem := baseMem, globals := initGlobs }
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
      curSt := st'
      succeeded := succeeded.push ctorName
      -- Replace evaluated ctor body with empty `end` (no-op)
      let ci := exp.index - nImpFuncs
      mod := { mod with codes := mod.codes.set! ci { locals := #[], instrs := #[.simple 0x0b] } }

  if succeeded.isEmpty then
    return { wasmModule := m, succeededCtors := #[] }

  -- Bake updated defined global initializers
  let mut newGlobals := mod.globals
  for gi in [:newGlobals.size] do
    let g := newGlobals[gi]!
    if let some gv := curSt.globals[nImpGlobs + gi]? then
      let newInit : Option (Array Instr) := match gv with
        | .i32 v => some #[.i32Const v.toInt32.toInt, .simple 0x0b]
        | .i64 v => some #[.i64Const v.toInt64.toInt, .simple 0x0b]
        | .f32 b => some #[.f32Const b, .simple 0x0b]
        | .f64 b => some #[.f64Const b, .simple 0x0b]
      if let some ni := newInit then
        newGlobals := newGlobals.set! gi { g with init := ni }

  -- Bake contiguous runs of written memory bytes as active data segments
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
    newDatas := newDatas.push {
      flags := 0
      memIdx := 0
      offsetExpr := some #[.i32Const (startAddr : Int), .simple 0x0b]
      data := runBytes
    }

  return {
    wasmModule := { mod with globals := newGlobals, datas := newDatas }
    succeededCtors := succeeded
  }

end LeanEmscripten.Wasm
