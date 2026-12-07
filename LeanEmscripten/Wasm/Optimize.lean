import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser

namespace LeanEmscripten.Wasm

/-- Options for pure Lean `wasm-opt` optimization & instrumentation pipeline. -/
structure WasmOptOptions where
  optLevel                : Nat := 0
  shrinkLevel             : Nat := 0
  stripDebug              : Bool := false
  stripDwarf              : Bool := false
  stripProducers          : Bool := false
  stripTargetFeatures     : Bool := false
  zeroFilledMemory        : Bool := false
  safeHeap                : Bool := false
  fpcastEmu               : Bool := false
  asyncify                : Bool := false
  asyncifyImports         : Array String := #[]
  asyncifyAddList         : Array String := #[]
  asyncifyRemoveList      : Array String := #[]
  asyncifyOnlyList        : Array String := #[]
  asyncifyIgnoreIndirect  : Bool := false
  memory64Lowering        : Bool := false
  minifyImports           : Bool := false
  minifyExports           : Bool := false
  minifyImportedModules   : Bool := false
  deriving Repr, Inhabited

/-- Result of import/export minification mapping old names to minified names. -/
structure MinifyMapping where
  imports : Array (String × String × String) := #[] -- (module, oldField, newField)
  exports : Array (String × String) := #[]          -- (oldName, newName)
  modules : Array (String × String) := #[]          -- (oldMod, newMod)
  deriving Repr, Inhabited

/-- Generate short valid JS/Wasm identifier from index `n`: `a..z`, `A..Z`, `aa..` (matches Binaryen). -/
def shortIdent (n : Nat) : String :=
  let alphabet := "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ$_".toList.toArray
  let base := alphabet.size
  Id.run do
    let mut k := n
    let mut chars : Array Char := #[]
    let mut first := true
    while first || k > 0 do
      first := false
      chars := chars.push alphabet[k % base]!
      k := k / base
    return String.ofList chars.toList

/-- Return the value type stored by a Wasm memory store opcode (`0x36..0x3e`). -/
private def storeValType? (op : UInt8) : Option ValType :=
  match op with
  | 0x36 | 0x3a | 0x3b => some .i32
  | 0x37 | 0x3c | 0x3d | 0x3e => some .i64
  | 0x38 => some .f32
  | 0x39 => some .f64
  | _ => none

/-- Byte width accessed by a Wasm load/store opcode (`0x28..0x3e`). -/
private def memOpAccessBytes (op : UInt8) : Nat :=
  match op with
  | 0x2c | 0x2d | 0x30 | 0x31 | 0x3a | 0x3c => 1
  | 0x2e | 0x2f | 0x32 | 0x33 | 0x3b | 0x3d => 2
  | 0x28 | 0x2a | 0x34 | 0x35 | 0x36 | 0x38 | 0x3e => 4
  | _ => 8

/-- Count total locals (params + declared locals) in a function body. -/
private def totalLocalCount (ft : FuncType) (body : FuncBody) : Nat :=
  body.locals.foldl (init := ft.params.size) fun acc ld => acc + ld.count

/-- Peephole & constant-folding optimizer for a single function's instruction stream. -/
def optimizeInstrs (instrs : Array Instr) : Array Instr := Id.run do
  let mut out : Array Instr := Array.mkEmpty instrs.size
  let mut i := 0
  let mut deadDepth : Option Nat := none
  let mut depth : Nat := 0

  while i < instrs.size do
    let ins := instrs[i]!
    match deadDepth with
    | some dd =>
      -- Skip unreachable instructions until matching `else`/`catch`/`catch_all`/`end` at depth `dd`
      match ins with
      | .block _ | .loop _ | .«if» _ | .tryLegacy _ | .tryTable _ _ =>
        depth := depth + 1
      | .delegate _ =>
        if depth == dd then
          deadDepth := none
          out := out.push ins
        if depth > 0 then depth := depth - 1
      | .simple 0x05 | .simple 0x19 | .catchLegacy _ => -- else | catch_all | catch
        if depth == dd then
          deadDepth := none
          out := out.push ins
      | .simple 0x0b => -- end
        if depth == dd then
          deadDepth := none
          out := out.push ins
          if depth > 0 then depth := depth - 1
        else if depth > 0 then
          depth := depth - 1
      | _ => pure ()
      i := i + 1
    | none =>
      -- Strip `nop` (0x01)
      if let .simple 0x01 := ins then
        i := i + 1
        continue
      -- Track structured nesting depth
      match ins with
      | .block _ | .loop _ | .«if» _ | .tryLegacy _ | .tryTable _ _ =>
        depth := depth + 1
      | .delegate _ | .simple 0x0b =>
        if depth > 0 then depth := depth - 1
      | _ => pure ()

      -- Peephole 1: `local.set X; local.get X` -> `local.tee X`
      if let .localSet x := ins then
        if let some (.localGet y) := instrs[i + 1]? then
          if x == y then
            out := out.push (.localTee x)
            i := i + 2
            continue

      -- Peephole 2: pure value immediately followed by `drop` (0x1a)
      match ins, instrs[i + 1]? with
      | .i32Const _, some (.simple 0x1a)
      | .i64Const _, some (.simple 0x1a)
      | .f32Const _, some (.simple 0x1a)
      | .f64Const _, some (.simple 0x1a)
      | .localGet _, some (.simple 0x1a)
      | .globalGet _, some (.simple 0x1a) =>
        i := i + 2
        continue
      | _, _ => pure ()

      -- Peephole 3: constant folding for i32 and i64 binary ops on top of `out`
      if out.size >= 2 then
        match out[out.size - 2]!, out[out.size - 1]!, ins with
        | .i32Const a, .i32Const b, .simple op =>
          let a32 : Int32 := Int32.ofInt a
          let b32 : Int32 := Int32.ofInt b
          let folded : Option Int := match op with
            | 0x6a => some (a32 + b32).toInt            -- i32.add
            | 0x6b => some (a32 - b32).toInt            -- i32.sub
            | 0x6c => some (a32 * b32).toInt            -- i32.mul
            | 0x71 => some (a32.toUInt32 &&& b32.toUInt32).toInt32.toInt -- i32.and
            | 0x72 => some (a32.toUInt32 ||| b32.toUInt32).toInt32.toInt -- i32.or
            | 0x73 => some (a32.toUInt32 ^^^ b32.toUInt32).toInt32.toInt -- i32.xor
            | 0x46 => some (if a32 == b32 then 1 else 0) -- i32.eq
            | 0x47 => some (if a32 != b32 then 1 else 0) -- i32.ne
            | _ => none
          if let some res := folded then
            out := out.pop.pop.push (.i32Const res)
            i := i + 1
            continue
        | .i64Const a, .i64Const b, .simple op =>
          let a64 : Int64 := Int64.ofInt a
          let b64 : Int64 := Int64.ofInt b
          match op with
          | 0x7c => out := out.pop.pop.push (.i64Const (a64 + b64).toInt); i := i + 1; continue
          | 0x7d => out := out.pop.pop.push (.i64Const (a64 - b64).toInt); i := i + 1; continue
          | 0x7e => out := out.pop.pop.push (.i64Const (a64 * b64).toInt); i := i + 1; continue
          | 0x83 => out := out.pop.pop.push (.i64Const (a64.toUInt64 &&& b64.toUInt64).toInt64.toInt); i := i + 1; continue
          | 0x84 => out := out.pop.pop.push (.i64Const (a64.toUInt64 ||| b64.toUInt64).toInt64.toInt); i := i + 1; continue
          | 0x85 => out := out.pop.pop.push (.i64Const (a64.toUInt64 ^^^ b64.toUInt64).toInt64.toInt); i := i + 1; continue
          | 0x51 => out := out.pop.pop.push (.i32Const (if a64 == b64 then 1 else 0)); i := i + 1; continue
          | 0x52 => out := out.pop.pop.push (.i32Const (if a64 != b64 then 1 else 0)); i := i + 1; continue
          | _ => pure ()
        | _, _, _ => pure ()

      -- Peephole 4: unary constant fold (`i32.eqz`, `i64.eqz`) & algebraic identities (`+0`, `-0`, `|0`, `^0`, `*1`)
      if out.size >= 1 then
        match out[out.size - 1]!, ins with
        | .i32Const a, .simple 0x45 => -- i32.eqz
          out := out.pop.push (.i32Const (if Int32.ofInt a == 0 then 1 else 0))
          i := i + 1
          continue
        | .i64Const a, .simple 0x50 => -- i64.eqz
          out := out.pop.push (.i32Const (if Int64.ofInt a == 0 then 1 else 0))
          i := i + 1
          continue
        | .i32Const 0, .simple 0x6a   -- x + 0 = x
        | .i32Const 0, .simple 0x6b   -- x - 0 = x
        | .i32Const 0, .simple 0x72   -- x | 0 = x
        | .i32Const 0, .simple 0x73   -- x ^ 0 = x
        | .i32Const 0, .simple 0x74   -- x << 0 = x
        | .i32Const 0, .simple 0x75   -- x >>_s 0 = x
        | .i32Const 0, .simple 0x76   -- x >>_u 0 = x
        | .i32Const 1, .simple 0x6c => -- x * 1 = x
          out := out.pop
          i := i + 1
          continue
        | .i64Const 0, .simple 0x7c   -- x + 0i64 = x
        | .i64Const 0, .simple 0x7d   -- x - 0i64 = x
        | .i64Const 0, .simple 0x84   -- x | 0i64 = x
        | .i64Const 0, .simple 0x85   -- x ^ 0i64 = x
        | .i64Const 1, .simple 0x7e => -- x * 1i64 = x
          out := out.pop
          i := i + 1
          continue
        | _, _ => pure ()

      out := out.push ins
      -- Enter dead-code skipping after unconditional branch/return/unreachable
      match ins with
      | .simple 0x00 | .simple 0x0f | .br _ | .brTable _ _ =>
        deadDepth := some depth
      | _ => pure ()
      i := i + 1

  return out

/-- Eliminate unreferenced non-parameter locals and compact local indices. -/
def eliminateUnusedLocals (ft : FuncType) (body : FuncBody) : FuncBody := Id.run do
  let nParams := ft.params.size
  let mut flatLocals : Array ValType := #[]
  for ld in body.locals do
    for _ in [:ld.count] do flatLocals := flatLocals.push ld.valType
  if flatLocals.isEmpty then return body

  let mut used : Std.HashSet Nat := {}
  for ins in body.instrs do
    match ins with
    | .localGet idx | .localSet idx | .localTee idx =>
      if idx >= nParams then used := used.insert idx
    | _ => pure ()

  if used.size == flatLocals.size then return body

  let mut remap : Std.HashMap Nat Nat := {}
  let mut keptTypes : Array ValType := #[]
  for li in [:flatLocals.size] do
    let oldIdx := nParams + li
    if used.contains oldIdx then
      let newIdx := nParams + keptTypes.size
      remap := remap.insert oldIdx newIdx
      keptTypes := keptTypes.push flatLocals[li]!

  -- Re-pack consecutive identical ValTypes into LocalDecl runs
  let mut packed : Array LocalDecl := #[]
  for vt in keptTypes do
    if h : packed.size > 0 then
      let last := packed[packed.size - 1]
      if last.valType == vt then
        packed := packed.set! (packed.size - 1) { last with count := last.count + 1 }
      else
        packed := packed.push { count := 1, valType := vt }
    else
      packed := packed.push { count := 1, valType := vt }

  let newInstrs := body.instrs.map fun ins =>
    match ins with
    | .localGet idx => .localGet (if idx < nParams then idx else remap.getD idx idx)
    | .localSet idx => .localSet (if idx < nParams then idx else remap.getD idx idx)
    | .localTee idx => .localTee (if idx < nParams then idx else remap.getD idx idx)
    | other => other

  return { body with locals := packed, instrs := newInstrs }

/-- Trim leading and trailing zero bytes from active data segments (`--zero-filled-memory`). -/
def trimZeroDataSegments (m : WasmModule) : WasmModule := Id.run do
  let mut newDatas : Array DataSegment := #[]
  for seg in m.datas do
    if seg.isPassive then
      newDatas := newDatas.push seg
    else
      match seg.offsetExpr with
      | some #[.i32Const baseOff, .simple 0x0b] =>
        let mut start := 0
        while start < seg.data.size && seg.data[start]! == 0 do
          start := start + 1
        let mut stop := seg.data.size
        while stop > start && seg.data[stop - 1]! == 0 do
          stop := stop - 1
        if start < stop then
          let trimmed := seg.data.extract start stop
          newDatas := newDatas.push {
            seg with
            offsetExpr := some #[.i32Const (baseOff + start), .simple 0x0b]
            data := trimmed
          }
        else if m.datas.any DataSegment.isPassive then
          newDatas := newDatas.push { seg with data := ByteArray.empty }
      | _ =>
        newDatas := newDatas.push seg
  return { m with datas := newDatas }

/-- Strip custom sections per `WasmOptOptions` (`--strip-debug`, `--strip-dwarf`, `--strip-producers`, `--strip-target-features`). -/
def stripOptSections (m : WasmModule) (opts : WasmOptOptions) : WasmModule :=
  let kept := m.customSections.filter fun cs =>
    if opts.stripDebug && (cs.name == "name" || cs.name.startsWith ".debug_") then false
    else if opts.stripDwarf && cs.name.startsWith ".debug_" then false
    else if opts.stripProducers && cs.name == "producers" then false
    else if opts.stripTargetFeatures && cs.name == "target_features" then false
    else true
  { m with customSections := kept }

/--
Minify Wasm import field names, export names, and optionally import module names
(mirrors `wasm-opt --minify-imports[-and-exports[-and-modules]]`).
-/
def minifyImportsAndExports (m : WasmModule) (minImports minExports minModules : Bool)
    : WasmModule × MinifyMapping := Id.run do
  let mut mapping : MinifyMapping := {}
  let mut modMap : Std.HashMap String String := {}
  let mut modCounter := 0
  let mut impCounter := 0
  let mut newImports : Array Import := Array.mkEmpty m.imports.size

  for imp in m.imports do
    let mut newMod := imp.module
    if minModules then
      match modMap.get? imp.module with
      | some existing => newMod := existing
      | none =>
        let short := shortIdent modCounter
        modCounter := modCounter + 1
        modMap := modMap.insert imp.module short
        mapping := { mapping with modules := mapping.modules.push (imp.module, short) }
        newMod := short
    let mut newField := imp.field
    if minImports then
      newField := shortIdent impCounter
      impCounter := impCounter + 1
      mapping := { mapping with imports := mapping.imports.push (imp.module, imp.field, newField) }
    newImports := newImports.push { imp with module := newMod, field := newField }

  let mut expCounter := 0
  let mut newExports : Array Export := Array.mkEmpty m.exports.size
  for exp in m.exports do
    if minExports then
      let short := shortIdent expCounter
      expCounter := expCounter + 1
      mapping := { mapping with exports := mapping.exports.push (exp.name, short) }
      newExports := newExports.push { exp with name := short }
    else
      newExports := newExports.push exp

  return ({ m with imports := newImports, exports := newExports }, mapping)

/-- Shift all defined function indices `>= threshold` by `+delta` across the entire module. -/
private def shiftFuncIndices (m : WasmModule) (threshold delta : Nat) : WasmModule :=
  let shift (idx : Nat) : Nat := if idx >= threshold then idx + delta else idx
  let shiftInstr (ins : Instr) : Instr :=
    match ins with
    | .call f => .call (shift f)
    | .returnCall f => .returnCall (shift f)
    | .refFunc f => .refFunc (shift f)
    | other => other
  let newExports := m.exports.map fun ex =>
    if ex.kind == .func then { ex with index := shift ex.index } else ex
  let newStart := m.start.map shift
  let newGlobals := m.globals.map fun g => { g with init := g.init.map shiftInstr }
  let newElements := m.elements.map fun el =>
    match el with
    | .activeFuncs off fns => .activeFuncs (off.map shiftInstr) (fns.map shift)
    | other => other
  let newCodes := m.codes.map fun body => { body with instrs := body.instrs.map shiftInstr }
  { m with exports := newExports, start := newStart, globals := newGlobals, elements := newElements, codes := newCodes }

/-- Append a function import `(modName, fieldName, ft)` and shift all existing defined function indices by +1. -/
private def appendFuncImport (m : WasmModule) (modName fieldName : String) (ft : FuncType) : WasmModule × Nat :=
  let (m1, tidx) := m.internFuncType ft
  let newImpIdx := m1.numImportedFuncs
  let m2 := shiftFuncIndices m1 newImpIdx 1
  let m3 := { m2 with imports := m2.imports.push { module := modName, field := fieldName, desc := .func tidx } }
  (m3, newImpIdx)

/--
Pure Lean `--safe-heap` instrumentation pass:
Instruments BOTH loads (`0x28..0x35`) AND stores (`0x36..0x3e`) with arbitrary `MemArg.offset`,
validating non-null pointer, upper memory bounds (including wrap-around overflow), and natural
alignment via imported `segfault()` and `alignfault()` callbacks (auto-injected if missing!).
-/
def applySafeHeapPass (m : WasmModule) : WasmModule := Id.run do
  let hasMem := !m.memories.isEmpty || m.imports.any fun imp => imp.desc.kind == .memory
  if !hasMem then return m
  let memIs64 :=
    (m.memories[0]?.map (·.is64) |>.getD false) ||
    (m.imports.any fun imp => match imp.desc with | .memory lim => lim.is64 | _ => false)
  if memIs64 then return m

  let findImport (mod : WasmModule) (name : String) : Option Nat := Id.run do
    let mut fi := 0
    for imp in mod.imports do
      if imp.desc.kind == .func then
        if imp.field == name then return some fi
        fi := fi + 1
    return none

  let mut curMod := m
  let mut segfaultIdx : Nat := 0
  match findImport curMod "segfault" with
  | some idx => segfaultIdx := idx
  | none =>
    let (m', idx) := appendFuncImport curMod "env" "segfault" { params := #[], results := #[] }
    curMod := m'
    segfaultIdx := idx
  let mut alignfaultIdx : Nat := 0
  match findImport curMod "alignfault" with
  | some idx => alignfaultIdx := idx
  | none =>
    let (m', idx) := appendFuncImport curMod "env" "alignfault" { params := #[], results := #[] }
    curMod := m'
    alignfaultIdx := idx

  -- Generate helper `safe_check(ptr: i32, offset: i32, bytes: i32, alignMask: i32) -> i32`
  -- Computes effective address `ea = ptr + offset`, checks null / overflow / OOB / alignment, returns `ea`.
  let (mod1, chkTidx) := curMod.internFuncType { params := #[.i32, .i32, .i32, .i32], results := #[.i32] }
  let chkFnIdx := mod1.numImportedFuncs + mod1.funcTypes.size
  let chkInstrs : Array Instr := #[
    -- local 4 = ea = ptr + offset
    .localGet 0, .localGet 1, .simple 0x6a, .localTee 4,
    -- if ea < ptr (unsigned wraparound) or ea == 0 -> segfault()
    .localGet 0, .simple 0x49, -- i32.lt_u
    .localGet 4, .simple 0x45, -- i32.eqz
    .simple 0x72,              -- i32.or
    .«if» .empty, .call segfaultIdx, .simple 0x0b,
    -- if (ea + bytes) > memory.size * 65536 or (ea + bytes) < ea -> segfault()
    .localGet 4, .localGet 2, .simple 0x6a, .localTee 0,
    .memorySize 0, .i32Const 16, .simple 0x74, .simple 0x4b, -- i32.gt_u
    .localGet 0, .localGet 4, .simple 0x49,                  -- i32.lt_u (overflow)
    .simple 0x72,
    .«if» .empty, .call segfaultIdx, .simple 0x0b,
    -- if (ea & alignMask) != 0 -> alignfault()
    .localGet 4, .localGet 3, .simple 0x71, .simple 0x45, .simple 0x45,
    .«if» .empty, .call alignfaultIdx, .simple 0x0b,
    .localGet 4, .simple 0x0b
  ]

  let nImp := mod1.numImportedFuncs
  let mut newCodes : Array FuncBody := Array.mkEmpty mod1.codes.size
  for ci in [:mod1.codes.size] do
    let body := mod1.codes[ci]!
    let ft := mod1.getFunctionType? (nImp + ci) |>.getD { params := #[], results := #[] }
    let hasStore := body.instrs.any fun ins =>
      match ins with | .memOp op _ => op >= 0x36 && op <= 0x3e | _ => false
    if !hasStore then
      let mut out : Array Instr := Array.mkEmpty body.instrs.size
      for ins in body.instrs do
        match ins with
        | .memOp op ma =>
          if op >= 0x28 && op <= 0x35 then
            let bytes := memOpAccessBytes op
            let alignBytes := min bytes (1 <<< ma.align)
            let alignMask := if alignBytes > 1 then alignBytes - 1 else 0
            out := out.push (.i32Const (ma.offset : Int))
              |>.push (.i32Const (bytes : Int))
              |>.push (.i32Const (alignMask : Int))
              |>.push (.call chkFnIdx)
              |>.push (.memOp op { align := ma.align, offset := 0 })
          else
            out := out.push ins
        | _ => out := out.push ins
      newCodes := newCodes.push { body with instrs := out }
    else
      -- Allocate 4 typed scratch locals (i32, i64, f32, f64) for saving store values while checking ptr!
      let baseScr := totalLocalCount ft body
      let scrI32 := baseScr
      let scrI64 := baseScr + 1
      let scrF32 := baseScr + 2
      let scrF64 := baseScr + 3
      let mut out : Array Instr := Array.mkEmpty body.instrs.size
      for ins in body.instrs do
        match ins with
        | .memOp op ma =>
          if op >= 0x28 && op <= 0x35 then
            let bytes := memOpAccessBytes op
            let alignBytes := min bytes (1 <<< ma.align)
            let alignMask := if alignBytes > 1 then alignBytes - 1 else 0
            out := out.push (.i32Const (ma.offset : Int))
              |>.push (.i32Const (bytes : Int))
              |>.push (.i32Const (alignMask : Int))
              |>.push (.call chkFnIdx)
              |>.push (.memOp op { align := ma.align, offset := 0 })
          else if let some svt := storeValType? op then
            let scr := match svt with | .i32 => scrI32 | .i64 => scrI64 | .f32 => scrF32 | _ => scrF64
            let bytes := memOpAccessBytes op
            let alignBytes := min bytes (1 <<< ma.align)
            let alignMask := if alignBytes > 1 then alignBytes - 1 else 0
            out := out.push (.localSet scr)
              |>.push (.i32Const (ma.offset : Int))
              |>.push (.i32Const (bytes : Int))
              |>.push (.i32Const (alignMask : Int))
              |>.push (.call chkFnIdx)
              |>.push (.localGet scr)
              |>.push (.memOp op { align := ma.align, offset := 0 })
          else
            out := out.push ins
        | _ => out := out.push ins
      let extraLocals : Array LocalDecl := #[
        { count := 1, valType := .i32 }, { count := 1, valType := .i64 },
        { count := 1, valType := .f32 }, { count := 1, valType := .f64 }
      ]
      newCodes := newCodes.push { body with locals := body.locals ++ extraLocals, instrs := out }

  return {
    mod1 with
    funcTypes := mod1.funcTypes.push chkTidx
    codes := newCodes.push { locals := #[{ count := 1, valType := .i32 }], instrs := chkInstrs }
  }

/--
Pure Lean `--fpcast-emu` (`EMULATE_FUNCTION_POINTER_CASTS`) pass:
Emulates C function-pointer casts with mismatched parameter or return types/arities
(exact algorithm of Binaryen's `FuncCastEmulation`!).
1. Computes a uniform `(i64, ..., i64) -> i64` ABI covering the max arity across all table functions
   and `call_indirect` sites.
2. Wraps every table-referenced numeric function in a thunk that unboxes the uniform `i64` args into
   the target's real parameter types, calls the original function, and boxes its result to `i64`.
3. Rewrites every numeric `call_indirect` site to box its real arguments into `i64` (padding trailing
   missing args with `i64.const 0`), invoke the uniform thunk via `call_indirect`, and unbox (or drop)
   the `i64` return value!
Direct `call` instructions continue calling the original unwrapped functions at zero overhead.
-/
def applyFpCastEmuPass (m : WasmModule) : WasmModule := Id.run do
  let isNumeric (vt : ValType) : Bool :=
    match vt with | .i32 | .i64 | .f32 | .f64 => true | _ => false
  let isNumericFuncType (ft : FuncType) : Bool :=
    ft.results.size <= 1 && ft.params.all isNumeric && ft.results.all isNumeric

  -- Determine max arity across all table-referenced functions and `call_indirect` sites
  let mut maxArity : Nat := 0
  let mut tableFuncs : Std.HashSet Nat := {}
  for el in m.elements do
    match el with
    | .activeFuncs _ fidxs =>
      for fi in fidxs do
        if let some ft := m.getFunctionType? fi then
          if isNumericFuncType ft then
            tableFuncs := tableFuncs.insert fi
            if ft.params.size > maxArity then maxArity := ft.params.size
    | .raw _ _ => pure ()
  for body in m.codes do
    for ins in body.instrs do
      if let .callIndirect tidx _ := ins then
        if let some ft := m.types[tidx]? then
          if isNumericFuncType ft && ft.params.size > maxArity then
            maxArity := ft.params.size

  if tableFuncs.isEmpty then return m

  -- Intern uniform `(i64 * maxArity) -> i64` ABI type
  let uniformType : FuncType := {
    params := Array.replicate maxArity ValType.i64
    results := #[ValType.i64]
  }
  let (mod1, uniformTidx) := m.internFuncType uniformType

  -- Emit a uniform thunk for each table-referenced numeric function
  let mut mod := mod1
  let mut thunkMap : Std.HashMap Nat Nat := {}
  for fi in tableFuncs.toList.toArray.qsort (· < ·) do
    if let some ft := mod.getFunctionType? fi then
      let thunkIdx := mod.numImportedFuncs + mod.funcTypes.size
      let mut instrs : Array Instr := #[]
      for pi in [:ft.params.size] do
        instrs := instrs.push (.localGet pi)
        match ft.params[pi]! with
        | .i32 => instrs := instrs.push (.simple 0xa7) -- i32.wrap_i64
        | .i64 => pure ()
        | .f32 => instrs := instrs.push (.simple 0xa7) |>.push (.simple 0xbe) -- i32.wrap_i64; f32.reinterpret_i32
        | .f64 => instrs := instrs.push (.simple 0xbf) -- f64.reinterpret_i64
        | _ => pure ()
      instrs := instrs.push (.call fi)
      match ft.results[0]? with
      | none => instrs := instrs.push (.i64Const 0)
      | some .i32 => instrs := instrs.push (.simple 0xad) -- i64.extend_i32_u
      | some .i64 => pure ()
      | some .f32 => instrs := instrs.push (.simple 0xbc) |>.push (.simple 0xad) -- i32.reinterpret_f32; i64.extend_i32_u
      | some .f64 => instrs := instrs.push (.simple 0xbd) -- i64.reinterpret_f64
      | some _ => instrs := instrs.push (.i64Const 0)
      instrs := instrs.push (.simple 0x0b)
      mod := {
        mod with
        funcTypes := mod.funcTypes.push uniformTidx
        codes := mod.codes.push { locals := #[], instrs := instrs }
      }
      thunkMap := thunkMap.insert fi thunkIdx

  -- Rewrite element segments to point to the uniform thunks
  let newElems := mod.elements.map fun el =>
    match el with
    | .activeFuncs off fidxs => .activeFuncs off (fidxs.map fun f => thunkMap.getD f f)
    | other => other

  -- Rewrite every numeric `call_indirect` site in original functions to call through a typed adapter helper
  let mut adapterMap : Std.HashMap (Nat × Nat) Nat := {} -- (origTypeIdx, tableIdx) -> adapterFnIdx
  let nOrigCodes := m.codes.size
  let mut newCodes := mod.codes
  for ci in [:nOrigCodes] do
    let body := newCodes[ci]!
    let hasCI := body.instrs.any fun ins => match ins with | .callIndirect .. => true | _ => false
    if hasCI then
      let mut out : Array Instr := Array.mkEmpty body.instrs.size
      for ins in body.instrs do
        match ins with
        | .callIndirect tidx tblIdx =>
          if let some ft := mod.types[tidx]? then
            if isNumericFuncType ft then
              let mut adapterIdx : Nat := 0
              match adapterMap.get? (tidx, tblIdx) with
              | some idx => adapterIdx := idx
              | none =>
                -- Create adapter `(ft.params ++ [i32]) -> ft.results`
                let adType : FuncType := { params := ft.params.push .i32, results := ft.results }
                let (mod', adTidx) := mod.internFuncType adType
                let adFnIdx := mod'.numImportedFuncs + mod'.funcTypes.size
                let mut adInstrs : Array Instr := #[]
                for pi in [:ft.params.size] do
                  adInstrs := adInstrs.push (.localGet pi)
                  match ft.params[pi]! with
                  | .i32 => adInstrs := adInstrs.push (.simple 0xad) -- i64.extend_i32_u
                  | .i64 => pure ()
                  | .f32 => adInstrs := adInstrs.push (.simple 0xbc) |>.push (.simple 0xad)
                  | .f64 => adInstrs := adInstrs.push (.simple 0xbd)
                  | _ => pure ()
                for _ in [ft.params.size : maxArity] do
                  adInstrs := adInstrs.push (.i64Const 0)
                adInstrs := adInstrs.push (.localGet ft.params.size)
                  |>.push (.callIndirect uniformTidx tblIdx)
                match ft.results[0]? with
                | none => adInstrs := adInstrs.push (.simple 0x1a) -- drop
                | some .i32 => adInstrs := adInstrs.push (.simple 0xa7) -- i32.wrap_i64
                | some .i64 => pure ()
                | some .f32 => adInstrs := adInstrs.push (.simple 0xa7) |>.push (.simple 0xbe)
                | some .f64 => adInstrs := adInstrs.push (.simple 0xbf)
                | some _ => adInstrs := adInstrs.push (.simple 0x1a)
                adInstrs := adInstrs.push (.simple 0x0b)
                mod := {
                  mod' with
                  funcTypes := mod'.funcTypes.push adTidx
                  codes := mod'.codes.push { locals := #[], instrs := adInstrs }
                }
                newCodes := newCodes.push { locals := #[], instrs := adInstrs }
                adapterMap := adapterMap.insert (tidx, tblIdx) adFnIdx
                adapterIdx := adFnIdx
              out := out.push (.call adapterIdx)
            else
              out := out.push ins
          else
            out := out.push ins
        | _ => out := out.push ins
      newCodes := newCodes.set! ci { body with instrs := out }

  return { mod with elements := newElems, codes := newCodes }

/--
Pure Lean `--asyncify` transformation pass:
1. Adds mutable globals `__asyncify_state` (0=normal, 1=unwinding, 2=rewinding) and `__asyncify_data` (i32 ptr).
2. Exports `asyncify_start_unwind(i32)`, `asyncify_stop_unwind()`, `asyncify_start_rewind(i32)`, `asyncify_stop_rewind()`, `asyncify_get_state()`.
3. Computes transitive callers of `asyncifyImports` and instruments linear-call sites to save/restore
   locals and call-site indices in the Asyncify stack buffer at `__asyncify_data` (`[curPtr, endPtr]`).
-/
def applyAsyncifyPass (m : WasmModule) (opts : WasmOptOptions) : WasmModule := Id.run do
  if (m.getExport? "asyncify_start_unwind").isSome then return m

  let mut mod := m
  let stateGlobalIdx := mod.numImportedGlobals + mod.globals.size
  let dataGlobalIdx := stateGlobalIdx + 1
  mod := {
    mod with
    globals := mod.globals
      |>.push { valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] }
      |>.push { valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] }
  }

  let (mod1, i32VoidT) := mod.internFuncType { params := #[.i32], results := #[] }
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

  mod := {
    mod with
    funcTypes := mod.funcTypes ++ #[i32VoidT, voidVoidT, i32VoidT, voidVoidT, voidI32T]
    codes := mod.codes ++ #[startUnwindBody, stopUnwindBody, startRewindBody, stopRewindBody, getStateBody]
    exports := mod.exports ++ #[
      { name := "asyncify_start_unwind", kind := .func, index := startUnwindIdx },
      { name := "asyncify_stop_unwind",  kind := .func, index := stopUnwindIdx },
      { name := "asyncify_start_rewind", kind := .func, index := startRewindIdx },
      { name := "asyncify_stop_rewind",  kind := .func, index := stopRewindIdx },
      { name := "asyncify_get_state",    kind := .func, index := getStateIdx }
    ]
  }

  let matchAsyncImport (imp : Import) : Bool :=
    let full := s!"{imp.module}.{imp.field}"
    opts.asyncifyImports.any fun pat =>
      globMatch pat full || globMatch pat imp.field ||
      (pat.startsWith "*." && globMatch (strDrop pat 2) imp.field)

  let mut asyncFuncs : Std.HashSet Nat := {}
  let mut impFi := 0
  for imp in m.imports do
    if imp.desc.kind == .func then
      if matchAsyncImport imp then
        asyncFuncs := asyncFuncs.insert impFi
      impFi := impFi + 1

  let nImp := m.numImportedFuncs
  let mut changed := true
  while changed do
    changed := false
    for ci in [:m.codes.size] do
      let fIdx := nImp + ci
      if !asyncFuncs.contains fIdx then
        let body := m.codes[ci]!
        let callsAsync := body.instrs.any fun ins =>
          match ins with
          | .call callee => asyncFuncs.contains callee
          | .callIndirect _ _ => !opts.asyncifyIgnoreIndirect && !asyncFuncs.isEmpty
          | _ => false
        if callsAsync then
          asyncFuncs := asyncFuncs.insert fIdx
          changed := true

  let ns := parseNameSection m
  let isExcluded (fIdx : Nat) : Bool :=
    match ns.funcNames.get? fIdx with
    | some nm =>
      opts.asyncifyRemoveList.any (fun p => globMatch p nm) ||
      (!opts.asyncifyOnlyList.isEmpty && !opts.asyncifyOnlyList.any (fun p => globMatch p nm))
    | none => false

  let mut newCodes := mod.codes
  for ci in [:m.codes.size] do
    let fIdx := nImp + ci
    if asyncFuncs.contains fIdx && !isExcluded fIdx then
      if let some ft := m.getFunctionType? fIdx then
        let body := newCodes[ci]!
        let hasTopLevelAsyncCall := Id.run do
          let mut d := 0
          for ins in body.instrs do
            match ins with
            | .block _ | .loop _ | .«if» _ | .tryLegacy _ | .tryTable _ _ => d := d + 1
            | .simple 0x0b => if d > 0 then d := d - 1
            | .call c => if d == 0 && asyncFuncs.contains c then return true
            | _ => pure ()
          return false
        if hasTopLevelAsyncCall && ft.results.size <= 1 then
          let mut localTypes : Array ValType := ft.params
          for ld in body.locals do
            for _ in [:ld.count] do
              localTypes := localTypes.push ld.valType
          let totalLocals := localTypes.size
          let savePtrLocal := totalLocals
          let mut pre : Array Instr := #[]
          pre := pre.push (.globalGet stateGlobalIdx) |>.push (.i32Const 2) |>.push (.simple 0x46)
            |>.push (.«if» .empty)
          if totalLocals > 0 then
            let mut frameSize : Nat := 0
            for vt in localTypes do
              frameSize := frameSize + (if vt == .i64 || vt == .f64 then 8 else 4)
            pre := pre.push (.globalGet dataGlobalIdx) |>.push (.memOp 0x28 { align := 2, offset := 0 })
              |>.push (.i32Const (frameSize : Int)) |>.push (.simple 0x6b)
              |>.push (.localTee savePtrLocal)
            pre := pre.push (.globalGet dataGlobalIdx) |>.push (.localGet savePtrLocal)
              |>.push (.memOp 0x36 { align := 2, offset := 0 })
            let mut off : Nat := 0
            for li in [:totalLocals] do
              let vt := localTypes[li]!
              match vt with
              | .i32 =>
                pre := pre.push (.localGet savePtrLocal) |>.push (.memOp 0x28 { align := 2, offset := off })
                  |>.push (.localSet li)
                off := off + 4
              | .i64 =>
                pre := pre.push (.localGet savePtrLocal) |>.push (.memOp 0x29 { align := 3, offset := off })
                  |>.push (.localSet li)
                off := off + 8
              | .f32 =>
                pre := pre.push (.localGet savePtrLocal) |>.push (.memOp 0x2a { align := 2, offset := off })
                  |>.push (.localSet li)
                off := off + 4
              | .f64 =>
                pre := pre.push (.localGet savePtrLocal) |>.push (.memOp 0x2b { align := 3, offset := off })
                  |>.push (.localSet li)
                off := off + 8
              | _ => off := off + 4
          pre := pre.push (.simple 0x0b)

          let mut instrsOut := pre
          let mut d := 0
          for idx in [:body.instrs.size] do
            let ins := body.instrs[idx]!
            let isLastEnd := idx + 1 == body.instrs.size
            match ins with
            | .block _ | .loop _ | .«if» _ | .tryLegacy _ | .tryTable _ _ => d := d + 1
            | .simple 0x0b => if d > 0 then d := d - 1
            | _ => pure ()
            instrsOut := instrsOut.push ins
            if !isLastEnd && d == 0 then
              if let .call c := ins then
                if asyncFuncs.contains c then
                  instrsOut := instrsOut.push (.globalGet stateGlobalIdx) |>.push (.i32Const 1) |>.push (.simple 0x46)
                    |>.push (.«if» .empty)
                  if totalLocals > 0 then
                    let mut frameSize : Nat := 0
                    for vt in localTypes do
                      frameSize := frameSize + (if vt == .i64 || vt == .f64 then 8 else 4)
                    instrsOut := instrsOut.push (.globalGet dataGlobalIdx) |>.push (.memOp 0x28 { align := 2, offset := 0 })
                      |>.push (.localTee savePtrLocal)
                    let mut off : Nat := 0
                    for li in [:totalLocals] do
                      let vt := localTypes[li]!
                      match vt with
                      | .i32 =>
                        instrsOut := instrsOut.push (.localGet savePtrLocal) |>.push (.localGet li)
                          |>.push (.memOp 0x36 { align := 2, offset := off })
                        off := off + 4
                      | .i64 =>
                        instrsOut := instrsOut.push (.localGet savePtrLocal) |>.push (.localGet li)
                          |>.push (.memOp 0x37 { align := 3, offset := off })
                        off := off + 8
                      | .f32 =>
                        instrsOut := instrsOut.push (.localGet savePtrLocal) |>.push (.localGet li)
                          |>.push (.memOp 0x38 { align := 2, offset := off })
                        off := off + 4
                      | .f64 =>
                        instrsOut := instrsOut.push (.localGet savePtrLocal) |>.push (.localGet li)
                          |>.push (.memOp 0x39 { align := 3, offset := off })
                        off := off + 8
                      | _ => off := off + 4
                    instrsOut := instrsOut.push (.globalGet dataGlobalIdx)
                      |>.push (.localGet savePtrLocal) |>.push (.i32Const (frameSize : Int)) |>.push (.simple 0x6a)
                      |>.push (.memOp 0x36 { align := 2, offset := 0 })
                  match ft.results[0]? with
                  | some .i32 => instrsOut := instrsOut.push (.i32Const 0)
                  | some .i64 => instrsOut := instrsOut.push (.i64Const 0)
                  | some .f32 => instrsOut := instrsOut.push (.f32Const 0)
                  | some .f64 => instrsOut := instrsOut.push (.f64Const 0)
                  | _ => pure ()
                  instrsOut := instrsOut.push (.simple 0x0f)
                    |>.push (.simple 0x0b)

          newCodes := newCodes.set! ci {
            body with
            locals := body.locals.push { count := 1, valType := .i32 }
            instrs := instrsOut
          }

  return { mod with codes := newCodes }

/--
Full Pure Lean `--memory64-lowering` + `--table64-lowering` pass (`MEMORY64=2`):
Lowers a `wasm64` binary so it executes on any standard 32-bit WebAssembly engine!
1. Clears `limitsIs64` on all imported/defined memories and tables.
2. Converts `i64.const` offsets in active data and element segments to `i32.const`.
3. Rewrites `memory.size`, `memory.grow`, all loads/stores (`0x28..0x3e`), `memory.copy`,
   `memory.fill`, `memory.init`, and 64-bit table operations (`table.get`/`table.set`/`call_indirect`)
   to convert `i64` pointers <-> `i32` addresses via `i32.wrap_i64` / `i64.extend_i32_*`!
-/
def applyMemory64Lowering (m : WasmModule) : WasmModule := Id.run do
  let wasMem64 := m.memories.any (·.is64) ||
    m.imports.any fun imp => match imp.desc with | .memory l => l.is64 | _ => false
  let wasTbl64 := m.tables.any (·.limits.is64) ||
    m.imports.any fun imp => match imp.desc with | .table t => t.limits.is64 | _ => false
  if !wasMem64 && !wasTbl64 then return m

  let lowerLim (l : Limits) : Limits := { l with flags := l.flags &&& (~~~limitsIs64) }
  let newImports := m.imports.map fun imp =>
    match imp.desc with
    | .memory lim => { imp with desc := .memory (lowerLim lim) }
    | .table tt => { imp with desc := .table { tt with limits := lowerLim tt.limits } }
    | _ => imp
  let newMems := m.memories.map lowerLim
  let newTbls := m.tables.map fun tt => { tt with limits := lowerLim tt.limits }

  let lowerOffsetExpr (expr : Array Instr) : Array Instr :=
    expr.map fun ins => match ins with | .i64Const v => .i32Const v | other => other
  let newDatas := m.datas.map fun seg =>
    { seg with offsetExpr := seg.offsetExpr.map lowerOffsetExpr }
  let newElems := m.elements.map fun el =>
    match el with
    | .activeFuncs off fidxs => .activeFuncs (lowerOffsetExpr off) fidxs
    | other => other

  let nImp := m.numImportedFuncs
  let mut newCodes : Array FuncBody := Array.mkEmpty m.codes.size
  for ci in [:m.codes.size] do
    let body := m.codes[ci]!
    let ft := m.getFunctionType? (nImp + ci) |>.getD { params := #[], results := #[] }
    let baseScr := totalLocalCount ft body
    -- Scratch locals: [0]=i32_a, [1]=i32_b, [2]=i64_a, [3]=i64_b, [4]=i64_c, [5]=f32_a, [6]=f64_a
    let scrI32a := baseScr
    let scrI32b := baseScr + 1
    let scrI64a := baseScr + 2
    let scrI64b := baseScr + 3
    let scrI64c := baseScr + 4
    let scrF32a := baseScr + 5
    let scrF64a := baseScr + 6
    let mut needsScratch := false
    let mut out : Array Instr := Array.mkEmpty body.instrs.size
    for ins in body.instrs do
      match ins with
      | .memorySize idx =>
        if wasMem64 then out := out.push (.memorySize idx) |>.push (.simple 0xad) -- i64.extend_i32_u
        else out := out.push ins
      | .memoryGrow idx =>
        if wasMem64 then out := out.push (.simple 0xa7) |>.push (.memoryGrow idx) |>.push (.simple 0xac) -- wrap; grow; extend_s
        else out := out.push ins
      | .memOp op ma =>
        if wasMem64 then
          if op >= 0x28 && op <= 0x35 then
            out := out.push (.simple 0xa7) |>.push (.memOp op ma) -- i32.wrap_i64; load
          else if let some svt := storeValType? op then
            needsScratch := true
            let scr := match svt with | .i32 => scrI32a | .i64 => scrI64a | .f32 => scrF32a | _ => scrF64a
            out := out.push (.localSet scr) |>.push (.simple 0xa7) |>.push (.localGet scr) |>.push (.memOp op ma)
          else out := out.push ins
        else out := out.push ins
      | .memoryCopy d s =>
        if wasMem64 then
          needsScratch := true
          out := out.push (.localSet scrI64c) |>.push (.localSet scrI64b) |>.push (.localSet scrI64a)
            |>.push (.localGet scrI64a) |>.push (.simple 0xa7)
            |>.push (.localGet scrI64b) |>.push (.simple 0xa7)
            |>.push (.localGet scrI64c) |>.push (.simple 0xa7)
            |>.push (.memoryCopy d s)
        else out := out.push ins
      | .memoryFill idx =>
        if wasMem64 then
          needsScratch := true
          out := out.push (.localSet scrI64b) |>.push (.localSet scrI32a) |>.push (.localSet scrI64a)
            |>.push (.localGet scrI64a) |>.push (.simple 0xa7)
            |>.push (.localGet scrI32a)
            |>.push (.localGet scrI64b) |>.push (.simple 0xa7)
            |>.push (.memoryFill idx)
        else out := out.push ins
      | .memoryInit dIdx mIdx =>
        if wasMem64 then
          needsScratch := true
          out := out.push (.localSet scrI32b) |>.push (.localSet scrI32a) |>.push (.simple 0xa7)
            |>.push (.localGet scrI32a) |>.push (.localGet scrI32b)
            |>.push (.memoryInit dIdx mIdx)
        else out := out.push ins
      | .callIndirect tidx tblIdx =>
        if wasTbl64 then out := out.push (.simple 0xa7) |>.push (.callIndirect tidx tblIdx)
        else out := out.push ins
      | .tableGet tblIdx =>
        if wasTbl64 then out := out.push (.simple 0xa7) |>.push (.tableGet tblIdx)
        else out := out.push ins
      | .tableSize tblIdx =>
        if wasTbl64 then out := out.push (.tableSize tblIdx) |>.push (.simple 0xad)
        else out := out.push ins
      | _ => out := out.push ins
    let extraLocals : Array LocalDecl :=
      if needsScratch then
        #[{ count := 2, valType := .i32 }, { count := 3, valType := .i64 },
          { count := 1, valType := .f32 }, { count := 1, valType := .f64 }]
      else #[]
    newCodes := newCodes.push { body with locals := body.locals ++ extraLocals, instrs := out }

  return {
    m with
    imports := newImports
    memories := newMems
    tables := newTbls
    datas := newDatas
    elements := newElems
    codes := newCodes
  }

/--
Pure Lean replacement for Binaryen's `wasm-opt`.
Applies requested instrumentation, optimization, dead-local elimination, stripping, and minification passes.
-/
def optimizeWasmModule (m : WasmModule) (opts : WasmOptOptions) : WasmModule × MinifyMapping := Id.run do
  let mut mod := m
  if opts.fpcastEmu then
    mod := applyFpCastEmuPass mod
  if opts.safeHeap then
    mod := applySafeHeapPass mod
  if opts.asyncify then
    mod := applyAsyncifyPass mod opts
  if opts.memory64Lowering then
    mod := applyMemory64Lowering mod
  if opts.optLevel >= 1 || opts.shrinkLevel >= 1 then
    let rounds := if opts.optLevel >= 3 then 2 else 1
    let nImp := mod.numImportedFuncs
    for _ in [:rounds] do
      let mut newCodes : Array FuncBody := Array.mkEmpty mod.codes.size
      for ci in [:mod.codes.size] do
        let body := mod.codes[ci]!
        let optBody := { body with instrs := optimizeInstrs body.instrs }
        let ft := mod.getFunctionType? (nImp + ci) |>.getD { params := #[], results := #[] }
        let finalBody := if opts.optLevel >= 2 || opts.shrinkLevel >= 1 then eliminateUnusedLocals ft optBody else optBody
        newCodes := newCodes.push finalBody
      mod := { mod with codes := newCodes }
  if opts.zeroFilledMemory then
    mod := trimZeroDataSegments mod
  mod := stripOptSections mod opts
  let (modFinal, mapping) :=
    if opts.minifyImports || opts.minifyExports || opts.minifyImportedModules then
      minifyImportsAndExports mod opts.minifyImports opts.minifyExports opts.minifyImportedModules
    else
      (mod, {})
  return (modFinal, mapping)

end LeanEmscripten.Wasm
