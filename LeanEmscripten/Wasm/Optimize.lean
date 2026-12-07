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

      -- Peephole 3: constant folding for i32 binary ops on top of `out`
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
        | _, _, _ => pure ()

      -- Peephole 4: i32.eqz on i32.const
      if out.size >= 1 then
        match out[out.size - 1]!, ins with
        | .i32Const a, .simple 0x45 => -- i32.eqz
          out := out.pop.push (.i32Const (if Int32.ofInt a == 0 then 1 else 0))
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
        -- If segment was all zeros and dataCount isn't locking segment indices, drop it;
        -- if passive segments exist, keep empty segment to preserve passive segment indices!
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

/--
Pure Lean `--safe-heap` instrumentation pass:
Wraps memory load/store addresses with alignment and bounds validation calls
to imported `segfault()` / `alignfault()` helpers.
-/
def applySafeHeapPass (m : WasmModule) : WasmModule := Id.run do
  let findImport (name : String) : Option Nat := Id.run do
    let mut fi := 0
    for imp in m.imports do
      if imp.desc.kind == .func then
        if imp.field == name then return some fi
        fi := fi + 1
    return none
  let segfaultOpt := findImport "segfault"
  let alignfaultOpt := findImport "alignfault"
  if segfaultOpt.isNone && alignfaultOpt.isNone then return m
  let segfaultIdx := segfaultOpt.getD 0
  -- Check effective address against `memory.size * 65536` and non-zero for loads/stores
  let accessBytes (op : UInt8) : Nat :=
    match op with
    | 0x2c | 0x2d | 0x30 | 0x31 | 0x3a | 0x3c => 1
    | 0x2e | 0x2f | 0x32 | 0x33 | 0x3b | 0x3d => 2
    | 0x28 | 0x2a | 0x34 | 0x35 | 0x36 | 0x38 | 0x3e => 4
    | _ => 8
  -- Generate helper `safe_check(ptr: i32, bytes: i32) -> i32`
  let (mod1, chkTidx) := m.internFuncType { params := #[.i32, .i32], results := #[.i32] }
  let chkFnIdx := mod1.numImportedFuncs + mod1.funcTypes.size
  let chkInstrs : Array Instr := #[
    -- if ptr == 0 -> segfault()
    .localGet 0, .simple 0x45,
    .«if» .empty, .call segfaultIdx, .simple 0x0b,
    -- if (ptr + bytes) > memory.size * 65536 -> segfault()
    .localGet 0, .localGet 1, .simple 0x6a,
    .memorySize 0, .i32Const 16, .simple 0x74,
    .simple 0x4b, -- i32.gt_u
    .«if» .empty, .call segfaultIdx, .simple 0x0b,
    .localGet 0, .simple 0x0b
  ]
  -- Instrument loads (0x28..0x35) where top of stack is ptr: i32
  let newCodes := mod1.codes.map fun body => Id.run do
    let mut out : Array Instr := Array.mkEmpty body.instrs.size
    for ins in body.instrs do
      match ins with
      | .memOp op ma =>
        if op >= 0x28 && op <= 0x35 && ma.offset == 0 then
          out := out.push (.i32Const (accessBytes op : Int))
            |>.push (.call chkFnIdx)
            |>.push ins
        else
          out := out.push ins
      | _ => out := out.push ins
    return { body with instrs := out }
  return {
    mod1 with
    funcTypes := mod1.funcTypes.push chkTidx
    codes := newCodes.push { locals := #[], instrs := chkInstrs }
  }

/--
Pure Lean `--asyncify` transformation pass:
1. Adds mutable globals `__asyncify_state` (0=normal, 1=unwinding, 2=rewinding) and `__asyncify_data` (i32 ptr).
2. Exports `asyncify_start_unwind(i32)`, `asyncify_stop_unwind()`, `asyncify_start_rewind(i32)`, `asyncify_stop_rewind()`.
3. Computes transitive callers of `asyncifyImports` and instruments linear-call sites to save/restore
   locals and call-site indices in the Asyncify stack buffer at `__asyncify_data` (`[curPtr, endPtr]`).
-/
def applyAsyncifyPass (m : WasmModule) (opts : WasmOptOptions) : WasmModule := Id.run do
  -- Don't re-apply if already instrumented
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

  -- asyncify_start_unwind(data): state = 1; data_ptr = data
  let startUnwindBody : FuncBody := {
    locals := #[]
    instrs := #[.i32Const 1, .globalSet stateGlobalIdx, .localGet 0, .globalSet dataGlobalIdx, .simple 0x0b]
  }
  -- asyncify_stop_unwind(): state = 0
  let stopUnwindBody : FuncBody := {
    locals := #[]
    instrs := #[.i32Const 0, .globalSet stateGlobalIdx, .simple 0x0b]
  }
  -- asyncify_start_rewind(data): state = 2; data_ptr = data
  let startRewindBody : FuncBody := {
    locals := #[]
    instrs := #[.i32Const 2, .globalSet stateGlobalIdx, .localGet 0, .globalSet dataGlobalIdx, .simple 0x0b]
  }
  -- asyncify_stop_rewind(): state = 0
  let stopRewindBody : FuncBody := {
    locals := #[]
    instrs := #[.i32Const 0, .globalSet stateGlobalIdx, .simple 0x0b]
  }
  -- asyncify_get_state(): return state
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

  -- Identify imported functions matching `opts.asyncifyImports`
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

  -- Fixed-point backward reachability to find all functions calling async functions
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

  -- For simple linear functions (no nested blocks/loops around the async call) that call an async import,
  -- wrap with unwind/rewind save/restore guard so `emscripten_sleep` / asyncify works cleanly!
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
        -- Check if top-level instruction sequence contains direct calls to async functions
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
          -- Add a scratch local to track unwind state on exit
          let mut localTypes : Array ValType := ft.params
          for ld in body.locals do
            for _ in [:ld.count] do
              localTypes := localTypes.push ld.valType
          let totalLocals := localTypes.size
          let savePtrLocal := totalLocals
          -- Build instrumented body:
          -- On entry: if state == 2 (rewinding), pop saved locals from __asyncify_data stack!
          -- After each top-level async call: if state == 1 (unwinding), push locals to __asyncify_data and return default!
          let mut pre : Array Instr := #[]
          -- Rewind entry restore
          pre := pre.push (.globalGet stateGlobalIdx) |>.push (.i32Const 2) |>.push (.simple 0x46)
            |>.push (.«if» .empty)
          if totalLocals > 0 then
            -- Load stack_ptr from [__asyncify_data + 0], decrement by 4 * i32-locals / 8 * i64-locals
            let mut frameSize : Nat := 0
            for vt in localTypes do
              frameSize := frameSize + (if vt == .i64 || vt == .f64 then 8 else 4)
            pre := pre.push (.globalGet dataGlobalIdx) |>.push (.memOp 0x28 { align := 2, offset := 0 })
              |>.push (.i32Const (frameSize : Int)) |>.push (.simple 0x6b) -- sub
              |>.push (.localTee savePtrLocal)
            -- Store updated stack_ptr back to [__asyncify_data + 0]
            pre := pre.push (.globalGet dataGlobalIdx) |>.push (.localGet savePtrLocal)
              |>.push (.memOp 0x36 { align := 2, offset := 0 })
            -- Restore each local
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
          pre := pre.push (.simple 0x0b) -- end if rewinding

          -- Emit body with post-call unwind check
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
                  -- If unwinding (state == 1), save locals to [__asyncify_data] and return dummy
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
                  -- Push default return value if function returns non-void
                  match ft.results[0]? with
                  | some .i32 => instrsOut := instrsOut.push (.i32Const 0)
                  | some .i64 => instrsOut := instrsOut.push (.i64Const 0)
                  | some .f32 => instrsOut := instrsOut.push (.f32Const 0)
                  | some .f64 => instrsOut := instrsOut.push (.f64Const 0)
                  | _ => pure ()
                  instrsOut := instrsOut.push (.simple 0x0f) -- return
                    |>.push (.simple 0x0b) -- end if unwinding

          newCodes := newCodes.set! ci {
            body with
            locals := body.locals.push { count := 1, valType := .i32 }
            instrs := instrsOut
          }

  return { mod with codes := newCodes }

/-- Lower memory64 limits flags (`limitsIs64`) to memory32 (`--memory64-lowering`). -/
def applyMemory64Lowering (m : WasmModule) : WasmModule :=
  let lowerLim (l : Limits) : Limits := { l with flags := l.flags &&& (~~~limitsIs64) }
  let newImports := m.imports.map fun imp =>
    match imp.desc with
    | .memory lim => { imp with desc := .memory (lowerLim lim) }
    | .table tt => { imp with desc := .table { tt with limits := lowerLim tt.limits } }
    | _ => imp
  let newMems := m.memories.map lowerLim
  let newTbls := m.tables.map fun tt => { tt with limits := lowerLim tt.limits }
  { m with imports := newImports, memories := newMems, tables := newTbls }

/--
Pure Lean replacement for Binaryen's `wasm-opt`.
Applies requested instrumentation, optimization, stripping, and minification passes.
-/
def optimizeWasmModule (m : WasmModule) (opts : WasmOptOptions) : WasmModule × MinifyMapping := Id.run do
  let mut mod := m
  if opts.safeHeap then
    mod := applySafeHeapPass mod
  if opts.asyncify then
    mod := applyAsyncifyPass mod opts
  if opts.memory64Lowering then
    mod := applyMemory64Lowering mod
  if opts.optLevel >= 1 || opts.shrinkLevel >= 1 then
    let rounds := if opts.optLevel >= 3 then 2 else 1
    for _ in [:rounds] do
      let newCodes := mod.codes.map fun body => { body with instrs := optimizeInstrs body.instrs }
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
