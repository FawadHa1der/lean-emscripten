import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser
import LeanEmscripten.Wasm.SizePasses

namespace LeanEmscripten.Wasm

/-!
# Post-Link WebAssembly Tail-Call Promotion & Safe Shadow-Stack Epilogue Hoisting
(`LeanEmscripten.Wasm.TailCallOpt`)

Eliminates unnecessary native call frames by promoting tail-position `call` and
`call_indirect` instructions to WebAssembly `return_call` / `return_call_indirect`
when `-sWASM_TAIL_CALL=1` is explicitly enabled (and optionally hoisting non-escaping
`__stack_pointer` epilogues when `-sWASM_TAIL_CALL_HOIST_SP=1` is also enabled):

1. **Direct & Indirect Tail-Call Promotion** (`-sWASM_TAIL_CALL=1`):
   Outside active `try` / `try_table` exception-handler bodies, any `call $g` or
   `call_indirect $t $tbl` whose result signature matches the enclosing function's
   result signature and whose control flow exits the function immediately (via
   `return` or closing `end`s / `else` jumps to function end) is promoted to
   `return_call $g` / `return_call_indirect $t $tbl`.
2. **Safe Shadow-Stack (`__stack_pointer`) Epilogue Hoisting** (`-sWASM_TAIL_CALL_HOIST_SP=1`):
   Only operates on the module's positively verified `__stack_pointer` global (from
   export, import, or `name` section — never arbitrary globals). Rejects any function
   whose `$sp` escapes directly OR contains any intervening non-tail call that could
   observe `__stack_pointer` (e.g., `emscripten_stack_get_current()`).

Direct production invariants are mechanically proved in `LeanEmscripten/Proofs/TailCallOpt.lean`.
-/

/-- Control-flow frame kind tracked during tail-call analysis. -/
structure TailCtrlFrame where
  kind    : UInt8 -- 0=func, 1=block, 2=loop, 3=if, 4=tryBody, 5=tryCatch, 6=tryTableBody
  openIdx : Nat
  endIdx  : Nat
  deriving Inhabited

/-- Recognized LLVM shadow-stack frame prologue `(spGlobal, spLocal, frameSize, is64)`. -/
structure ShadowSpFrame where
  spGlobal  : Nat
  spLocal   : Nat
  frameSize : Int
  is64      : Bool
  prologueEnd : Nat -- instruction index immediately after prologue
  deriving BEq, Repr, Inhabited

/-- Check if `op` is a Wasm linear-memory load (`0x28..0x35`). -/
@[inline] def isMemLoadOp (op : UInt8) : Bool :=
  0x28 <= op && op <= 0x35

/-- Check if `op` is a Wasm linear-memory store (`0x36..0x3e`). -/
@[inline] def isMemStoreOp (op : UInt8) : Bool :=
  0x36 <= op && op <= 0x3e

/-- Check if an instruction is a pure 0-pop/1-push value producer that does not read `spLocal` or `spGlobal`. -/
def isPureNonSpVal (spLocal spGlobal : Nat) : Instr → Bool
  | .i32Const _ | .i64Const _ | .f32Const _ | .f64Const _ => true
  | .localGet x => x != spLocal
  | .globalGet g => g != spGlobal
  | _ => false

/-- Match the exact epilogue shadow-stack restore sequence `[localGet sp, const K, add, globalSet spGlobal]` at index `i`. -/
def matchSpRestoreAt (instrs : Array Instr) (sf : ShadowSpFrame) (i : Nat) : Bool :=
  if i + 3 >= instrs.size then false
  else
    let ok0 := match instrs[i]! with | .localGet x => x == sf.spLocal | _ => false
    let ok1 := match instrs[i + 1]! with
      | .i64Const c => sf.is64 && c == sf.frameSize
      | .i32Const c => !sf.is64 && c == sf.frameSize
      | _ => false
    let ok2 := match instrs[i + 2]! with
      | .simple op => (sf.is64 && op == 0x7c) || (!sf.is64 && op == 0x6a) -- i64.add / i32.add
      | _ => false
    let ok3 := match instrs[i + 3]! with | .globalSet g => g == sf.spGlobal | _ => false
    ok0 && ok1 && ok2 && ok3

/-- Emit the 4-instruction shadow-stack restore `[localGet sp, const K, add, globalSet spGlobal]`. -/
def emitSpRestore (sf : ShadowSpFrame) : Array Instr :=
  let cIns : Instr := if sf.is64 then .i64Const sf.frameSize else .i32Const sf.frameSize
  let addIns : Instr := if sf.is64 then .simple 0x7c else .simple 0x6a
  #[.localGet sf.spLocal, cIns, addIns, .globalSet sf.spGlobal]

/-- Check whether global index `gIdx` in `m` is a mutable `i32` or `i64` global. -/
def isMutableSpGlobalType (m : WasmModule) (gIdx : Nat) : Bool := Id.run do
  let mut impIdx : Nat := 0
  for imp in m.imports do
    if let .global vt isMut := imp.desc then
      if impIdx == gIdx then
        return isMut && (vt == .i32 || vt == .i64)
      impIdx := impIdx + 1
  if gIdx >= impIdx then
    let di := gIdx - impIdx
    if let some g := m.globals[di]? then
      return g.mutable && (g.valType == .i32 || g.valType == .i64)
  return false

/--
Positively identify the module's `__stack_pointer` global index from:
1. Exported global `"__stack_pointer"`
2. Imported global `"__stack_pointer"`
3. `name` custom section global name `"__stack_pointer"`
Returns `none` if `"__stack_pointer"` cannot be positively identified as a mutable `i32`/`i64`
global (never blindly assumes global 0 — prevents hoisting arbitrary user globals, Bug B2).
-/
def findVerifiedStackPointerGlobal (m : WasmModule) : Option Nat := Id.run do
  for ex in m.exports do
    if ex.kind == .global && ex.name == "__stack_pointer" then
      if isMutableSpGlobalType m ex.index then return some ex.index
  let mut impIdx : Nat := 0
  for imp in m.imports do
    if let .global vt isMut := imp.desc then
      if imp.field == "__stack_pointer" && isMut && (vt == .i32 || vt == .i64) then
        return some impIdx
      impIdx := impIdx + 1
  let ns := parseNameSection m
  for (gIdx, nm) in ns.globalNames.toList do
    if nm == "__stack_pointer" && isMutableSpGlobalType m gIdx then
      return some gIdx
  return none

/-- Pure prologue matcher for LLVM/Emscripten shadow-stack allocation on a verified `spGlobalIdx`. -/
def matchShadowSpPrologue (instrs : Array Instr) (spGlobalIdx : Nat) : Option ShadowSpFrame :=
  if instrs.size >= 5 then
    match instrs[0]!, instrs[1]!, instrs[2]!, instrs[3]!, instrs[4]! with
    | .globalGet g, .i64Const k, .simple 0x7d, .localTee sp, .globalSet g2 =>
      if g == spGlobalIdx && g2 == spGlobalIdx && k > 0 then
        some { spGlobal := spGlobalIdx, spLocal := sp, frameSize := k, is64 := true, prologueEnd := 5 }
      else none
    | .globalGet g, .i32Const k, .simple 0x6b, .localTee sp, .globalSet g2 =>
      if g == spGlobalIdx && g2 == spGlobalIdx && k > 0 then
        some { spGlobal := spGlobalIdx, spLocal := sp, frameSize := k, is64 := false, prologueEnd := 5 }
      else none
    | .globalGet g, .i64Const k, .simple 0x7d, .localSet sp, .localGet sp2 =>
      if instrs.size >= 6 && g == spGlobalIdx && sp == sp2 && k > 0 then
        match instrs[5]! with
        | .globalSet g2 =>
          if g2 == spGlobalIdx then
            some { spGlobal := spGlobalIdx, spLocal := sp, frameSize := k, is64 := true, prologueEnd := 6 }
          else none
        | _ => none
      else none
    | .globalGet g, .i32Const k, .simple 0x6b, .localSet sp, .localGet sp2 =>
      if instrs.size >= 6 && g == spGlobalIdx && sp == sp2 && k > 0 then
        match instrs[5]! with
        | .globalSet g2 =>
          if g2 == spGlobalIdx then
            some { spGlobal := spGlobalIdx, spLocal := sp, frameSize := k, is64 := false, prologueEnd := 6 }
          else none
        | _ => none
      else none
    | _, _, _, _, _ => none
  else none

/-- Structurally recursive kernel for `flowsToFuncReturn` (enables direct universal proofs in `Proofs/TailCallOpt.lean`). -/
def flowsToFuncReturnAux (instrs : Array Instr) : Nat → Array TailCtrlFrame → Nat → Bool
  | 0, stack, _ => stack.isEmpty
  | fuel + 1, stack, p =>
    if p ≥ instrs.size then stack.isEmpty
    else
      match instrs[p]! with
      | .simple 0x01 => flowsToFuncReturnAux instrs fuel stack (p + 1) -- nop
      | .simple 0x0f => true -- return
      | .simple 0x05 => -- else: jump past the matching `if`'s `end`
        match stack.back? with
        | none => false
        | some top =>
          if top.kind != 3 then false
          else
            let stack' := stack.pop
            if stack'.isEmpty then true
            else flowsToFuncReturnAux instrs fuel stack' (top.endIdx + 1)
      | .catchLegacy _ | .simple 0x19 => -- end of try body / catch arm -> jump past try's `end`
        match stack.back? with
        | none => false
        | some top =>
          if top.kind != 4 && top.kind != 5 then false
          else
            let stack' := stack.pop
            if stack'.isEmpty then true
            else flowsToFuncReturnAux instrs fuel stack' (top.endIdx + 1)
      | .simple 0x0b => -- end
        if stack.isEmpty then true
        else
          let stack' := stack.pop
          if stack'.isEmpty then true
          else flowsToFuncReturnAux instrs fuel stack' (p + 1)
      | _ => false

/-- Check whether `afterIdx` flows immediately to function return with no intervening work. -/
def flowsToFuncReturn (instrs : Array Instr) (_matchEnd : Array Nat)
    (initStack : Array TailCtrlFrame) (afterIdx : Nat) : Bool :=
  flowsToFuncReturnAux instrs (instrs.size + 4) initStack afterIdx

/-- Return the instruction index right after an exact SP-restore epilogue following `instrs[i]`, if any. -/
def spRestoreAfterCall? (instrs : Array Instr) (sf : ShadowSpFrame) (i : Nat) : Option Nat :=
  -- 0-result call: `call; spRestore`
  if matchSpRestoreAt instrs sf (i + 1) then some (i + 5)
  -- 1-result call: `call; local.set r1; spRestore; local.get r2` with r1 == r2 && r1 != sf.spLocal
  else if i + 6 < instrs.size then
    match instrs[i + 1]!, instrs[i + 6]! with
    | .localSet r1, .localGet r2 =>
      if r1 == r2 && r1 != sf.spLocal && matchSpRestoreAt instrs sf (i + 2) then some (i + 7)
      else none
    | _, _ => none
  else none

/-- Predicate: does `instrs` contain any non-tail call after `sf.prologueEnd` (which could read
`__stack_pointer`, Bugs B3 & R2-6.2)? Verifies BOTH an exact SP-restore epilogue AND that control
immediately flows to function return (not a fallthrough `if`/`block` arm) outside any active `try`. -/
def hasNonTailCallAfterPrologue (instrs : Array Instr) (sf : ShadowSpFrame) : Bool := Id.run do
  if instrs.isEmpty then return false
  let matchEnd := buildMatchEnd instrs
  let mut stack : Array TailCtrlFrame := #[{ kind := 0, openIdx := 0, endIdx := instrs.size - 1 }]
  for i in [:instrs.size] do
    let ins := instrs[i]!
    match ins with
    | .block _ => stack := stack.push { kind := 1, openIdx := i, endIdx := matchEnd[i]! }
    | .loop _ => stack := stack.push { kind := 2, openIdx := i, endIdx := matchEnd[i]! }
    | .«if» _ => stack := stack.push { kind := 3, openIdx := i, endIdx := matchEnd[i]! }
    | .tryLegacy _ => stack := stack.push { kind := 4, openIdx := i, endIdx := matchEnd[i]! }
    | .catchLegacy _ | .simple 0x19 =>
      if h : stack.size > 0 then
        let top := stack[stack.size - 1]
        stack := stack.set! (stack.size - 1) { top with kind := 5 }
    | .tryTable _ _ => stack := stack.push { kind := 6, openIdx := i, endIdx := matchEnd[i]! }
    | .simple 0x0b | .delegate _ =>
      if stack.size > 1 then stack := stack.pop
    | .call _ | .callIndirect _ _ =>
      if i ≥ sf.prologueEnd then
        let inTry := stack.any fun f => f.kind == 4 || f.kind == 6
        if inTry then return true
        match spRestoreAfterCall? instrs sf i with
        | some afterIdx =>
          if !flowsToFuncReturn instrs matchEnd stack afterIdx then
            return true
        | none => return true
    | .callRef _ | .returnCall _ | .returnCallIndirect _ _ | .returnCallRef _ =>
      if i ≥ sf.prologueEnd then return true
    | _ => pure ()
  return false

/-- Verify that after `sf.prologueEnd`, `sf.spLocal` and `sf.spGlobal` never escape directly. -/
def verifyNonEscapingShadowSpBody (instrs : Array Instr) (sf : ShadowSpFrame) : Bool := Id.run do
  let mut i := sf.prologueEnd
  while i < instrs.size do
    match instrs[i]! with
    | .localSet x | .localTee x =>
      if x == sf.spLocal then return false
      i := i + 1
    | .globalSet g =>
      if g == sf.spGlobal then return false
      i := i + 1
    | .globalGet g =>
      if g == sf.spGlobal then return false
      i := i + 1
    | .localGet x =>
      if x == sf.spLocal then
        if matchSpRestoreAt instrs sf i then
          i := i + 4
        else if i + 1 < instrs.size then
          match instrs[i + 1]! with
          | .memOp op _ =>
            if isMemLoadOp op then i := i + 2
            else return false
          | vIns =>
            if isPureNonSpVal sf.spLocal sf.spGlobal vIns && i + 2 < instrs.size then
              match instrs[i + 2]! with
              | .memOp op _ =>
                if isMemStoreOp op then i := i + 3
                else return false
              | _ => return false
            else return false
        else return false
      else
        i := i + 1
    | _ => i := i + 1
  return true

/--
Detect an LLVM/Emscripten shadow-stack prologue on the verified `__stack_pointer` global `spGlobalIdx`
and verify that `spLocal` is immutable after the prologue, NEVER escapes directly, and NO intervening
non-tail call can read `__stack_pointer` (fixing Bugs B2, B3, and R2-6.2).
-/
def detectNonEscapingShadowSp (instrs : Array Instr) (spGlobalIdx : Nat) : Option ShadowSpFrame :=
  match matchShadowSpPrologue instrs spGlobalIdx with
  | none => none
  | some sf =>
    if hasNonTailCallAfterPrologue instrs sf then none
    else if verifyNonEscapingShadowSpBody instrs sf then some sf
    else none

/-- Promote eligible tail calls (and optionally safe shadow-stack epilogue tail calls) in one function body. -/
def promoteTailCallsInBody (m : WasmModule) (ft : FuncType) (body : FuncBody)
    (hoistShadowSp : Bool := false) (spGlobalIdx? : Option Nat := none) : FuncBody × Nat := Id.run do
  let instrs := body.instrs
  if instrs.isEmpty then return (body, 0)
  let matchEnd := buildMatchEnd instrs
  let sf? :=
    if hoistShadowSp then
      match spGlobalIdx? with
      | some spG => detectNonEscapingShadowSp instrs spG
      | none => none
    else none

  let mut stack : Array TailCtrlFrame := #[{ kind := 0, openIdx := 0, endIdx := instrs.size - 1 }]
  let mut out : Array Instr := Array.mkEmpty instrs.size
  let mut promoted : Nat := 0
  let mut i : Nat := 0

  let inActiveTry (st : Array TailCtrlFrame) : Bool :=
    st.any fun f => f.kind == 4 || f.kind == 6

  while i < instrs.size do
    let ins := instrs[i]!
    match ins with
    | .block _ =>
      stack := stack.push { kind := 1, openIdx := i, endIdx := matchEnd[i]! }
      out := out.push ins; i := i + 1
    | .loop _ =>
      stack := stack.push { kind := 2, openIdx := i, endIdx := matchEnd[i]! }
      out := out.push ins; i := i + 1
    | .«if» _ =>
      stack := stack.push { kind := 3, openIdx := i, endIdx := matchEnd[i]! }
      out := out.push ins; i := i + 1
    | .tryLegacy _ =>
      stack := stack.push { kind := 4, openIdx := i, endIdx := matchEnd[i]! }
      out := out.push ins; i := i + 1
    | .catchLegacy _ | .simple 0x19 =>
      if h : stack.size > 0 then
        let top := stack[stack.size - 1]
        stack := stack.set! (stack.size - 1) { top with kind := 5 }
      out := out.push ins; i := i + 1
    | .tryTable _ _ =>
      stack := stack.push { kind := 6, openIdx := i, endIdx := matchEnd[i]! }
      out := out.push ins; i := i + 1
    | .delegate _ | .simple 0x0b =>
      if !stack.isEmpty then stack := stack.pop
      out := out.push ins; i := i + 1
    | .call callee =>
      let sigMatches := (m.getFunctionType? callee).map (·.results) == some ft.results
      if !inActiveTry stack && sigMatches then
        -- Case A: Direct tail position
        if flowsToFuncReturn instrs matchEnd stack (i + 1) then
          out := out.push (.returnCall callee)
          promoted := promoted + 1
          i := i + 1
          -- Consume immediately following `return` if present (avoid dead `return` after `return_call`)
          if i < instrs.size then
            if let .simple 0x0f := instrs[i]! then i := i + 1
          continue
        -- Case B: Safe non-escaping shadow-stack restore right after call
        if let some sf := sf? then
          -- Pattern B1 (void return): call $callee; [sp restore (4 instrs)]; return/end
          if ft.results.isEmpty && matchSpRestoreAt instrs sf (i + 1) &&
             flowsToFuncReturn instrs matchEnd stack (i + 5) then
            out := out ++ emitSpRestore sf
            out := out.push (.returnCall callee)
            promoted := promoted + 1
            i := i + 5
            if i < instrs.size then
              if let .simple 0x0f := instrs[i]! then i := i + 1
            continue
          -- Pattern B2 (single-value return): call $callee; local.set $r; [sp restore (4 instrs)]; local.get $r; return/end
          if ft.results.size == 1 && i + 6 < instrs.size then
            match instrs[i + 1]!, instrs[i + 6]! with
            | .localSet r1, .localGet r2 =>
              if r1 == r2 && r1 != sf.spLocal && matchSpRestoreAt instrs sf (i + 2) &&
                 flowsToFuncReturn instrs matchEnd stack (i + 7) then
                out := out ++ emitSpRestore sf
                out := out.push (.returnCall callee)
                promoted := promoted + 1
                i := i + 7
                if i < instrs.size then
                  if let .simple 0x0f := instrs[i]! then i := i + 1
                continue
            | _, _ => pure ()
      out := out.push ins; i := i + 1

    | .callIndirect tidx tblIdx =>
      let sigMatches := (m.types[tidx]?).map (·.results) == some ft.results
      if !inActiveTry stack && sigMatches then
        if flowsToFuncReturn instrs matchEnd stack (i + 1) then
          out := out.push (.returnCallIndirect tidx tblIdx)
          promoted := promoted + 1
          i := i + 1
          if i < instrs.size then
            if let .simple 0x0f := instrs[i]! then i := i + 1
          continue
        if let some sf := sf? then
          if ft.results.isEmpty && matchSpRestoreAt instrs sf (i + 1) &&
             flowsToFuncReturn instrs matchEnd stack (i + 5) then
            out := out ++ emitSpRestore sf
            out := out.push (.returnCallIndirect tidx tblIdx)
            promoted := promoted + 1
            i := i + 5
            if i < instrs.size then
              if let .simple 0x0f := instrs[i]! then i := i + 1
            continue
          if ft.results.size == 1 && i + 6 < instrs.size then
            match instrs[i + 1]!, instrs[i + 6]! with
            | .localSet r1, .localGet r2 =>
              if r1 == r2 && r1 != sf.spLocal && matchSpRestoreAt instrs sf (i + 2) &&
                 flowsToFuncReturn instrs matchEnd stack (i + 7) then
                out := out ++ emitSpRestore sf
                out := out.push (.returnCallIndirect tidx tblIdx)
                promoted := promoted + 1
                i := i + 7
                if i < instrs.size then
                  if let .simple 0x0f := instrs[i]! then i := i + 1
                continue
            | _, _ => pure ()
      out := out.push ins; i := i + 1

    | _ =>
      out := out.push ins; i := i + 1

  if promoted == 0 then return (body, 0)
  return ({ body with instrs := out }, promoted)

/-- Run post-link tail-call promotion across all defined functions in a `WasmModule`. -/
def applyTailCallOptPass (m : WasmModule) (hoistShadowSp : Bool := false) : WasmModule := Id.run do
  let spGlobalIdx? := if hoistShadowSp then findVerifiedStackPointerGlobal m else none
  let nImp := m.numImportedFuncs
  let mut newCodes : Array FuncBody := Array.mkEmpty m.codes.size
  for ci in [:m.codes.size] do
    let ft := m.getFunctionType? (nImp + ci) |>.getD { params := #[], results := #[] }
    let (b', _) := promoteTailCallsInBody m ft m.codes[ci]! hoistShadowSp spGlobalIdx?
    newCodes := newCodes.push b'
  return { m with codes := newCodes }

end LeanEmscripten.Wasm
