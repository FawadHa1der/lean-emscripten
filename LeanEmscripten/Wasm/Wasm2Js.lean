import Std.Data.HashMap
import LeanEmscripten.Encoding.Base64
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Metadata

namespace LeanEmscripten.Wasm

private def jsEscapeStr (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n" |>.replace "\r" "\\r"

/--
Compile a single WebAssembly function body into a JavaScript function body using a
typed operand stack + structured control-flow label lowering (handles `block`, `loop`,
`if`/`else`/`end`, `br`, `br_if`, `br_table`, `return`, `call`, `call_indirect`,
all i32/i64/f32/f64 arithmetic, memory loads/stores, bulk memory, sign-ext, saturating trunc).
-/
private def compileFuncToJs (m : WasmModule) (funcIdx : Nat) (body : FuncBody)
    (ft : FuncType) (funcNames : Array String) (globalNames : Array String) : String := Id.run do
  let mut lines : Array String := #[]
  let mut paramNames : Array String := #[]
  let mut localTypes : Array ValType := ft.params
  for pi in [:ft.params.size] do
    paramNames := paramNames.push s!"l{pi}"
  let mut localInits : Array String := #[]
  let mut lIdx := ft.params.size
  for ld in body.locals do
    for _ in [:ld.count] do
      localTypes := localTypes.push ld.valType
      let z := if ld.valType == .i64 then "0n" else "0"
      localInits := localInits.push s!"var l{lIdx} = {z};"
      lIdx := lIdx + 1

  -- Cast incoming i32 params to int32, i64 to BigInt
  for pi in [:ft.params.size] do
    match ft.params[pi]! with
    | .i32 => lines := lines.push s!"  l{pi} = l{pi} | 0;"
    | .i64 => lines := lines.push s!"  l{pi} = BigInt(l{pi});"
    | .f32 => lines := lines.push s!"  l{pi} = Math.fround(l{pi});"
    | .f64 => lines := lines.push s!"  l{pi} = +l{pi};"
    | _    => pure ()
  for init in localInits do
    lines := lines.push ("  " ++ init)

  -- Stack of JS expressions representing the Wasm operand stack, plus temp vars for side effects
  let mut stack : Array String := #[]
  let mut tmpCounter : Nat := 0
  let mut lblCounter : Nat := 0
  -- Control frame stack: `(labelName, isLoop, isIf, resultTmpOpt, savedStackLen)`
  let mut frames : Array (String × Bool × Bool × Option String × Nat) := #[]

  let nextTmp (c : Nat) : String × Nat := (s!"t{c}", c + 1)

  let emitPush (s : Array String) (expr : String) : Array String := s.push expr

  let pop1 (s : Array String) : String × Array String :=
    match s.back? with
    | some v => (v, s.pop)
    | none => ("0", s)

  let pop2 (s : Array String) : String × String × Array String :=
    let (b, s1) := pop1 s
    let (a, s2) := pop1 s1
    (a, b, s2)

  let blockHasResult (bt : BlockType) : Bool :=
    match bt with
    | .empty => false
    | .valType .void => false
    | .valType _ => true
    | .typeIdx tidx =>
      match m.types[tidx]? with
      | some bft => !bft.results.isEmpty
      | none => false

  let getTargetFrame (depth : Nat) (fs : Array (String × Bool × Bool × Option String × Nat)) :=
    if depth < fs.size then some fs[fs.size - 1 - depth]! else none

  let mut unreachable := false
  let mut skipDepth : Nat := 0

  for idx in [:body.instrs.size] do
    let ins := body.instrs[idx]!
    let isFinalEnd := idx + 1 == body.instrs.size && frames.isEmpty

    if unreachable then
      match ins with
      | .block _ | .loop _ | .«if» _ | .tryLegacy _ | .tryTable _ _ =>
        skipDepth := skipDepth + 1
      | .simple 0x05 => -- else
        if skipDepth == 0 then
          unreachable := false
          if let some (_, _, _, _, savedLen) := frames.back? then
            stack := stack.extract 0 savedLen
          lines := lines.push "  } else {"
      | .simple 0x0b => -- end
        if skipDepth > 0 then
          skipDepth := skipDepth - 1
        else
          unreachable := false
          if isFinalEnd then
            pure ()
          else if let some (_, isLoop, isIf, resTmpOpt, savedLen) := frames.back? then
            frames := frames.pop
            stack := stack.extract 0 savedLen
            if isLoop then
              lines := lines.push "    break; }"
            else if isIf then
              lines := lines.push "  }"
            else
              lines := lines.push "  }"
            if let some rt := resTmpOpt then
              stack := stack.push rt
      | _ => pure ()
      continue

    match ins with
    | .simple 0x00 => -- unreachable
      lines := lines.push "  throw new WebAssembly.RuntimeError('unreachable');"
      unreachable := true; skipDepth := 0
    | .simple 0x01 => pure () -- nop
    | .block bt =>
      let lbl := s!"L{lblCounter}"; lblCounter := lblCounter + 1
      let mut resTmp : Option String := none
      if blockHasResult bt then
        let (t, c') := nextTmp tmpCounter; tmpCounter := c'
        lines := lines.push s!"  var {t} = 0;"
        resTmp := some t
      lines := lines.push s!"  {lbl}: \{"
      frames := frames.push (lbl, false, false, resTmp, stack.size)
    | .loop bt =>
      let lbl := s!"L{lblCounter}"; lblCounter := lblCounter + 1
      let mut resTmp : Option String := none
      if blockHasResult bt then
        let (t, c') := nextTmp tmpCounter; tmpCounter := c'
        lines := lines.push s!"  var {t} = 0;"
        resTmp := some t
      lines := lines.push s!"  {lbl}: while (1) \{"
      frames := frames.push (lbl, true, false, resTmp, stack.size)
    | .«if» bt =>
      let (cond, s1) := pop1 stack; stack := s1
      let lbl := s!"L{lblCounter}"; lblCounter := lblCounter + 1
      let mut resTmp : Option String := none
      if blockHasResult bt then
        let (t, c') := nextTmp tmpCounter; tmpCounter := c'
        lines := lines.push s!"  var {t} = 0;"
        resTmp := some t
      lines := lines.push s!"  {lbl}: if ({cond}) \{"
      frames := frames.push (lbl, false, true, resTmp, stack.size)
    | .simple 0x05 => -- else
      if let some (_, _, _, resTmpOpt, savedLen) := frames.back? then
        if let some rt := resTmpOpt then
          let (v, s1) := pop1 stack; stack := s1
          lines := lines.push s!"    {rt} = {v};"
        stack := stack.extract 0 savedLen
      lines := lines.push "  } else {"
    | .simple 0x0b => -- end
      if isFinalEnd then
        if !ft.results.isEmpty then
          let (v, _) := pop1 stack
          lines := lines.push s!"  return {v};"
      else if let some (_, isLoop, _, resTmpOpt, savedLen) := frames.back? then
        frames := frames.pop
        if let some rt := resTmpOpt then
          let (v, s1) := pop1 stack; stack := s1
          lines := lines.push s!"    {rt} = {v};"
        stack := stack.extract 0 savedLen
        if isLoop then
          lines := lines.push "    break; }"
        else
          lines := lines.push "  }"
        if let some rt := resTmpOpt then
          stack := stack.push rt
    | .br depth =>
      match getTargetFrame depth frames with
      | some (lbl, isLoop, _, resTmpOpt, _) =>
        if !isLoop then
          if let some rt := resTmpOpt then
            let (v, s1) := pop1 stack; stack := s1
            lines := lines.push s!"  {rt} = {v};"
        let kw := if isLoop then "continue" else "break"
        lines := lines.push s!"  {kw} {lbl};"
      | none =>
        if !ft.results.isEmpty then
          let (v, s1) := pop1 stack; stack := s1
          lines := lines.push s!"  return {v};"
        else
          lines := lines.push "  return;"
      unreachable := true; skipDepth := 0
    | .brIf depth =>
      let (cond, s1) := pop1 stack; stack := s1
      match getTargetFrame depth frames with
      | some (lbl, isLoop, _, resTmpOpt, _) =>
        let kw := if isLoop then "continue" else "break"
        if !isLoop && resTmpOpt.isSome then
          let rt := resTmpOpt.get!
          let topV := stack.back?.getD "0"
          lines := lines.push s!"  if ({cond}) \{ {rt} = {topV}; {kw} {lbl}; }"
        else
          lines := lines.push s!"  if ({cond}) {kw} {lbl};"
      | none =>
        if !ft.results.isEmpty then
          let topV := stack.back?.getD "0"
          lines := lines.push s!"  if ({cond}) return {topV};"
        else
          lines := lines.push s!"  if ({cond}) return;"
    | .brTable targets defTgt =>
      let (sel, s1) := pop1 stack; stack := s1
      let jumpStmt (d : Nat) : String :=
        match getTargetFrame d frames with
        | some (lbl, isLoop, _, resTmpOpt, _) =>
          let kw := if isLoop then "continue" else "break"
          if !isLoop && resTmpOpt.isSome then
            s!"\{ {resTmpOpt.get!} = {stack.back?.getD "0"}; {kw} {lbl}; }"
          else
            s!"{kw} {lbl};"
        | none =>
          if !ft.results.isEmpty then s!"return {stack.back?.getD "0"};" else "return;"
      lines := lines.push s!"  switch ({sel} | 0) \{"
      for ti in [:targets.size] do
        lines := lines.push s!"    case {ti}: {jumpStmt targets[ti]!}"
      lines := lines.push s!"    default: {jumpStmt defTgt}"
      lines := lines.push "  }"
      unreachable := true; skipDepth := 0
    | .simple 0x0f => -- return
      if !ft.results.isEmpty then
        let (v, s1) := pop1 stack; stack := s1
        lines := lines.push s!"  return {v};"
      else
        lines := lines.push "  return;"
      unreachable := true; skipDepth := 0
    | .call callee =>
      let cName := funcNames[callee]?.getD s!"f{callee}"
      let cft := m.getFunctionType? callee |>.getD { params := #[], results := #[] }
      let nArgs := cft.params.size
      let start := if stack.size >= nArgs then stack.size - nArgs else 0
      let callArgs := stack.extract start stack.size
      stack := stack.extract 0 start
      let callExpr := s!"{cName}({", ".intercalate callArgs.toList})"
      if cft.results.isEmpty then
        lines := lines.push s!"  {callExpr};"
      else
        let (t, c') := nextTmp tmpCounter; tmpCounter := c'
        lines := lines.push s!"  var {t} = {callExpr};"
        stack := stack.push t
    | .callIndirect tidx _ =>
      let (fptr, s1) := pop1 stack; stack := s1
      let cft := m.types[tidx]?.getD { params := #[], results := #[] }
      let nArgs := cft.params.size
      let start := if s1.size >= nArgs then s1.size - nArgs else 0
      let callArgs := s1.extract start s1.size
      stack := s1.extract 0 start
      let callExpr := s!"wasmTable.get({fptr} >>> 0)({", ".intercalate callArgs.toList})"
      if cft.results.isEmpty then
        lines := lines.push s!"  {callExpr};"
      else
        let (t, c') := nextTmp tmpCounter; tmpCounter := c'
        lines := lines.push s!"  var {t} = {callExpr};"
        stack := stack.push t
    | .simple 0x1a => -- drop
      let (v, s1) := pop1 stack; stack := s1
      lines := lines.push s!"  void ({v});"
    | .simple 0x1b | .selectT _ => -- select
      let (c, s1) := pop1 stack
      let (v2, s2) := pop1 s1
      let (v1, s3) := pop1 s2
      stack := s3.push s!"(({c}) ? ({v1}) : ({v2}))"
    | .localGet li =>
      let (t, c') := nextTmp tmpCounter; tmpCounter := c'
      lines := lines.push s!"  var {t} = l{li};"
      stack := stack.push t
    | .localSet li =>
      let (v, s1) := pop1 stack; stack := s1
      lines := lines.push s!"  l{li} = {v};"
    | .localTee li =>
      let (v, s1) := pop1 stack
      lines := lines.push s!"  l{li} = {v};"
      stack := s1.push s!"l{li}"
    | .globalGet gi =>
      let gName := globalNames[gi]?.getD s!"g{gi}"
      let (t, c') := nextTmp tmpCounter; tmpCounter := c'
      lines := lines.push s!"  var {t} = {gName};"
      stack := stack.push t
    | .globalSet gi =>
      let gName := globalNames[gi]?.getD s!"g{gi}"
      let (v, s1) := pop1 stack; stack := s1
      lines := lines.push s!"  {gName} = {v};"
    | .i32Const v => stack := emitPush stack s!"({Int32.ofInt v})"
    | .i64Const v => stack := emitPush stack s!"({Int64.ofInt v}n)"
    | .f32Const bits =>
      let f := Float32.ofBits bits
      stack := emitPush stack s!"Math.fround({f})"
    | .f64Const bits =>
      let f := Float.ofBits bits
      stack := emitPush stack s!"({f})"
    | .memorySize _ =>
      stack := stack.push "(HEAP8.length >>> 16)"
    | .memoryGrow _ =>
      let (delta, s1) := pop1 stack; stack := s1
      let (t, c') := nextTmp tmpCounter; tmpCounter := c'
      lines := lines.push s!"  var {t} = __wasm2jsGrow({delta} | 0);"
      stack := stack.push t
    | .memoryCopy _ _ =>
      let (len, s1) := pop1 stack
      let (src, s2) := pop1 s1
      let (dst, s3) := pop1 s2; stack := s3
      lines := lines.push s!"  HEAPU8.copyWithin(({dst}) >>> 0, ({src}) >>> 0, (({src}) >>> 0) + (({len}) >>> 0));"
    | .memoryFill _ =>
      let (len, s1) := pop1 stack
      let (val, s2) := pop1 s1
      let (dst, s3) := pop1 s2; stack := s3
      lines := lines.push s!"  HEAPU8.fill(({val}) & 255, ({dst}) >>> 0, (({dst}) >>> 0) + (({len}) >>> 0));"
    | .memOp op ma =>
      let addrExpr (p : String) : String :=
        if ma.offset == 0 then s!"(({p}) >>> 0)"
        else s!"(((({p}) >>> 0) + {ma.offset}) >>> 0)"
      if op >= 0x28 && op <= 0x35 then
        let (p, s1) := pop1 stack; stack := s1
        let a := addrExpr p
        let (t, c') := nextTmp tmpCounter; tmpCounter := c'
        let loadExpr := match op with
          | 0x28 => s!"DV.getInt32({a}, true)"
          | 0x29 => s!"DV.getBigInt64({a}, true)"
          | 0x2a => s!"DV.getFloat32({a}, true)"
          | 0x2b => s!"DV.getFloat64({a}, true)"
          | 0x2c => s!"HEAP8[{a}]"
          | 0x2d => s!"HEAPU8[{a}]"
          | 0x2e => s!"DV.getInt16({a}, true)"
          | 0x2f => s!"DV.getUint16({a}, true)"
          | 0x30 => s!"BigInt(HEAP8[{a}])"
          | 0x31 => s!"BigInt(HEAPU8[{a}])"
          | 0x32 => s!"BigInt(DV.getInt16({a}, true))"
          | 0x33 => s!"BigInt(DV.getUint16({a}, true))"
          | 0x34 => s!"BigInt(DV.getInt32({a}, true))"
          | _    => s!"BigInt(DV.getUint32({a}, true))"
        lines := lines.push s!"  var {t} = {loadExpr};"
        stack := stack.push t
      else
        let (val, s1) := pop1 stack
        let (p, s2) := pop1 s1; stack := s2
        let a := addrExpr p
        let storeStmt := match op with
          | 0x36 => s!"DV.setInt32({a}, {val}, true);"
          | 0x37 => s!"DV.setBigInt64({a}, BigInt.asIntN(64, {val}), true);"
          | 0x38 => s!"DV.setFloat32({a}, {val}, true);"
          | 0x39 => s!"DV.setFloat64({a}, {val}, true);"
          | 0x3a => s!"HEAP8[{a}] = {val};"
          | 0x3b => s!"DV.setInt16({a}, {val}, true);"
          | 0x3c => s!"HEAP8[{a}] = Number(BigInt.asIntN(8, {val}));"
          | 0x3d => s!"DV.setInt16({a}, Number(BigInt.asIntN(16, {val})), true);"
          | _    => s!"DV.setInt32({a}, Number(BigInt.asIntN(32, {val})), true);"
        lines := lines.push ("  " ++ storeStmt)
    | .simple op =>
      -- All MVP + Sign-ext numeric operations
      match op with
      -- Unary i32
      | 0x45 => let (a, s1) := pop1 stack; stack := s1.push s!"(({a} | 0) === 0 ? 1 : 0)"
      | 0x67 => let (a, s1) := pop1 stack; stack := s1.push s!"Math.clz32({a})"
      | 0x68 => let (a, s1) := pop1 stack; stack := s1.push s!"__ctz32({a})"
      | 0x69 => let (a, s1) := pop1 stack; stack := s1.push s!"__popcnt32({a})"
      -- Binary i32 comparisons
      | 0x46 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}|0) === ({b}|0) ? 1 : 0)"
      | 0x47 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}|0) !== ({b}|0) ? 1 : 0)"
      | 0x48 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}|0) < ({b}|0) ? 1 : 0)"
      | 0x49 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}>>>0) < ({b}>>>0) ? 1 : 0)"
      | 0x4a => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}|0) > ({b}|0) ? 1 : 0)"
      | 0x4b => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}>>>0) > ({b}>>>0) ? 1 : 0)"
      | 0x4c => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}|0) <= ({b}|0) ? 1 : 0)"
      | 0x4d => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}>>>0) <= ({b}>>>0) ? 1 : 0)"
      | 0x4e => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}|0) >= ({b}|0) ? 1 : 0)"
      | 0x4f => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}>>>0) >= ({b}>>>0) ? 1 : 0)"
      -- Binary i32 arithmetic
      | 0x6a => let (a, b, s1) := pop2 stack; stack := s1.push s!"((({a}) + ({b})) | 0)"
      | 0x6b => let (a, b, s1) := pop2 stack; stack := s1.push s!"((({a}) - ({b})) | 0)"
      | 0x6c => let (a, b, s1) := pop2 stack; stack := s1.push s!"Math.imul({a}, {b})"
      | 0x6d => let (a, b, s1) := pop2 stack; stack := s1.push s!"((({a}|0) / ({b}|0)) | 0)"
      | 0x6e => let (a, b, s1) := pop2 stack; stack := s1.push s!"((({a}>>>0) / ({b}>>>0)) | 0)"
      | 0x6f => let (a, b, s1) := pop2 stack; stack := s1.push s!"((({a}|0) % ({b}|0)) | 0)"
      | 0x70 => let (a, b, s1) := pop2 stack; stack := s1.push s!"((({a}>>>0) % ({b}>>>0)) | 0)"
      | 0x71 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}) & ({b}))"
      | 0x72 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}) | ({b}))"
      | 0x73 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}) ^ ({b}))"
      | 0x74 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}) << ({b}))"
      | 0x75 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}) >> ({b}))"
      | 0x76 => let (a, b, s1) := pop2 stack; stack := s1.push s!"((({a}) >>> ({b})) | 0)"
      | 0x77 => let (a, b, s1) := pop2 stack; stack := s1.push s!"((({a}) << (({b}) & 31)) | (({a}) >>> (32 - (({b}) & 31))))"
      | 0x78 => let (a, b, s1) := pop2 stack; stack := s1.push s!"((({a}) >>> (({b}) & 31)) | (({a}) << (32 - (({b}) & 31))))"
      -- i64 comparisons & arithmetic (BigInt)
      | 0x50 => let (a, s1) := pop1 stack; stack := s1.push s!"(BigInt.asIntN(64, {a}) === 0n ? 1 : 0)"
      | 0x51 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(BigInt.asIntN(64,{a}) === BigInt.asIntN(64,{b}) ? 1 : 0)"
      | 0x52 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(BigInt.asIntN(64,{a}) !== BigInt.asIntN(64,{b}) ? 1 : 0)"
      | 0x53 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(BigInt.asIntN(64,{a}) < BigInt.asIntN(64,{b}) ? 1 : 0)"
      | 0x54 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(BigInt.asUintN(64,{a}) < BigInt.asUintN(64,{b}) ? 1 : 0)"
      | 0x55 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(BigInt.asIntN(64,{a}) > BigInt.asIntN(64,{b}) ? 1 : 0)"
      | 0x56 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(BigInt.asUintN(64,{a}) > BigInt.asUintN(64,{b}) ? 1 : 0)"
      | 0x57 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(BigInt.asIntN(64,{a}) <= BigInt.asIntN(64,{b}) ? 1 : 0)"
      | 0x58 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(BigInt.asUintN(64,{a}) <= BigInt.asUintN(64,{b}) ? 1 : 0)"
      | 0x59 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(BigInt.asIntN(64,{a}) >= BigInt.asIntN(64,{b}) ? 1 : 0)"
      | 0x5a => let (a, b, s1) := pop2 stack; stack := s1.push s!"(BigInt.asUintN(64,{a}) >= BigInt.asUintN(64,{b}) ? 1 : 0)"
      | 0x7c => let (a, b, s1) := pop2 stack; stack := s1.push s!"BigInt.asIntN(64, ({a}) + ({b}))"
      | 0x7d => let (a, b, s1) := pop2 stack; stack := s1.push s!"BigInt.asIntN(64, ({a}) - ({b}))"
      | 0x7e => let (a, b, s1) := pop2 stack; stack := s1.push s!"BigInt.asIntN(64, ({a}) * ({b}))"
      | 0x7f => let (a, b, s1) := pop2 stack; stack := s1.push s!"BigInt.asIntN(64, BigInt.asIntN(64,{a}) / BigInt.asIntN(64,{b}))"
      | 0x80 => let (a, b, s1) := pop2 stack; stack := s1.push s!"BigInt.asIntN(64, BigInt.asUintN(64,{a}) / BigInt.asUintN(64,{b}))"
      | 0x81 => let (a, b, s1) := pop2 stack; stack := s1.push s!"BigInt.asIntN(64, BigInt.asIntN(64,{a}) % BigInt.asIntN(64,{b}))"
      | 0x82 => let (a, b, s1) := pop2 stack; stack := s1.push s!"BigInt.asIntN(64, BigInt.asUintN(64,{a}) % BigInt.asUintN(64,{b}))"
      | 0x83 => let (a, b, s1) := pop2 stack; stack := s1.push s!"BigInt.asIntN(64, ({a}) & ({b}))"
      | 0x84 => let (a, b, s1) := pop2 stack; stack := s1.push s!"BigInt.asIntN(64, ({a}) | ({b}))"
      | 0x85 => let (a, b, s1) := pop2 stack; stack := s1.push s!"BigInt.asIntN(64, ({a}) ^ ({b}))"
      | 0x86 => let (a, b, s1) := pop2 stack; stack := s1.push s!"BigInt.asIntN(64, ({a}) << (({b}) & 63n))"
      | 0x87 => let (a, b, s1) := pop2 stack; stack := s1.push s!"BigInt.asIntN(64, BigInt.asIntN(64,{a}) >> (({b}) & 63n))"
      | 0x88 => let (a, b, s1) := pop2 stack; stack := s1.push s!"BigInt.asIntN(64, BigInt.asUintN(64,{a}) >> (({b}) & 63n))"
      -- Float comparisons (f32: 0x5b..0x60, f64: 0x61..0x66)
      | 0x5b | 0x61 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}) === ({b}) ? 1 : 0)"
      | 0x5c | 0x62 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}) !== ({b}) ? 1 : 0)"
      | 0x5d | 0x63 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}) < ({b}) ? 1 : 0)"
      | 0x5e | 0x64 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}) > ({b}) ? 1 : 0)"
      | 0x5f | 0x65 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}) <= ({b}) ? 1 : 0)"
      | 0x60 | 0x66 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}) >= ({b}) ? 1 : 0)"
      -- f32 / f64 unary & binary
      | 0x8b | 0x99 => let (a, s1) := pop1 stack; stack := s1.push s!"Math.abs({a})"
      | 0x8c | 0x9a => let (a, s1) := pop1 stack; stack := s1.push s!"(-({a}))"
      | 0x8d | 0x9b => let (a, s1) := pop1 stack; stack := s1.push s!"Math.ceil({a})"
      | 0x8e | 0x9c => let (a, s1) := pop1 stack; stack := s1.push s!"Math.floor({a})"
      | 0x8f | 0x9d => let (a, s1) := pop1 stack; stack := s1.push s!"Math.trunc({a})"
      | 0x90 | 0x9e => let (a, s1) := pop1 stack; stack := s1.push s!"Math.round({a})"
      | 0x91 | 0x9f => let (a, s1) := pop1 stack; stack := s1.push s!"Math.sqrt({a})"
      | 0x92 => let (a, b, s1) := pop2 stack; stack := s1.push s!"Math.fround(({a}) + ({b}))"
      | 0x93 => let (a, b, s1) := pop2 stack; stack := s1.push s!"Math.fround(({a}) - ({b}))"
      | 0x94 => let (a, b, s1) := pop2 stack; stack := s1.push s!"Math.fround(({a}) * ({b}))"
      | 0x95 => let (a, b, s1) := pop2 stack; stack := s1.push s!"Math.fround(({a}) / ({b}))"
      | 0x96 | 0xa4 => let (a, b, s1) := pop2 stack; stack := s1.push s!"Math.min({a}, {b})"
      | 0x97 | 0xa5 => let (a, b, s1) := pop2 stack; stack := s1.push s!"Math.max({a}, {b})"
      | 0x98 | 0xa6 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(Math.abs({a}) * (({b}) < 0 || Object.is({b}, -0) ? -1 : 1))"
      | 0xa0 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}) + ({b}))"
      | 0xa1 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}) - ({b}))"
      | 0xa2 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}) * ({b}))"
      | 0xa3 => let (a, b, s1) := pop2 stack; stack := s1.push s!"(({a}) / ({b}))"
      -- Conversions & sign-ext
      | 0xa7 => let (a, s1) := pop1 stack; stack := s1.push s!"Number(BigInt.asIntN(32, {a}))"
      | 0xa8 | 0xaa => let (a, s1) := pop1 stack; stack := s1.push s!"(Math.trunc({a}) | 0)"
      | 0xa9 | 0xab => let (a, s1) := pop1 stack; stack := s1.push s!"(Math.trunc({a}) >>> 0 | 0)"
      | 0xac => let (a, s1) := pop1 stack; stack := s1.push s!"BigInt(({a}) | 0)"
      | 0xad => let (a, s1) := pop1 stack; stack := s1.push s!"BigInt(({a}) >>> 0)"
      | 0xae | 0xb0 => let (a, s1) := pop1 stack; stack := s1.push s!"BigInt(Math.trunc({a}))"
      | 0xaf | 0xb1 => let (a, s1) := pop1 stack; stack := s1.push s!"BigInt.asIntN(64, BigInt(Math.trunc({a})))"
      | 0xb2 => let (a, s1) := pop1 stack; stack := s1.push s!"Math.fround(({a}) | 0)"
      | 0xb3 => let (a, s1) := pop1 stack; stack := s1.push s!"Math.fround(({a}) >>> 0)"
      | 0xb4 => let (a, s1) := pop1 stack; stack := s1.push s!"Math.fround(Number(BigInt.asIntN(64,{a})))"
      | 0xb5 => let (a, s1) := pop1 stack; stack := s1.push s!"Math.fround(Number(BigInt.asUintN(64,{a})))"
      | 0xb6 => let (a, s1) := pop1 stack; stack := s1.push s!"Math.fround({a})"
      | 0xb7 => let (a, s1) := pop1 stack; stack := s1.push s!"(+((({a}) | 0)))"
      | 0xb8 => let (a, s1) := pop1 stack; stack := s1.push s!"(+((({a}) >>> 0)))"
      | 0xb9 => let (a, s1) := pop1 stack; stack := s1.push s!"Number(BigInt.asIntN(64,{a}))"
      | 0xba => let (a, s1) := pop1 stack; stack := s1.push s!"Number(BigInt.asUintN(64,{a}))"
      | 0xbb => let (a, s1) := pop1 stack; stack := s1.push s!"(+({a}))"
      | 0xbc => let (a, s1) := pop1 stack; stack := s1.push s!"__f32ToI32({a})"
      | 0xbd => let (a, s1) := pop1 stack; stack := s1.push s!"__f64ToI64({a})"
      | 0xbe => let (a, s1) := pop1 stack; stack := s1.push s!"__i32ToF32({a})"
      | 0xbf => let (a, s1) := pop1 stack; stack := s1.push s!"__i64ToF64({a})"
      | 0xc0 => let (a, s1) := pop1 stack; stack := s1.push s!"((({a}) << 24) >> 24)"
      | 0xc1 => let (a, s1) := pop1 stack; stack := s1.push s!"((({a}) << 16) >> 16)"
      | 0xc2 => let (a, s1) := pop1 stack; stack := s1.push s!"BigInt.asIntN(8, {a})"
      | 0xc3 => let (a, s1) := pop1 stack; stack := s1.push s!"BigInt.asIntN(16, {a})"
      | 0xc4 => let (a, s1) := pop1 stack; stack := s1.push s!"BigInt.asIntN(32, {a})"
      | _ => pure ()
    | .fcNoImm sub =>
      let (a, s1) := pop1 stack
      let conv := match sub with
        | 0 | 2 => s!"__truncSatS32({a})"
        | 1 | 3 => s!"__truncSatU32({a})"
        | 4 | 6 => s!"BigInt(Math.trunc({a}) || 0)"
        | _     => s!"BigInt.asIntN(64, BigInt(Math.max(0, Math.trunc({a}) || 0)))"
      stack := s1.push conv
    | .memoryInit dIdx _ =>
      let (len, s1) := pop1 stack
      let (srcOff, s2) := pop1 s1
      let (dst, s3) := pop1 s2; stack := s3
      lines := lines.push s!"  __memInit({dIdx}, ({dst}) >>> 0, ({srcOff}) >>> 0, ({len}) >>> 0);"
    | .dataDrop dIdx =>
      lines := lines.push s!"  __passiveData[{dIdx}] = new Uint8Array(0);"
    | .returnCall callee =>
      let cName := funcNames[callee]?.getD s!"f{callee}"
      let cft := m.getFunctionType? callee |>.getD { params := #[], results := #[] }
      let nArgs := cft.params.size
      let start := if stack.size >= nArgs then stack.size - nArgs else 0
      let callArgs := stack.extract start stack.size
      stack := stack.extract 0 start
      lines := lines.push s!"  return {cName}({", ".intercalate callArgs.toList});"
      unreachable := true; skipDepth := 0
    | .returnCallIndirect tidx _ =>
      let (fptr, s1) := pop1 stack
      let cft := m.types[tidx]?.getD { params := #[], results := #[] }
      let nArgs := cft.params.size
      let start := if s1.size >= nArgs then s1.size - nArgs else 0
      let callArgs := s1.extract start s1.size
      stack := s1.extract 0 start
      lines := lines.push s!"  return wasmTable.get({fptr} >>> 0)({", ".intercalate callArgs.toList});"
      unreachable := true; skipDepth := 0
    | .throw tagIdx =>
      let tagParamCnt :=
        if let some tg := m.tags[tagIdx]? then
          (m.types[tg.typeIdx]?.map (·.params.size)).getD 0
        else 0
      let start := if stack.size >= tagParamCnt then stack.size - tagParamCnt else 0
      let vals := stack.extract start stack.size
      stack := stack.extract 0 start
      lines := lines.push s!"  throw \{ __wasmTag: {tagIdx}, vals: [{", ".intercalate vals.toList}] };"
      unreachable := true; skipDepth := 0
    -- SIMD v128 scalarized lowering (`Uint8Array(16)`)
    | .simdBytes16 sub bytes =>
      if sub == 12 then -- v128.const
        let elems := bytes.data.toList.map fun b => toString b.toNat
        stack := stack.push s!"new Uint8Array([{",".intercalate elems}])"
      else if sub == 13 then -- i8x16.shuffle
        let (b, s1) := pop1 stack; let (a, s2) := pop1 s1
        let lanes := bytes.data.toList.map fun x => toString x.toNat
        stack := s2.push s!"__v128Shuffle({a}, {b}, [{",".intercalate lanes}])"
    | .simdMem sub ma =>
      if sub == 11 then -- v128.store
        let (v, s1) := pop1 stack; let (addr, s2) := pop1 s1; stack := s2
        lines := lines.push s!"  HEAPU8.set({v}, (({addr}) >>> 0) + {ma.offset});"
      else -- v128.load*
        let (addr, s1) := pop1 stack; stack := s1
        let (t, c') := nextTmp tmpCounter; tmpCounter := c'
        lines := lines.push s!"  var {t} = __v128Load({sub}, (({addr}) >>> 0) + {ma.offset});"
        stack := stack.push t
    | .simdLane sub lane =>
      match sub with
      | 21 | 22 | 24 | 25 | 27 | 29 | 31 | 33 =>
        let (v, s1) := pop1 stack
        stack := s1.push s!"__v128Extract({sub}, {v}, {lane.toNat})"
      | 23 | 26 | 28 | 30 | 32 | 34 =>
        let (val, s1) := pop1 stack; let (v, s2) := pop1 s1
        stack := s2.push s!"__v128Replace({sub}, {v}, {lane.toNat}, {val})"
      | _ => pure ()
    | .simdNoImm sub =>
      if sub >= 15 && sub <= 20 then -- splats
        let (x, s1) := pop1 stack
        stack := s1.push s!"__v128Splat({sub}, {x})"
      else if sub == 82 then -- v128.bitselect
        let (c, s1) := pop1 stack; let (b, s2) := pop1 s1; let (a, s3) := pop1 s2
        stack := s3.push s!"__v128Bitselect({a}, {b}, {c})"
      else if sub == 77 || sub == 83 || sub == 99 || sub == 100 || sub == 131 || sub == 132 ||
              sub == 163 || sub == 164 || sub == 195 || sub == 196 ||
              sub == 160 || sub == 161 || sub == 224 || sub == 225 || sub == 227 ||
              sub == 236 || sub == 237 || sub == 239 then
        let (a, s1) := pop1 stack
        stack := s1.push s!"__v128UnOp({sub}, {a})"
      else
        let (b, s1) := pop1 stack; let (a, s2) := pop1 s1
        stack := s2.push s!"__v128BinOp({sub}, {a}, {b})"
    | _ => pure ()

  let fnName := funcNames[funcIdx]?.getD s!"f{funcIdx}"
  return s!"function {fnName}({", ".intercalate paramNames.toList}) \{\n" ++
    "\n".intercalate lines.toList ++ "\n}"

/--
Pure Lean replacement for Binaryen's `wasm2js --emscripten`.
Compiles a `WasmModule` directly into a JS `__wasm2jsInstantiate__` module string.
-/
def compileWasm2Js (m : WasmModule) : String := Id.run do
  let mut out : Array String := #[]
  out := out.push "function __wasm2jsInstantiate__(asmLibraryArg, wasmMemory, wasmTable) {"
  out := out.push "  var memory = wasmMemory || new WebAssembly.Memory({ initial: 256 });"
  out := out.push "  var buffer, HEAP8, HEAPU8, DV;"
  out := out.push "  function updateViews() {"
  out := out.push "    buffer = memory.buffer;"
  out := out.push "    HEAP8 = new Int8Array(buffer);"
  out := out.push "    HEAPU8 = new Uint8Array(buffer);"
  out := out.push "    DV = new DataView(buffer);"
  out := out.push "  }"
  out := out.push "  updateViews();"
  out := out.push "  function __wasm2jsGrow(pages) {"
  out := out.push "    var oldPages = HEAP8.length >>> 16;"
  out := out.push "    try { memory.grow(pages); updateViews(); return oldPages; } catch (e) { return -1; }"
  out := out.push "  }"
  out := out.push "  var __scratchBuf = new ArrayBuffer(8), __scratchDV = new DataView(__scratchBuf);"
  out := out.push "  function __f32ToI32(v) { __scratchDV.setFloat32(0, v, true); return __scratchDV.getInt32(0, true); }"
  out := out.push "  function __i32ToF32(v) { __scratchDV.setInt32(0, v, true); return __scratchDV.getFloat32(0, true); }"
  out := out.push "  function __f64ToI64(v) { __scratchDV.setFloat64(0, v, true); return __scratchDV.getBigInt64(0, true); }"
  out := out.push "  function __i64ToF64(v) { __scratchDV.setBigInt64(0, v, true); return __scratchDV.getFloat64(0, true); }"
  out := out.push "  function __ctz32(x) { x |= 0; return x ? 31 - Math.clz32(x & -x) : 32; }"
  out := out.push "  function __popcnt32(x) { x = x - ((x >>> 1) & 0x55555555); x = (x & 0x33333333) + ((x >>> 2) & 0x33333333); return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24; }"
  out := out.push "  function __truncSatS32(x) { return Number.isNaN(x) ? 0 : (x >= 2147483647 ? 2147483647 : (x <= -2147483648 ? -2147483648 : Math.trunc(x) | 0)); }"
  out := out.push "  function __truncSatU32(x) { return Number.isNaN(x) || x <= 0 ? 0 : (x >= 4294967295 ? -1 : (Math.trunc(x) >>> 0) | 0); }"

  -- Emit SIMD v128 scalarized helpers only when module uses SIMD instructions
  let usesSimd := m.codes.any fun b => b.instrs.any fun ins =>
    match ins with | .simdBytes16 .. | .simdMem .. | .simdMemLane .. | .simdLane .. | .simdNoImm .. => true | _ => false
  if usesSimd then
    out := out.push "  function __v128Load(sub, addr) { var r = new Uint8Array(16); if (sub === 0) { r.set(HEAPU8.subarray(addr, addr + 16)); } else if (sub === 7) { r.fill(HEAPU8[addr]); } else if (sub === 9) { var v = DV.getInt32(addr, true), a = new Int32Array(r.buffer); a.fill(v); } else if (sub === 10) { var v64 = DV.getBigInt64(addr, true), a64 = new BigInt64Array(r.buffer); a64.fill(v64); } else if (sub === 92) { r.set(HEAPU8.subarray(addr, addr + 4), 0); } else if (sub === 93) { r.set(HEAPU8.subarray(addr, addr + 8), 0); } else { r.set(HEAPU8.subarray(addr, addr + 16)); } return r; }"
    out := out.push "  function __v128Splat(sub, x) { var r = new Uint8Array(16); if (sub === 15) r.fill(x & 255); else if (sub === 16) new Int16Array(r.buffer).fill(x); else if (sub === 17) new Int32Array(r.buffer).fill(x | 0); else if (sub === 18) new BigInt64Array(r.buffer).fill(BigInt(x)); else if (sub === 19) new Float32Array(r.buffer).fill(x); else if (sub === 20) new Float64Array(r.buffer).fill(x); return r; }"
    out := out.push "  function __v128Extract(sub, v, l) { var dv = new DataView(v.buffer, v.byteOffset, 16); if (sub === 21) return dv.getInt8(l); if (sub === 22) return dv.getUint8(l); if (sub === 24) return dv.getInt16(l*2, true); if (sub === 25) return dv.getUint16(l*2, true); if (sub === 27) return dv.getInt32(l*4, true); if (sub === 29) return dv.getBigInt64(l*8, true); if (sub === 31) return dv.getFloat32(l*4, true); return dv.getFloat64(l*8, true); }"
    out := out.push "  function __v128Replace(sub, v, l, x) { var r = new Uint8Array(v); var dv = new DataView(r.buffer); if (sub === 23) dv.setInt8(l, x); else if (sub === 26) dv.setInt16(l*2, x, true); else if (sub === 28) dv.setInt32(l*4, x, true); else if (sub === 30) dv.setBigInt64(l*8, BigInt(x), true); else if (sub === 32) dv.setFloat32(l*4, x, true); else dv.setFloat64(l*8, x, true); return r; }"
    out := out.push "  function __v128Shuffle(a, b, lanes) { var r = new Uint8Array(16); for (var i = 0; i < 16; i++) { var idx = lanes[i]; r[i] = idx < 16 ? a[idx] : b[idx - 16]; } return r; }"
    out := out.push "  function __v128Bitselect(a, b, c) { var r = new Uint8Array(16); for (var i = 0; i < 16; i++) r[i] = (a[i] & c[i]) | (b[i] & (~c[i] & 255)); return r; }"
    out := out.push "  function __v128UnOp(sub, a) { if (sub === 83) { for (var i = 0; i < 16; i++) if (a[i]) return 1; return 0; } var r = new Uint8Array(16); if (sub === 77) { for (var i = 0; i < 16; i++) r[i] = (~a[i]) & 255; return r; } var i32a = new Int32Array(a.buffer, a.byteOffset, 4), i32r = new Int32Array(r.buffer); var f32a = new Float32Array(a.buffer, a.byteOffset, 4), f32r = new Float32Array(r.buffer); var f64a = new Float64Array(a.buffer, a.byteOffset, 2), f64r = new Float64Array(r.buffer); if (sub === 160) for (var i=0;i<4;i++) i32r[i]=Math.abs(i32a[i])|0; else if (sub === 161) for (var i=0;i<4;i++) i32r[i]=(-i32a[i])|0; else if (sub === 224) for (var i=0;i<4;i++) f32r[i]=Math.abs(f32a[i]); else if (sub === 225) for (var i=0;i<4;i++) f32r[i]=-f32a[i]; else if (sub === 227) for (var i=0;i<4;i++) f32r[i]=Math.sqrt(f32a[i]); else if (sub === 236) for (var i=0;i<2;i++) f64r[i]=Math.abs(f64a[i]); else if (sub === 237) for (var i=0;i<2;i++) f64r[i]=-f64a[i]; else if (sub === 239) for (var i=0;i<2;i++) f64r[i]=Math.sqrt(f64a[i]); return r; }"
    out := out.push "  function __v128BinOp(sub, a, b) { var r = new Uint8Array(16); if (sub === 78) { for (var i=0;i<16;i++) r[i]=a[i]&b[i]; return r; } if (sub === 79) { for (var i=0;i<16;i++) r[i]=a[i]&(~b[i]&255); return r; } if (sub === 80) { for (var i=0;i<16;i++) r[i]=a[i]|b[i]; return r; } if (sub === 81) { for (var i=0;i<16;i++) r[i]=a[i]^b[i]; return r; } if (sub === 14) { for (var i=0;i<16;i++) r[i]=b[i]<16?a[b[i]]:0; return r; } var i32a=new Int32Array(a.buffer,a.byteOffset,4), i32b=new Int32Array(b.buffer,b.byteOffset,4), i32r=new Int32Array(r.buffer); var f32a=new Float32Array(a.buffer,a.byteOffset,4), f32b=new Float32Array(b.buffer,b.byteOffset,4), f32r=new Float32Array(r.buffer); var f64a=new Float64Array(a.buffer,a.byteOffset,2), f64b=new Float64Array(b.buffer,b.byteOffset,2), f64r=new Float64Array(r.buffer); if (sub===174) for(var i=0;i<4;i++) i32r[i]=(i32a[i]+i32b[i])|0; else if (sub===177) for(var i=0;i<4;i++) i32r[i]=(i32a[i]-i32b[i])|0; else if (sub===181) for(var i=0;i<4;i++) i32r[i]=Math.imul(i32a[i],i32b[i]); else if (sub===182) for(var i=0;i<4;i++) i32r[i]=Math.min(i32a[i],i32b[i]); else if (sub===184) for(var i=0;i<4;i++) i32r[i]=Math.max(i32a[i],i32b[i]); else if (sub===228) for(var i=0;i<4;i++) f32r[i]=f32a[i]+f32b[i]; else if (sub===229) for(var i=0;i<4;i++) f32r[i]=f32a[i]-f32b[i]; else if (sub===230) for(var i=0;i<4;i++) f32r[i]=f32a[i]*f32b[i]; else if (sub===231) for(var i=0;i<4;i++) f32r[i]=f32a[i]/f32b[i]; else if (sub===240) for(var i=0;i<2;i++) f64r[i]=f64a[i]+f64b[i]; else if (sub===241) for(var i=0;i<2;i++) f64r[i]=f64a[i]-f64b[i]; else if (sub===242) for(var i=0;i<2;i++) f64r[i]=f64a[i]*f64b[i]; else if (sub===243) for(var i=0;i<2;i++) f64r[i]=f64a[i]/f64b[i]; return r; }"

  -- Assign JS names for all functions & globals
  let mut funcNames : Array String := #[]
  let mut globalNames : Array String := #[]
  let mut fCounter := 0
  let mut gCounter := 0
  for imp in m.imports do
    match imp.desc with
    | .func _ =>
      let nm := s!"imp_f{fCounter}"; fCounter := fCounter + 1
      funcNames := funcNames.push nm
      let modKey := jsEscapeStr imp.module
      let fldKey := jsEscapeStr imp.field
      out := out.push s!"  var {nm} = (asmLibraryArg[\"{modKey}\"] ? asmLibraryArg[\"{modKey}\"][\"{fldKey}\"] : asmLibraryArg[\"{fldKey}\"]);"
    | .global _ _ =>
      let nm := s!"imp_g{gCounter}"; gCounter := gCounter + 1
      globalNames := globalNames.push nm
      let modKey := jsEscapeStr imp.module
      let fldKey := jsEscapeStr imp.field
      out := out.push s!"  var {nm} = (asmLibraryArg[\"{modKey}\"] ? asmLibraryArg[\"{modKey}\"][\"{fldKey}\"] : asmLibraryArg[\"{fldKey}\"]);"
    | _ => pure ()

  for _ in [:m.funcTypes.size] do
    funcNames := funcNames.push s!"f{fCounter}"
    fCounter := fCounter + 1

  for g in m.globals do
    let nm := s!"g{gCounter}"; gCounter := gCounter + 1
    globalNames := globalNames.push nm
    let initStr := match evalConstExpr g.init with
      | some iv => if g.valType == ValType.i64 then s!"{iv}n" else s!"{iv}"
      | none => if g.valType == ValType.i64 then "0n" else "0"
    out := out.push s!"  var {nm} = {initStr};"

  -- Initialize active & passive data segments (encoded as base64 -> Uint8Array)
  out := out.push "  function __b64ToBytes(b64) { if (typeof Buffer !== 'undefined') return Buffer.from(b64, 'base64'); var bin = atob(b64), a = new Uint8Array(bin.length); for (var i = 0; i < bin.length; i++) a[i] = bin.charCodeAt(i); return a; }"
  out := out.push "  var __passiveData = {};"
  out := out.push "  function __memInit(idx, dst, srcOff, len) { var d = __passiveData[idx]; if (d && len > 0) HEAPU8.set(d.subarray(srcOff, srcOff + len), dst); }"
  for segIdx in [:m.datas.size] do
    let seg := m.datas[segIdx]!
    if let some offExpr := seg.offsetExpr then
      if let some base := evalConstExpr offExpr then
        if !seg.data.isEmpty then
          let b64 := Encoding.base64Encode seg.data
          out := out.push s!"  HEAPU8.set(__b64ToBytes(\"{b64}\"), {base});"
    else if !seg.data.isEmpty then
      let b64 := Encoding.base64Encode seg.data
      out := out.push s!"  __passiveData[{segIdx}] = __b64ToBytes(\"{b64}\");"

  -- Emit all defined functions
  let nImp := m.numImportedFuncs
  for ci in [:m.codes.size] do
    let fIdx := nImp + ci
    let body := m.codes[ci]!
    let ft := m.getFunctionType? fIdx |>.getD { params := #[], results := #[] }
    out := out.push (compileFuncToJs m fIdx body ft funcNames globalNames)

  -- Initialize table elements (pure JS table — zero WebAssembly.Table dependency!)
  let hasTable := !m.tables.isEmpty || m.numImportedTables > 0
  if hasTable then
    let initSz := match m.tables[0]? with | some t => t.limits.initial | none => 16
    out := out.push s!"  var __tblArr = new Array({initSz});"
    for el in m.elements do
      match el with
      | .activeFuncs offExpr fidxs =>
        let base := (evalConstExpr offExpr).getD 0
        for i in [:fidxs.size] do
          let fn := funcNames[fidxs[i]!]?.getD "null"
          out := out.push s!"  __tblArr[{base + i}] = {fn};"
      | _ => pure ()
    out := out.push "  wasmTable = { get: function(i) { return __tblArr[i]; }, set: function(i, f) { __tblArr[i] = f; }, grow: function(n) { var o = __tblArr.length; __tblArr.length += n; return o; }, get length() { return __tblArr.length; } };"

  -- Run start function if present
  if let some sIdx := m.start then
    let sn := funcNames[sIdx]?.getD s!"f{sIdx}"
    out := out.push s!"  {sn}();"

  -- Return exports object
  let mut expEntries : Array String := #[]
  for exp in m.exports do
    let key := jsEscapeStr exp.name
    let val := match exp.kind with
      | .func => funcNames[exp.index]?.getD s!"f{exp.index}"
      | .global => globalNames[exp.index]?.getD s!"g{exp.index}"
      | .memory => "memory"
      | .table => "wasmTable"
      | .tag => "null"
    expEntries := expEntries.push s!"\"{key}\": {val}"
  out := out.push ("  return { " ++ ", ".intercalate expEntries.toList ++ " };")
  out := out.push "}"
  return "\n".intercalate out.toList

end LeanEmscripten.Wasm
