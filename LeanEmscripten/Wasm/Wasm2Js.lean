import Std.Data.HashMap
import LeanEmscripten.Encoding.Base64
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Metadata

namespace LeanEmscripten.Wasm

private def jsEscapeStr (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n" |>.replace "\r" "\\r"

/-- Look up parameter count of a Wasm tag (imported or defined). -/
private def w2jTagParamCount (m : WasmModule) (tagIdx : Nat) : Nat := Id.run do
  let mut idx : Nat := 0
  for imp in m.imports do
    if let .tag tt := imp.desc then
      if idx == tagIdx then
        return (m.types[tt.typeIdx]?.map (·.params.size)).getD 0
      idx := idx + 1
  let defIdx := tagIdx - idx
  if let some tt := m.tags[defIdx]? then
    return (m.types[tt.typeIdx]?.map (·.params.size)).getD 0
  return 0

/-- Resolved `try_table` catch target for JS emission. -/
private structure W2JTryTableCatch where
  kind      : UInt8 -- 0=catch, 1=catch_ref, 2=catch_all, 3=catch_all_ref
  tagIdx?   : Option Nat
  target    : Option (String × Bool × Array String) -- `none` => function return
  deriving Inhabited

/-- Structured JS control-flow frame for `Wasm2Js`. -/
private structure W2JFrame where
  lbl           : String
  kind          : Nat -- 1=block, 2=loop, 3=if, 4=tryLegacy, 5=tryTable
  resTmps       : Array String
  savedStackLen : Nat
  exnVar        : String := ""
  inCatch       : Bool := false
  hadCatchAll   : Bool := false
  ttCatches     : Array W2JTryTableCatch := #[]
  deriving Inhabited

/-- Pure `local.tee` emission step for `Wasm2Js`: materializes `v` into an immutable fresh temporary
`t{tmpCounter}` before assigning `l{li} = t{tmpCounter}`, returning `(stmts, pushedExpr, nextCounter)`.
Because `pushedExpr` is never the mutable local `l{li}`, subsequent `local.set`/`local.tee` cannot
alias lazy stack expressions. -/
def emitLocalTeeStep (li : Nat) (v : String) (tmpCounter : Nat) : Array String × String × Nat :=
  let t := s!"t{tmpCounter}"
  (#[s!"  var {t} = {v};", s!"  l{li} = {t};"], t, tmpCounter + 1)

/--
Compile a single WebAssembly function body into a JavaScript function body using a
typed operand stack + structured control-flow label lowering (handles `block`, `loop`,
`if`/`else`/`end`, `br`, `br_if`, `br_table`, `return`, `call`, `call_indirect`,
tail calls, Wasm EH (`try`/`catch`/`catch_all`/`delegate`/`rethrow`/`try_table`/`throw`/`throw_ref`),
all i32/i64/f32/f64 arithmetic, Memory64 BigInt addressing, bulk memory, sign-ext,
saturating trunc, tables/refs, and complete SIMD128 `v128` scalarization).
-/
private def compileFuncToJs (m : WasmModule) (funcIdx : Nat) (body : FuncBody)
    (ft : FuncType) (funcNames : Array String) (globalNames : Array String)
    (memIs64 : Bool) (tbl64 : Nat → Bool) : String := Id.run do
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
      let z := match ld.valType with
        | .i64 => "0n"
        | .v128 => "new Uint8Array(16)"
        | .funcref | .externref | .exnref | .ref _ _ => "null"
        | _ => "0"
      localInits := localInits.push s!"var l{lIdx} = {z};"
      lIdx := lIdx + 1

  -- Cast incoming params to JS representation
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
  let mut frames : Array W2JFrame := #[]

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

  let popN (s : Array String) (n : Nat) : Array String × Array String :=
    let start := if s.size >= n then s.size - n else 0
    (s.extract start s.size, s.extract 0 start)

  let blockResultTypes (bt : BlockType) : Array ValType :=
    match bt with
    | .empty => #[]
    | .valType .void => #[]
    | .valType vt => #[vt]
    | .typeIdx tidx =>
      match m.types[tidx]? with
      | some bft => bft.results
      | none => #[]

  let defaultValFor : ValType → String
    | .i64 => "0n"
    | .v128 => "new Uint8Array(16)"
    | .funcref | .externref | .exnref | .ref _ _ => "null"
    | _ => "0"

  let getTargetFrame (depth : Nat) (fs : Array W2JFrame) : Option W2JFrame :=
    if depth < fs.size then some fs[fs.size - 1 - depth]! else none

  let memIdxExpr (p : String) : String :=
    if memIs64 then s!"Number({p})" else s!"(({p}) >>> 0)"

  let memAddrExpr (p : String) (off : Nat) : String :=
    let base := memIdxExpr p
    if off == 0 then base else s!"(({base}) + {off})"

  let tblIdxExpr (tIdx : Nat) (p : String) : String :=
    if tbl64 tIdx then s!"Number({p})" else s!"(({p}) >>> 0)"

  let emitTryTableCatchBlock (exnVar : String) (catches : Array W2JTryTableCatch) : Array String := Id.run do
    let mut ls : Array String := #[s!"  } catch ({exnVar}) \{"]
    for c in catches do
      let cond := match c.kind with
        | 0 | 1 => s!"{exnVar} && {exnVar}.__wasmTag === {c.tagIdx?.getD 0}"
        | _ => "true"
      let mut bodyParts : Array String := #[]
      let payloadVals : Array String := match c.kind with
        | 0 =>
          let n := w2jTagParamCount m (c.tagIdx?.getD 0)
          (Array.range n).map fun i => s!"{exnVar}.vals[{i}]"
        | 1 =>
          let n := w2jTagParamCount m (c.tagIdx?.getD 0)
          ((Array.range n).map fun i => s!"{exnVar}.vals[{i}]").push exnVar
        | 2 => #[]
        | _ => #[exnVar]
      match c.target with
      | some (lbl, isLoop, rTmps) =>
        if !isLoop then
          for i in [:min rTmps.size payloadVals.size] do
            bodyParts := bodyParts.push s!"{rTmps[i]!} = {payloadVals[i]!};"
        let kw := if isLoop then "continue" else "break"
        bodyParts := bodyParts.push s!"{kw} {lbl};"
      | none =>
        if !payloadVals.isEmpty then
          bodyParts := bodyParts.push s!"return {payloadVals[0]!};"
        else
          bodyParts := bodyParts.push "return;"
      ls := ls.push s!"    if ({cond}) \{ {" ".intercalate bodyParts.toList} }"
    ls := ls.push s!"    throw {exnVar};"
    ls := ls.push "  }"
    return ls

  let closeFrame (f : W2JFrame) : Array String :=
    match f.kind with
    | 2 => #["    break; }"]
    | 4 =>
      if f.inCatch then
        if f.hadCatchAll then #["    }", "  }"]
        else #[s!"    } else \{ throw {f.exnVar}; }", "  }"]
      else
        #["  } finally {}"]
    | 5 => emitTryTableCatchBlock f.exnVar f.ttCatches
    | _ => #["  }"]

  let mut unreachable := false
  let mut skipDepth : Nat := 0

  for idx in [:body.instrs.size] do
    let ins := body.instrs[idx]!
    let isFinalEnd := idx + 1 == body.instrs.size && frames.isEmpty

    if unreachable then
      match ins with
      | .block _ | .loop _ | .«if» _ | .tryLegacy _ | .tryTable _ _ =>
        skipDepth := skipDepth + 1
        continue
      | .simple 0x05 => -- else
        if skipDepth == 0 then
          unreachable := false
          if let some f := frames.back? then
            stack := stack.extract 0 f.savedStackLen
          lines := lines.push "  } else {"
        continue
      | .catchLegacy _ | .simple 0x19 => -- catch / catch_all inside unreachable tryLegacy
        if skipDepth == 0 then
          -- Fall through to normal catch handling below!
          pure ()
        else
          continue
      | .delegate _ =>
        if skipDepth > 0 then
          skipDepth := skipDepth - 1
          continue
        -- Fall through to normal delegate handling below!
      | .simple 0x0b => -- end
        if skipDepth > 0 then
          skipDepth := skipDepth - 1
          continue
        unreachable := false
        if !isFinalEnd then
          if let some f := frames.back? then
            frames := frames.pop
            stack := stack.extract 0 f.savedStackLen
            lines := lines ++ closeFrame f
            for rt in f.resTmps do
              stack := stack.push rt
        continue
      | _ =>
        continue

    match ins with
    | .simple 0x00 => -- unreachable
      lines := lines.push "  throw new WebAssembly.RuntimeError('unreachable');"
      unreachable := true; skipDepth := 0
    | .simple 0x01 => pure () -- nop
    | .block bt =>
      let lbl := s!"L{lblCounter}"; lblCounter := lblCounter + 1
      let rTypes := blockResultTypes bt
      let mut resTmps : Array String := #[]
      for rt in rTypes do
        let (t, c') := nextTmp tmpCounter; tmpCounter := c'
        lines := lines.push s!"  var {t} = {defaultValFor rt};"
        resTmps := resTmps.push t
      lines := lines.push s!"  {lbl}: \{"
      frames := frames.push { lbl, kind := 1, resTmps, savedStackLen := stack.size }
    | .loop bt =>
      let lbl := s!"L{lblCounter}"; lblCounter := lblCounter + 1
      let rTypes := blockResultTypes bt
      let mut resTmps : Array String := #[]
      for rt in rTypes do
        let (t, c') := nextTmp tmpCounter; tmpCounter := c'
        lines := lines.push s!"  var {t} = {defaultValFor rt};"
        resTmps := resTmps.push t
      lines := lines.push s!"  {lbl}: while (1) \{"
      frames := frames.push { lbl, kind := 2, resTmps, savedStackLen := stack.size }
    | .«if» bt =>
      let (cond, s1) := pop1 stack; stack := s1
      let lbl := s!"L{lblCounter}"; lblCounter := lblCounter + 1
      let rTypes := blockResultTypes bt
      let mut resTmps : Array String := #[]
      for rt in rTypes do
        let (t, c') := nextTmp tmpCounter; tmpCounter := c'
        lines := lines.push s!"  var {t} = {defaultValFor rt};"
        resTmps := resTmps.push t
      lines := lines.push s!"  {lbl}: if ({cond}) \{"
      frames := frames.push { lbl, kind := 3, resTmps, savedStackLen := stack.size }
    | .tryLegacy bt =>
      let lbl := s!"L{lblCounter}"; lblCounter := lblCounter + 1
      let exnVar := s!"__exn{lblCounter}"
      let rTypes := blockResultTypes bt
      let mut resTmps : Array String := #[]
      for rt in rTypes do
        let (t, c') := nextTmp tmpCounter; tmpCounter := c'
        lines := lines.push s!"  var {t} = {defaultValFor rt};"
        resTmps := resTmps.push t
      lines := lines.push s!"  {lbl}: try \{"
      frames := frames.push { lbl, kind := 4, resTmps, savedStackLen := stack.size, exnVar }
    | .tryTable bt catches =>
      let lbl := s!"L{lblCounter}"; lblCounter := lblCounter + 1
      let exnVar := s!"__exn{lblCounter}"
      let rTypes := blockResultTypes bt
      let mut resTmps : Array String := #[]
      for rt in rTypes do
        let (t, c') := nextTmp tmpCounter; tmpCounter := c'
        lines := lines.push s!"  var {t} = {defaultValFor rt};"
        resTmps := resTmps.push t
      let mut resolved : Array W2JTryTableCatch := Array.mkEmpty catches.size
      for c in catches do
        let (kindByte, tagOpt, depth) : UInt8 × Option Nat × Nat :=
          match c with
          | .catch t l     => (0, some t, l)
          | .catchRef t l  => (1, some t, l)
          | .catchAll l    => (2, none, l)
          | .catchAllRef l => (3, none, l)
        let tgt := (getTargetFrame depth frames).map fun tf => (tf.lbl, tf.kind == 2, tf.resTmps)
        resolved := resolved.push { kind := kindByte, tagIdx? := tagOpt, target := tgt }
      lines := lines.push s!"  {lbl}: try \{"
      frames := frames.push { lbl, kind := 5, resTmps, savedStackLen := stack.size, exnVar, ttCatches := resolved }
    | .catchLegacy tagIdx =>
      if let some f := frames.back? then
        if !unreachable && !f.resTmps.isEmpty then
          let (vals, s1) := popN stack f.resTmps.size; stack := s1
          for i in [:min f.resTmps.size vals.size] do
            lines := lines.push s!"    {f.resTmps[i]!} = {vals[i]!};"
        stack := stack.extract 0 f.savedStackLen
        if !f.inCatch then
          lines := lines.push s!"  } catch ({f.exnVar}) \{"
          lines := lines.push s!"    if ({f.exnVar} && {f.exnVar}.__wasmTag === {tagIdx}) \{"
        else
          lines := lines.push s!"    } else if ({f.exnVar} && {f.exnVar}.__wasmTag === {tagIdx}) \{"
        let nParams := w2jTagParamCount m tagIdx
        for pi in [:nParams] do
          stack := stack.push s!"{f.exnVar}.vals[{pi}]"
        frames := frames.set! (frames.size - 1) { f with inCatch := true }
        unreachable := false; skipDepth := 0
    | .simple 0x19 => -- catch_all
      if let some f := frames.back? then
        if !unreachable && !f.resTmps.isEmpty then
          let (vals, s1) := popN stack f.resTmps.size; stack := s1
          for i in [:min f.resTmps.size vals.size] do
            lines := lines.push s!"    {f.resTmps[i]!} = {vals[i]!};"
        stack := stack.extract 0 f.savedStackLen
        if !f.inCatch then
          lines := lines.push s!"  } catch ({f.exnVar}) \{"
          lines := lines.push "    if (true) {"
        else
          lines := lines.push "    } else {"
        frames := frames.set! (frames.size - 1) { f with inCatch := true, hadCatchAll := true }
        unreachable := false; skipDepth := 0
    | .delegate _ =>
      if let some f := frames.back? then
        if !unreachable && !f.resTmps.isEmpty then
          let (vals, s1) := popN stack f.resTmps.size; stack := s1
          for i in [:min f.resTmps.size vals.size] do
            lines := lines.push s!"    {f.resTmps[i]!} = {vals[i]!};"
        frames := frames.pop
        stack := stack.extract 0 f.savedStackLen
        lines := lines.push "  } finally {}"
        for rt in f.resTmps do
          stack := stack.push rt
        unreachable := false; skipDepth := 0
    | .rethrow depth =>
      let exnV := match getTargetFrame depth frames with
        | some tf => if tf.exnVar.isEmpty then "new Error('rethrow')" else tf.exnVar
        | none => "new Error('rethrow')"
      lines := lines.push s!"  throw {exnV};"
      unreachable := true; skipDepth := 0
    | .simple 0x0a => -- throw_ref
      let (exn, s1) := pop1 stack; stack := s1
      lines := lines.push s!"  throw {exn};"
      unreachable := true; skipDepth := 0
    | .simple 0x05 => -- else
      if let some f := frames.back? then
        if !f.resTmps.isEmpty then
          let (vals, s1) := popN stack f.resTmps.size; stack := s1
          for i in [:min f.resTmps.size vals.size] do
            lines := lines.push s!"    {f.resTmps[i]!} = {vals[i]!};"
        stack := stack.extract 0 f.savedStackLen
      lines := lines.push "  } else {"
    | .simple 0x0b => -- end
      if isFinalEnd then
        if !ft.results.isEmpty then
          let (v, _) := pop1 stack
          lines := lines.push s!"  return {v};"
      else if let some f := frames.back? then
        frames := frames.pop
        if !f.resTmps.isEmpty then
          let (vals, s1) := popN stack f.resTmps.size; stack := s1
          for i in [:min f.resTmps.size vals.size] do
            lines := lines.push s!"    {f.resTmps[i]!} = {vals[i]!};"
        stack := stack.extract 0 f.savedStackLen
        lines := lines ++ closeFrame f
        for rt in f.resTmps do
          stack := stack.push rt
    | .br depth =>
      match getTargetFrame depth frames with
      | some tf =>
        let isLoop := tf.kind == 2
        if !isLoop && !tf.resTmps.isEmpty then
          let (vals, s1) := popN stack tf.resTmps.size; stack := s1
          for i in [:min tf.resTmps.size vals.size] do
            lines := lines.push s!"  {tf.resTmps[i]!} = {vals[i]!};"
        let kw := if isLoop then "continue" else "break"
        lines := lines.push s!"  {kw} {tf.lbl};"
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
      | some tf =>
        let isLoop := tf.kind == 2
        let kw := if isLoop then "continue" else "break"
        if !isLoop && !tf.resTmps.isEmpty then
          let start := if stack.size >= tf.resTmps.size then stack.size - tf.resTmps.size else 0
          let topVals := stack.extract start stack.size
          let mut assigns : Array String := #[]
          for i in [:min tf.resTmps.size topVals.size] do
            assigns := assigns.push s!"{tf.resTmps[i]!} = {topVals[i]!};"
          lines := lines.push s!"  if ({cond}) \{ {" ".intercalate assigns.toList} {kw} {tf.lbl}; }"
        else
          lines := lines.push s!"  if ({cond}) {kw} {tf.lbl};"
      | none =>
        if !ft.results.isEmpty then
          let topV := stack.back?.getD "0"
          lines := lines.push s!"  if ({cond}) return {topV};"
        else
          lines := lines.push s!"  if ({cond}) return;"
    | .brTable targets defTgt =>
      let (sel, s1) := pop1 stack; stack := s1
      let jumpStmt (d : Nat) : String := Id.run do
        match getTargetFrame d frames with
        | some tf =>
          let isLoop := tf.kind == 2
          let kw := if isLoop then "continue" else "break"
          if !isLoop && !tf.resTmps.isEmpty then
            let start := if stack.size >= tf.resTmps.size then stack.size - tf.resTmps.size else 0
            let topVals := stack.extract start stack.size
            let mut assigns : Array String := #[]
            for i in [:min tf.resTmps.size topVals.size] do
              assigns := assigns.push s!"{tf.resTmps[i]!} = {topVals[i]!};"
            return s!"\{ {" ".intercalate assigns.toList} {kw} {tf.lbl}; }"
          else
            return s!"{kw} {tf.lbl};"
        | none =>
          return if !ft.results.isEmpty then s!"return {stack.back?.getD "0"};" else "return;"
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
      let (callArgs, sRest) := popN stack cft.params.size
      stack := sRest
      let callExpr := s!"{cName}({", ".intercalate callArgs.toList})"
      if cft.results.isEmpty then
        lines := lines.push s!"  {callExpr};"
      else
        let (t, c') := nextTmp tmpCounter; tmpCounter := c'
        lines := lines.push s!"  var {t} = {callExpr};"
        stack := stack.push t
    | .callIndirect tidx tblIdx =>
      let (fptr, s1) := pop1 stack
      let cft := m.types[tidx]?.getD { params := #[], results := #[] }
      let (callArgs, sRest) := popN s1 cft.params.size
      stack := sRest
      let callExpr := s!"wasmTable.get({tblIdxExpr tblIdx fptr})({", ".intercalate callArgs.toList})"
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
      let (stmts, pushed, c') := emitLocalTeeStep li v tmpCounter
      tmpCounter := c'
      lines := lines ++ stmts
      stack := s1.push pushed
    | .globalGet gi =>
      let gName := globalNames[gi]?.getD s!"g{gi}"
      let (t, c') := nextTmp tmpCounter; tmpCounter := c'
      lines := lines.push s!"  var {t} = {gName};"
      stack := stack.push t
    | .globalSet gi =>
      let gName := globalNames[gi]?.getD s!"g{gi}"
      let (v, s1) := pop1 stack; stack := s1
      lines := lines.push s!"  {gName} = {v};"
    | .tableGet tIdx =>
      let (i, s1) := pop1 stack; stack := s1
      let (t, c') := nextTmp tmpCounter; tmpCounter := c'
      lines := lines.push s!"  var {t} = wasmTable.get({tblIdxExpr tIdx i});"
      stack := stack.push t
    | .tableSet tIdx =>
      let (v, s1) := pop1 stack
      let (i, s2) := pop1 s1; stack := s2
      lines := lines.push s!"  wasmTable.set({tblIdxExpr tIdx i}, {v});"
    | .tableSize tIdx =>
      stack := stack.push (if tbl64 tIdx then "BigInt(wasmTable.length)" else "(wasmTable.length | 0)")
    | .tableGrow tIdx =>
      let (n, s1) := pop1 stack
      let (initV, s2) := pop1 s1; stack := s2
      let (t, c') := nextTmp tmpCounter; tmpCounter := c'
      let growExpr := if tbl64 tIdx then s!"BigInt(wasmTable.grow(Number({n}), {initV}))" else s!"wasmTable.grow({n} | 0, {initV})"
      lines := lines.push s!"  var {t} = {growExpr};"
      stack := stack.push t
    | .tableFill tIdx =>
      let (n, s1) := pop1 stack
      let (v, s2) := pop1 s1
      let (i, s3) := pop1 s2; stack := s3
      lines := lines.push s!"  for (var __ti = 0; __ti < ({tblIdxExpr tIdx n}); __ti++) wasmTable.set(({tblIdxExpr tIdx i}) + __ti, {v});"
    | .tableCopy dstT srcT =>
      let (n, s1) := pop1 stack
      let (s, s2) := pop1 s1
      let (d, s3) := pop1 s2; stack := s3
      let nExpr := if tbl64 dstT && tbl64 srcT then s!"Number({n})" else s!"(({n}) >>> 0)"
      lines := lines.push s!"  for (var __ti = 0; __ti < ({nExpr}); __ti++) wasmTable.set(({tblIdxExpr dstT d}) + __ti, wasmTable.get(({tblIdxExpr srcT s}) + __ti));"
    | .refNull _ =>
      stack := emitPush stack "null"
    | .refFunc fIdx =>
      let fn := funcNames[fIdx]?.getD s!"f{fIdx}"
      stack := emitPush stack fn
    | .i32Const v => stack := emitPush stack s!"({Int32.ofInt v})"
    | .i64Const v => stack := emitPush stack s!"({Int64.ofInt v}n)"
    | .f32Const bits =>
      let f := Float32.ofBits bits
      stack := emitPush stack s!"Math.fround({f})"
    | .f64Const bits =>
      let f := Float.ofBits bits
      stack := emitPush stack s!"({f})"
    | .memorySize _ =>
      stack := stack.push (if memIs64 then "BigInt(HEAP8.length >>> 16)" else "(HEAP8.length >>> 16)")
    | .memoryGrow _ =>
      let (delta, s1) := pop1 stack; stack := s1
      let (t, c') := nextTmp tmpCounter; tmpCounter := c'
      if memIs64 then
        lines := lines.push s!"  var {t} = BigInt(__wasm2jsGrow(Number({delta})));"
      else
        lines := lines.push s!"  var {t} = __wasm2jsGrow({delta} | 0);"
      stack := stack.push t
    | .memoryCopy _ _ =>
      let (len, s1) := pop1 stack
      let (src, s2) := pop1 s1
      let (dst, s3) := pop1 s2; stack := s3
      let dE := memIdxExpr dst
      let sE := memIdxExpr src
      let lE := memIdxExpr len
      lines := lines.push s!"  HEAPU8.copyWithin({dE}, {sE}, ({sE}) + ({lE}));"
    | .memoryFill _ =>
      let (len, s1) := pop1 stack
      let (val, s2) := pop1 s1
      let (dst, s3) := pop1 s2; stack := s3
      let dE := memIdxExpr dst
      let lE := memIdxExpr len
      lines := lines.push s!"  HEAPU8.fill(({val}) & 255, {dE}, ({dE}) + ({lE}));"
    | .memOp op ma =>
      if op >= 0x28 && op <= 0x35 then
        let (p, s1) := pop1 stack; stack := s1
        let a := memAddrExpr p ma.offset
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
        let a := memAddrExpr p ma.offset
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
      -- All MVP + Sign-ext + Ref numeric operations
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
      | 0x79 => let (a, s1) := pop1 stack; stack := s1.push s!"__clz64({a})"
      | 0x7a => let (a, s1) := pop1 stack; stack := s1.push s!"__ctz64({a})"
      | 0x7b => let (a, s1) := pop1 stack; stack := s1.push s!"__popcnt64({a})"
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
      | 0x89 => let (a, b, s1) := pop2 stack; stack := s1.push s!"BigInt.asIntN(64, (BigInt.asUintN(64,{a}) << (({b}) & 63n)) | (BigInt.asUintN(64,{a}) >> (64n - (({b}) & 63n))))"
      | 0x8a => let (a, b, s1) := pop2 stack; stack := s1.push s!"BigInt.asIntN(64, (BigInt.asUintN(64,{a}) >> (({b}) & 63n)) | (BigInt.asUintN(64,{a}) << (64n - (({b}) & 63n))))"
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
      | 0x90 | 0x9e => let (a, s1) := pop1 stack; stack := s1.push s!"__nearest({a})"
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
      -- Conversions & sign-ext & ref.is_null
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
      | 0xd1 => let (a, s1) := pop1 stack; stack := s1.push s!"(({a}) === null ? 1 : 0)"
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
      lines := lines.push s!"  __memInit({dIdx}, {memIdxExpr dst}, ({srcOff}) >>> 0, ({len}) >>> 0);"
    | .dataDrop dIdx =>
      lines := lines.push s!"  __passiveData[{dIdx}] = new Uint8Array(0);"
    | .returnCall callee =>
      let cName := funcNames[callee]?.getD s!"f{callee}"
      let cft := m.getFunctionType? callee |>.getD { params := #[], results := #[] }
      let (callArgs, sRest) := popN stack cft.params.size
      stack := sRest
      lines := lines.push s!"  return {cName}({", ".intercalate callArgs.toList});"
      unreachable := true; skipDepth := 0
    | .returnCallIndirect tidx tblIdx =>
      let (fptr, s1) := pop1 stack
      let cft := m.types[tidx]?.getD { params := #[], results := #[] }
      let (callArgs, sRest) := popN s1 cft.params.size
      stack := sRest
      lines := lines.push s!"  return wasmTable.get({tblIdxExpr tblIdx fptr})({", ".intercalate callArgs.toList});"
      unreachable := true; skipDepth := 0
    | .throw tagIdx =>
      let tagParamCnt := w2jTagParamCount m tagIdx
      let (vals, sRest) := popN stack tagParamCnt
      stack := sRest
      lines := lines.push s!"  throw \{ __wasmTag: {tagIdx}, vals: [{", ".intercalate vals.toList}] };"
      unreachable := true; skipDepth := 0
    -- Complete SIMD128 v128 scalarized lowering (`Uint8Array(16)`)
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
        lines := lines.push s!"  HEAPU8.set({v}, {memAddrExpr addr ma.offset});"
      else -- v128.load* (0, 1..10, 92, 93)
        let (addr, s1) := pop1 stack; stack := s1
        let (t, c') := nextTmp tmpCounter; tmpCounter := c'
        lines := lines.push s!"  var {t} = __v128Load({sub}, {memAddrExpr addr ma.offset});"
        stack := stack.push t
    | .simdMemLane sub ma lane =>
      if sub >= 84 && sub <= 87 then -- v128.load{8,16,32,64}_lane
        let (v, s1) := pop1 stack; let (addr, s2) := pop1 s1; stack := s2
        let (t, c') := nextTmp tmpCounter; tmpCounter := c'
        lines := lines.push s!"  var {t} = __v128LoadLane({sub}, {memAddrExpr addr ma.offset}, {v}, {lane.toNat});"
        stack := stack.push t
      else if sub >= 88 && sub <= 91 then -- v128.store{8,16,32,64}_lane
        let (v, s1) := pop1 stack; let (addr, s2) := pop1 s1; stack := s2
        lines := lines.push s!"  __v128StoreLane({sub}, {memAddrExpr addr ma.offset}, {v}, {lane.toNat});"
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
      else if sub == 82 || (sub >= 261 && sub <= 268) || sub == 273 then -- ternary (bitselect / relaxed fma/laneselect/dot_add)
        let (c, s1) := pop1 stack; let (b, s2) := pop1 s1; let (a, s3) := pop1 s2
        stack := s3.push s!"__v128Ternary({sub}, {a}, {b}, {c})"
      else if sub == 107 || sub == 108 || sub == 109 ||
              sub == 139 || sub == 140 || sub == 141 ||
              sub == 171 || sub == 172 || sub == 173 ||
              sub == 203 || sub == 204 || sub == 205 then -- shifts (v128, i32) -> v128
        let (sh, s1) := pop1 stack; let (a, s2) := pop1 s1
        stack := s2.push s!"__v128Shift({sub}, {a}, {sh})"
      else if sub == 77 || sub == 83 || sub == 94 || sub == 95 || sub == 96 || sub == 97 || sub == 98 ||
              sub == 99 || sub == 100 || sub == 103 || sub == 104 || sub == 105 || sub == 106 ||
              sub == 116 || sub == 117 || sub == 122 ||
              sub == 124 || sub == 125 || sub == 126 || sub == 127 || sub == 128 || sub == 129 ||
              sub == 131 || sub == 132 || sub == 135 || sub == 136 || sub == 137 || sub == 138 ||
              sub == 148 || sub == 160 || sub == 161 || sub == 163 || sub == 164 ||
              sub == 167 || sub == 168 || sub == 169 || sub == 170 ||
              sub == 192 || sub == 193 || sub == 195 || sub == 196 ||
              sub == 199 || sub == 200 || sub == 201 || sub == 202 ||
              sub == 224 || sub == 225 || sub == 227 || sub == 236 || sub == 237 || sub == 239 ||
              (sub >= 248 && sub <= 255) || (sub >= 257 && sub <= 260) then
        let (a, s1) := pop1 stack
        stack := s1.push s!"__v128UnOp({sub}, {a})"
      else
        let (b, s1) := pop1 stack; let (a, s2) := pop1 s1
        stack := s2.push s!"__v128BinOp({sub}, {a}, {b})"
    | _ => pure ()

  let fnName := funcNames[funcIdx]?.getD s!"f{funcIdx}"
  return s!"function {fnName}({", ".intercalate paramNames.toList}) \{\n" ++
    "\n".intercalate lines.toList ++ "\n}"

/-- Complete JS runtime helper definitions for SIMD128 scalarized execution in `Wasm2Js`. -/
private def wasm2JsSimdHelpers : Array String := #[
  "  function __satS8(x) { return x > 127 ? 127 : (x < -128 ? -128 : x); }",
  "  function __satU8(x) { return x > 255 ? 255 : (x < 0 ? 0 : x); }",
  "  function __satS16(x) { return x > 32767 ? 32767 : (x < -32768 ? -32768 : x); }",
  "  function __satU16(x) { return x > 65535 ? 65535 : (x < 0 ? 0 : x); }",
  "  function __v128Load(sub, addr) {",
  "    var r = new Uint8Array(16);",
  "    if (sub === 0) { r.set(HEAPU8.subarray(addr, addr + 16)); }",
  "    else if (sub === 1) { var o = new Int16Array(r.buffer); for (var i = 0; i < 8; i++) o[i] = HEAP8[addr + i]; }",
  "    else if (sub === 2) { var o = new Int16Array(r.buffer); for (var i = 0; i < 8; i++) o[i] = HEAPU8[addr + i]; }",
  "    else if (sub === 3) { var o = new Int32Array(r.buffer); for (var i = 0; i < 4; i++) o[i] = DV.getInt16(addr + i * 2, true); }",
  "    else if (sub === 4) { var o = new Int32Array(r.buffer); for (var i = 0; i < 4; i++) o[i] = DV.getUint16(addr + i * 2, true); }",
  "    else if (sub === 5) { var o = new BigInt64Array(r.buffer); for (var i = 0; i < 2; i++) o[i] = BigInt(DV.getInt32(addr + i * 4, true)); }",
  "    else if (sub === 6) { var o = new BigInt64Array(r.buffer); for (var i = 0; i < 2; i++) o[i] = BigInt(DV.getUint32(addr + i * 4, true)); }",
  "    else if (sub === 7) { r.fill(HEAPU8[addr]); }",
  "    else if (sub === 8) { new Int16Array(r.buffer).fill(DV.getInt16(addr, true)); }",
  "    else if (sub === 9) { new Int32Array(r.buffer).fill(DV.getInt32(addr, true)); }",
  "    else if (sub === 10) { new BigInt64Array(r.buffer).fill(DV.getBigInt64(addr, true)); }",
  "    else if (sub === 92) { r.set(HEAPU8.subarray(addr, addr + 4), 0); }",
  "    else if (sub === 93) { r.set(HEAPU8.subarray(addr, addr + 8), 0); }",
  "    else { r.set(HEAPU8.subarray(addr, addr + 16)); }",
  "    return r;",
  "  }",
  "  function __v128LoadLane(sub, addr, v, l) {",
  "    var r = new Uint8Array(v), dv = new DataView(r.buffer);",
  "    if (sub === 84) dv.setUint8(l, HEAPU8[addr]);",
  "    else if (sub === 85) dv.setUint16(l * 2, DV.getUint16(addr, true), true);",
  "    else if (sub === 86) dv.setUint32(l * 4, DV.getUint32(addr, true), true);",
  "    else dv.setBigUint64(l * 8, DV.getBigUint64(addr, true), true);",
  "    return r;",
  "  }",
  "  function __v128StoreLane(sub, addr, v, l) {",
  "    var dv = new DataView(v.buffer, v.byteOffset, 16);",
  "    if (sub === 88) HEAPU8[addr] = dv.getUint8(l);",
  "    else if (sub === 89) DV.setUint16(addr, dv.getUint16(l * 2, true), true);",
  "    else if (sub === 90) DV.setUint32(addr, dv.getUint32(l * 4, true), true);",
  "    else DV.setBigUint64(addr, dv.getBigUint64(l * 8, true), true);",
  "  }",
  "  function __v128Splat(sub, x) {",
  "    var r = new Uint8Array(16);",
  "    if (sub === 15) r.fill(x & 255);",
  "    else if (sub === 16) new Int16Array(r.buffer).fill(x);",
  "    else if (sub === 17) new Int32Array(r.buffer).fill(x | 0);",
  "    else if (sub === 18) new BigInt64Array(r.buffer).fill(BigInt.asIntN(64, BigInt(x)));",
  "    else if (sub === 19) new Float32Array(r.buffer).fill(x);",
  "    else if (sub === 20) new Float64Array(r.buffer).fill(x);",
  "    return r;",
  "  }",
  "  function __v128Extract(sub, v, l) {",
  "    var dv = new DataView(v.buffer, v.byteOffset, 16);",
  "    if (sub === 21) return dv.getInt8(l);",
  "    if (sub === 22) return dv.getUint8(l);",
  "    if (sub === 24) return dv.getInt16(l * 2, true);",
  "    if (sub === 25) return dv.getUint16(l * 2, true);",
  "    if (sub === 27) return dv.getInt32(l * 4, true);",
  "    if (sub === 29) return dv.getBigInt64(l * 8, true);",
  "    if (sub === 31) return dv.getFloat32(l * 4, true);",
  "    return dv.getFloat64(l * 8, true);",
  "  }",
  "  function __v128Replace(sub, v, l, x) {",
  "    var r = new Uint8Array(v), dv = new DataView(r.buffer);",
  "    if (sub === 23) dv.setInt8(l, x);",
  "    else if (sub === 26) dv.setInt16(l * 2, x, true);",
  "    else if (sub === 28) dv.setInt32(l * 4, x, true);",
  "    else if (sub === 30) dv.setBigInt64(l * 8, BigInt.asIntN(64, BigInt(x)), true);",
  "    else if (sub === 32) dv.setFloat32(l * 4, x, true);",
  "    else dv.setFloat64(l * 8, x, true);",
  "    return r;",
  "  }",
  "  function __v128Shuffle(a, b, lanes) { var r = new Uint8Array(16); for (var i = 0; i < 16; i++) { var idx = lanes[i]; r[i] = idx < 16 ? a[idx] : b[idx - 16]; } return r; }",
  "  function __v128Ternary(sub, a, b, c) {",
  "    var r = new Uint8Array(16);",
  "    if (sub === 82 || sub === 265 || sub === 266 || sub === 267 || sub === 268) {",
  "      for (var i = 0; i < 16; i++) r[i] = (a[i] & c[i]) | (b[i] & (~c[i] & 255));",
  "      return r;",
  "    }",
  "    var f32a = new Float32Array(a.buffer, a.byteOffset, 4), f32b = new Float32Array(b.buffer, b.byteOffset, 4), f32c = new Float32Array(c.buffer, c.byteOffset, 4), f32r = new Float32Array(r.buffer);",
  "    var f64a = new Float64Array(a.buffer, a.byteOffset, 2), f64b = new Float64Array(b.buffer, b.byteOffset, 2), f64c = new Float64Array(c.buffer, c.byteOffset, 2), f64r = new Float64Array(r.buffer);",
  "    if (sub === 261) for (var i = 0; i < 4; i++) f32r[i] = Math.fround(f32a[i] * f32b[i] + f32c[i]);",
  "    else if (sub === 262) for (var i = 0; i < 4; i++) f32r[i] = Math.fround(-(f32a[i] * f32b[i]) + f32c[i]);",
  "    else if (sub === 263) for (var i = 0; i < 2; i++) f64r[i] = f64a[i] * f64b[i] + f64c[i];",
  "    else if (sub === 264) for (var i = 0; i < 2; i++) f64r[i] = -(f64a[i] * f64b[i]) + f64c[i];",
  "    return r;",
  "  }",
  "  function __v128Shift(sub, a, sh) {",
  "    var r = new Uint8Array(16);",
  "    var i8a = new Int8Array(a.buffer, a.byteOffset, 16), i8r = new Int8Array(r.buffer);",
  "    var u8a = a, u8r = r;",
  "    var i16a = new Int16Array(a.buffer, a.byteOffset, 8), i16r = new Int16Array(r.buffer);",
  "    var u16a = new Uint16Array(a.buffer, a.byteOffset, 8), u16r = new Uint16Array(r.buffer);",
  "    var i32a = new Int32Array(a.buffer, a.byteOffset, 4), i32r = new Int32Array(r.buffer);",
  "    var i64a = new BigInt64Array(a.buffer, a.byteOffset, 2), i64r = new BigInt64Array(r.buffer);",
  "    var u64a = new BigUint64Array(a.buffer, a.byteOffset, 2);",
  "    if (sub === 107) { var s = sh & 7; for (var i = 0; i < 16; i++) u8r[i] = (u8a[i] << s) & 255; }",
  "    else if (sub === 108) { var s = sh & 7; for (var i = 0; i < 16; i++) i8r[i] = i8a[i] >> s; }",
  "    else if (sub === 109) { var s = sh & 7; for (var i = 0; i < 16; i++) u8r[i] = u8a[i] >>> s; }",
  "    else if (sub === 139) { var s = sh & 15; for (var i = 0; i < 8; i++) u16r[i] = (u16a[i] << s) & 65535; }",
  "    else if (sub === 140) { var s = sh & 15; for (var i = 0; i < 8; i++) i16r[i] = i16a[i] >> s; }",
  "    else if (sub === 141) { var s = sh & 15; for (var i = 0; i < 8; i++) u16r[i] = u16a[i] >>> s; }",
  "    else if (sub === 171) { var s = sh & 31; for (var i = 0; i < 4; i++) i32r[i] = i32a[i] << s; }",
  "    else if (sub === 172) { var s = sh & 31; for (var i = 0; i < 4; i++) i32r[i] = i32a[i] >> s; }",
  "    else if (sub === 173) { var s = sh & 31; for (var i = 0; i < 4; i++) i32r[i] = i32a[i] >>> s; }",
  "    else if (sub === 203) { var s = BigInt(sh & 63); for (var i = 0; i < 2; i++) i64r[i] = BigInt.asIntN(64, i64a[i] << s); }",
  "    else if (sub === 204) { var s = BigInt(sh & 63); for (var i = 0; i < 2; i++) i64r[i] = BigInt.asIntN(64, i64a[i] >> s); }",
  "    else if (sub === 205) { var s = BigInt(sh & 63); for (var i = 0; i < 2; i++) i64r[i] = BigInt.asIntN(64, u64a[i] >> s); }",
  "    return r;",
  "  }",
  "  function __v128UnOp(sub, a) {",
  "    var i8a = new Int8Array(a.buffer, a.byteOffset, 16);",
  "    var i16a = new Int16Array(a.buffer, a.byteOffset, 8), u16a = new Uint16Array(a.buffer, a.byteOffset, 8);",
  "    var i32a = new Int32Array(a.buffer, a.byteOffset, 4), u32a = new Uint32Array(a.buffer, a.byteOffset, 4);",
  "    var i64a = new BigInt64Array(a.buffer, a.byteOffset, 2);",
  "    var f32a = new Float32Array(a.buffer, a.byteOffset, 4), f64a = new Float64Array(a.buffer, a.byteOffset, 2);",
  "    if (sub === 83) { for (var i = 0; i < 16; i++) if (a[i]) return 1; return 0; }",
  "    if (sub === 99) { for (var i = 0; i < 16; i++) if (!a[i]) return 0; return 1; }",
  "    if (sub === 100) { var m = 0; for (var i = 0; i < 16; i++) if (a[i] & 0x80) m |= (1 << i); return m; }",
  "    if (sub === 131) { for (var i = 0; i < 8; i++) if (!u16a[i]) return 0; return 1; }",
  "    if (sub === 132) { var m = 0; for (var i = 0; i < 8; i++) if (i16a[i] < 0) m |= (1 << i); return m; }",
  "    if (sub === 163) { for (var i = 0; i < 4; i++) if (!u32a[i]) return 0; return 1; }",
  "    if (sub === 164) { var m = 0; for (var i = 0; i < 4; i++) if (i32a[i] < 0) m |= (1 << i); return m; }",
  "    if (sub === 195) { return (i64a[0] !== 0n && i64a[1] !== 0n) ? 1 : 0; }",
  "    if (sub === 196) { return (i64a[0] < 0n ? 1 : 0) | (i64a[1] < 0n ? 2 : 0); }",
  "    var r = new Uint8Array(16);",
  "    var i8r = new Int8Array(r.buffer), i16r = new Int16Array(r.buffer), i32r = new Int32Array(r.buffer), i64r = new BigInt64Array(r.buffer);",
  "    var f32r = new Float32Array(r.buffer), f64r = new Float64Array(r.buffer);",
  "    if (sub === 77) { for (var i = 0; i < 16; i++) r[i] = (~a[i]) & 255; }",
  "    else if (sub === 94) { f32r[0] = Math.fround(f64a[0]); f32r[1] = Math.fround(f64a[1]); f32r[2] = 0; f32r[3] = 0; }",
  "    else if (sub === 95) { f64r[0] = f32a[0]; f64r[1] = f32a[1]; }",
  "    else if (sub === 96) { for (var i = 0; i < 16; i++) i8r[i] = Math.abs(i8a[i]); }",
  "    else if (sub === 97) { for (var i = 0; i < 16; i++) i8r[i] = -i8a[i]; }",
  "    else if (sub === 98) { for (var i = 0; i < 16; i++) r[i] = __popcnt32(a[i]); }",
  "    else if (sub === 103) { for (var i = 0; i < 4; i++) f32r[i] = Math.ceil(f32a[i]); }",
  "    else if (sub === 104) { for (var i = 0; i < 4; i++) f32r[i] = Math.floor(f32a[i]); }",
  "    else if (sub === 105) { for (var i = 0; i < 4; i++) f32r[i] = Math.trunc(f32a[i]); }",
  "    else if (sub === 106) { for (var i = 0; i < 4; i++) f32r[i] = __nearest(f32a[i]); }",
  "    else if (sub === 116) { for (var i = 0; i < 2; i++) f64r[i] = Math.ceil(f64a[i]); }",
  "    else if (sub === 117) { for (var i = 0; i < 2; i++) f64r[i] = Math.floor(f64a[i]); }",
  "    else if (sub === 122) { for (var i = 0; i < 2; i++) f64r[i] = Math.trunc(f64a[i]); }",
  "    else if (sub === 124) { for (var i = 0; i < 8; i++) i16r[i] = i8a[2 * i] + i8a[2 * i + 1]; }",
  "    else if (sub === 125) { for (var i = 0; i < 8; i++) i16r[i] = a[2 * i] + a[2 * i + 1]; }",
  "    else if (sub === 126) { for (var i = 0; i < 4; i++) i32r[i] = i16a[2 * i] + i16a[2 * i + 1]; }",
  "    else if (sub === 127) { for (var i = 0; i < 4; i++) i32r[i] = u16a[2 * i] + u16a[2 * i + 1]; }",
  "    else if (sub === 128) { for (var i = 0; i < 8; i++) i16r[i] = Math.abs(i16a[i]); }",
  "    else if (sub === 129) { for (var i = 0; i < 8; i++) i16r[i] = -i16a[i]; }",
  "    else if (sub === 135) { for (var i = 0; i < 8; i++) i16r[i] = i8a[i]; }",
  "    else if (sub === 136) { for (var i = 0; i < 8; i++) i16r[i] = i8a[i + 8]; }",
  "    else if (sub === 137) { for (var i = 0; i < 8; i++) i16r[i] = a[i]; }",
  "    else if (sub === 138) { for (var i = 0; i < 8; i++) i16r[i] = a[i + 8]; }",
  "    else if (sub === 148) { for (var i = 0; i < 2; i++) f64r[i] = __nearest(f64a[i]); }",
  "    else if (sub === 160) { for (var i = 0; i < 4; i++) i32r[i] = Math.abs(i32a[i]) | 0; }",
  "    else if (sub === 161) { for (var i = 0; i < 4; i++) i32r[i] = (-i32a[i]) | 0; }",
  "    else if (sub === 167) { for (var i = 0; i < 4; i++) i32r[i] = i16a[i]; }",
  "    else if (sub === 168) { for (var i = 0; i < 4; i++) i32r[i] = i16a[i + 4]; }",
  "    else if (sub === 169) { for (var i = 0; i < 4; i++) i32r[i] = u16a[i]; }",
  "    else if (sub === 170) { for (var i = 0; i < 4; i++) i32r[i] = u16a[i + 4]; }",
  "    else if (sub === 192) { for (var i = 0; i < 2; i++) i64r[i] = i64a[i] < 0n ? BigInt.asIntN(64, -i64a[i]) : i64a[i]; }",
  "    else if (sub === 193) { for (var i = 0; i < 2; i++) i64r[i] = BigInt.asIntN(64, -i64a[i]); }",
  "    else if (sub === 199) { for (var i = 0; i < 2; i++) i64r[i] = BigInt(i32a[i]); }",
  "    else if (sub === 200) { for (var i = 0; i < 2; i++) i64r[i] = BigInt(i32a[i + 2]); }",
  "    else if (sub === 201) { for (var i = 0; i < 2; i++) i64r[i] = BigInt(u32a[i]); }",
  "    else if (sub === 202) { for (var i = 0; i < 2; i++) i64r[i] = BigInt(u32a[i + 2]); }",
  "    else if (sub === 224) { for (var i = 0; i < 4; i++) f32r[i] = Math.abs(f32a[i]); }",
  "    else if (sub === 225) { for (var i = 0; i < 4; i++) f32r[i] = -f32a[i]; }",
  "    else if (sub === 227) { for (var i = 0; i < 4; i++) f32r[i] = Math.sqrt(f32a[i]); }",
  "    else if (sub === 236) { for (var i = 0; i < 2; i++) f64r[i] = Math.abs(f64a[i]); }",
  "    else if (sub === 237) { for (var i = 0; i < 2; i++) f64r[i] = -f64a[i]; }",
  "    else if (sub === 239) { for (var i = 0; i < 2; i++) f64r[i] = Math.sqrt(f64a[i]); }",
  "    else if (sub === 248 || sub === 257) { for (var i = 0; i < 4; i++) i32r[i] = __truncSatS32(f32a[i]); }",
  "    else if (sub === 249 || sub === 258) { for (var i = 0; i < 4; i++) i32r[i] = __truncSatU32(f32a[i]); }",
  "    else if (sub === 250) { for (var i = 0; i < 4; i++) f32r[i] = Math.fround(i32a[i]); }",
  "    else if (sub === 251) { for (var i = 0; i < 4; i++) f32r[i] = Math.fround(u32a[i]); }",
  "    else if (sub === 252 || sub === 259) { i32r[0] = __truncSatS32(f64a[0]); i32r[1] = __truncSatS32(f64a[1]); i32r[2] = 0; i32r[3] = 0; }",
  "    else if (sub === 253 || sub === 260) { i32r[0] = __truncSatU32(f64a[0]); i32r[1] = __truncSatU32(f64a[1]); i32r[2] = 0; i32r[3] = 0; }",
  "    else if (sub === 254) { f64r[0] = i32a[0]; f64r[1] = i32a[1]; }",
  "    else if (sub === 255) { f64r[0] = u32a[0]; f64r[1] = u32a[1]; }",
  "    return r;",
  "  }",
  "  function __v128BinOp(sub, a, b) {",
  "    var r = new Uint8Array(16);",
  "    if (sub === 78) { for (var i = 0; i < 16; i++) r[i] = a[i] & b[i]; return r; }",
  "    if (sub === 79) { for (var i = 0; i < 16; i++) r[i] = a[i] & (~b[i] & 255); return r; }",
  "    if (sub === 80) { for (var i = 0; i < 16; i++) r[i] = a[i] | b[i]; return r; }",
  "    if (sub === 81) { for (var i = 0; i < 16; i++) r[i] = a[i] ^ b[i]; return r; }",
  "    if (sub === 14 || sub === 256) { for (var i = 0; i < 16; i++) r[i] = b[i] < 16 ? a[b[i]] : 0; return r; }",
  "    var i8a = new Int8Array(a.buffer, a.byteOffset, 16), i8b = new Int8Array(b.buffer, b.byteOffset, 16), i8r = new Int8Array(r.buffer);",
  "    var i16a = new Int16Array(a.buffer, a.byteOffset, 8), i16b = new Int16Array(b.buffer, b.byteOffset, 8), i16r = new Int16Array(r.buffer);",
  "    var u16a = new Uint16Array(a.buffer, a.byteOffset, 8), u16b = new Uint16Array(b.buffer, b.byteOffset, 8), u16r = new Uint16Array(r.buffer);",
  "    var i32a = new Int32Array(a.buffer, a.byteOffset, 4), i32b = new Int32Array(b.buffer, b.byteOffset, 4), i32r = new Int32Array(r.buffer);",
  "    var u32a = new Uint32Array(a.buffer, a.byteOffset, 4), u32b = new Uint32Array(b.buffer, b.byteOffset, 4), u32r = new Uint32Array(r.buffer);",
  "    var i64a = new BigInt64Array(a.buffer, a.byteOffset, 2), i64b = new BigInt64Array(b.buffer, b.byteOffset, 2), i64r = new BigInt64Array(r.buffer);",
  "    var f32a = new Float32Array(a.buffer, a.byteOffset, 4), f32b = new Float32Array(b.buffer, b.byteOffset, 4), f32r = new Float32Array(r.buffer);",
  "    var f64a = new Float64Array(a.buffer, a.byteOffset, 2), f64b = new Float64Array(b.buffer, b.byteOffset, 2), f64r = new Float64Array(r.buffer);",
  "    if (sub >= 35 && sub <= 44) { for (var i = 0; i < 16; i++) { var c = sub===35?a[i]===b[i]:sub===36?a[i]!==b[i]:sub===37?i8a[i]<i8b[i]:sub===38?a[i]<b[i]:sub===39?i8a[i]>i8b[i]:sub===40?a[i]>b[i]:sub===41?i8a[i]<=i8b[i]:sub===42?a[i]<=b[i]:sub===43?i8a[i]>=i8b[i]:a[i]>=b[i]; r[i] = c ? 255 : 0; } }",
  "    else if (sub >= 45 && sub <= 54) { for (var i = 0; i < 8; i++) { var c = sub===45?i16a[i]===i16b[i]:sub===46?i16a[i]!==i16b[i]:sub===47?i16a[i]<i16b[i]:sub===48?u16a[i]<u16b[i]:sub===49?i16a[i]>i16b[i]:sub===50?u16a[i]>u16b[i]:sub===51?i16a[i]<=i16b[i]:sub===52?u16a[i]<=u16b[i]:sub===53?i16a[i]>=i16b[i]:u16a[i]>=u16b[i]; i16r[i] = c ? -1 : 0; } }",
  "    else if (sub >= 55 && sub <= 64) { for (var i = 0; i < 4; i++) { var c = sub===55?i32a[i]===i32b[i]:sub===56?i32a[i]!==i32b[i]:sub===57?i32a[i]<i32b[i]:sub===58?u32a[i]<u32b[i]:sub===59?i32a[i]>i32b[i]:sub===60?u32a[i]>u32b[i]:sub===61?i32a[i]<=i32b[i]:sub===62?u32a[i]<=u32b[i]:sub===63?i32a[i]>=i32b[i]:u32a[i]>=u32b[i]; i32r[i] = c ? -1 : 0; } }",
  "    else if (sub >= 65 && sub <= 70) { for (var i = 0; i < 4; i++) { var c = sub===65?f32a[i]===f32b[i]:sub===66?f32a[i]!==f32b[i]:sub===67?f32a[i]<f32b[i]:sub===68?f32a[i]>f32b[i]:sub===69?f32a[i]<=f32b[i]:f32a[i]>=f32b[i]; i32r[i] = c ? -1 : 0; } }",
  "    else if (sub >= 71 && sub <= 76) { for (var i = 0; i < 2; i++) { var c = sub===71?f64a[i]===f64b[i]:sub===72?f64a[i]!==f64b[i]:sub===73?f64a[i]<f64b[i]:sub===74?f64a[i]>f64b[i]:sub===75?f64a[i]<=f64b[i]:f64a[i]>=f64b[i]; i64r[i] = c ? -1n : 0n; } }",
  "    else if (sub === 101) { for (var i = 0; i < 8; i++) { i8r[i] = __satS8(i16a[i]); i8r[i + 8] = __satS8(i16b[i]); } }",
  "    else if (sub === 102) { for (var i = 0; i < 8; i++) { r[i] = __satU8(i16a[i]); r[i + 8] = __satU8(i16b[i]); } }",
  "    else if (sub === 110) { for (var i = 0; i < 16; i++) r[i] = (a[i] + b[i]) & 255; }",
  "    else if (sub === 111) { for (var i = 0; i < 16; i++) i8r[i] = __satS8(i8a[i] + i8b[i]); }",
  "    else if (sub === 112) { for (var i = 0; i < 16; i++) r[i] = __satU8(a[i] + b[i]); }",
  "    else if (sub === 113) { for (var i = 0; i < 16; i++) r[i] = (a[i] - b[i]) & 255; }",
  "    else if (sub === 114) { for (var i = 0; i < 16; i++) i8r[i] = __satS8(i8a[i] - i8b[i]); }",
  "    else if (sub === 115) { for (var i = 0; i < 16; i++) r[i] = __satU8(a[i] - b[i]); }",
  "    else if (sub === 118) { for (var i = 0; i < 16; i++) i8r[i] = Math.min(i8a[i], i8b[i]); }",
  "    else if (sub === 119) { for (var i = 0; i < 16; i++) r[i] = Math.min(a[i], b[i]); }",
  "    else if (sub === 120) { for (var i = 0; i < 16; i++) i8r[i] = Math.max(i8a[i], i8b[i]); }",
  "    else if (sub === 121) { for (var i = 0; i < 16; i++) r[i] = Math.max(a[i], b[i]); }",
  "    else if (sub === 123) { for (var i = 0; i < 16; i++) r[i] = (a[i] + b[i] + 1) >>> 1; }",
  "    else if (sub === 130 || sub === 271) { for (var i = 0; i < 8; i++) i16r[i] = __satS16((i16a[i] * i16b[i] + 0x4000) >> 15); }",
  "    else if (sub === 133) { for (var i = 0; i < 4; i++) { i16r[i] = __satS16(i32a[i]); i16r[i + 4] = __satS16(i32b[i]); } }",
  "    else if (sub === 134) { for (var i = 0; i < 4; i++) { u16r[i] = __satU16(i32a[i]); u16r[i + 4] = __satU16(i32b[i]); } }",
  "    else if (sub === 142) { for (var i = 0; i < 8; i++) i16r[i] = i16a[i] + i16b[i]; }",
  "    else if (sub === 143) { for (var i = 0; i < 8; i++) i16r[i] = __satS16(i16a[i] + i16b[i]); }",
  "    else if (sub === 144) { for (var i = 0; i < 8; i++) u16r[i] = __satU16(u16a[i] + u16b[i]); }",
  "    else if (sub === 145) { for (var i = 0; i < 8; i++) i16r[i] = i16a[i] - i16b[i]; }",
  "    else if (sub === 146) { for (var i = 0; i < 8; i++) i16r[i] = __satS16(i16a[i] - i16b[i]); }",
  "    else if (sub === 147) { for (var i = 0; i < 8; i++) u16r[i] = __satU16(u16a[i] - u16b[i]); }",
  "    else if (sub === 149) { for (var i = 0; i < 8; i++) i16r[i] = Math.imul(i16a[i], i16b[i]); }",
  "    else if (sub === 150) { for (var i = 0; i < 8; i++) i16r[i] = Math.min(i16a[i], i16b[i]); }",
  "    else if (sub === 151) { for (var i = 0; i < 8; i++) u16r[i] = Math.min(u16a[i], u16b[i]); }",
  "    else if (sub === 152) { for (var i = 0; i < 8; i++) i16r[i] = Math.max(i16a[i], i16b[i]); }",
  "    else if (sub === 153) { for (var i = 0; i < 8; i++) u16r[i] = Math.max(u16a[i], u16b[i]); }",
  "    else if (sub === 155) { for (var i = 0; i < 8; i++) u16r[i] = (u16a[i] + u16b[i] + 1) >>> 1; }",
  "    else if (sub === 156) { for (var i = 0; i < 8; i++) i16r[i] = i8a[i] * i8b[i]; }",
  "    else if (sub === 157) { for (var i = 0; i < 8; i++) i16r[i] = i8a[i + 8] * i8b[i + 8]; }",
  "    else if (sub === 158) { for (var i = 0; i < 8; i++) u16r[i] = a[i] * b[i]; }",
  "    else if (sub === 159) { for (var i = 0; i < 8; i++) u16r[i] = a[i + 8] * b[i + 8]; }",
  "    else if (sub === 174) { for (var i = 0; i < 4; i++) i32r[i] = (i32a[i] + i32b[i]) | 0; }",
  "    else if (sub === 177) { for (var i = 0; i < 4; i++) i32r[i] = (i32a[i] - i32b[i]) | 0; }",
  "    else if (sub === 181) { for (var i = 0; i < 4; i++) i32r[i] = Math.imul(i32a[i], i32b[i]); }",
  "    else if (sub === 182) { for (var i = 0; i < 4; i++) i32r[i] = Math.min(i32a[i], i32b[i]); }",
  "    else if (sub === 183) { for (var i = 0; i < 4; i++) u32r[i] = Math.min(u32a[i], u32b[i]); }",
  "    else if (sub === 184) { for (var i = 0; i < 4; i++) i32r[i] = Math.max(i32a[i], i32b[i]); }",
  "    else if (sub === 185) { for (var i = 0; i < 4; i++) u32r[i] = Math.max(u32a[i], u32b[i]); }",
  "    else if (sub === 186) { for (var i = 0; i < 4; i++) i32r[i] = (i16a[2 * i] * i16b[2 * i] + i16a[2 * i + 1] * i16b[2 * i + 1]) | 0; }",
  "    else if (sub === 188) { for (var i = 0; i < 4; i++) i32r[i] = Math.imul(i16a[i], i16b[i]); }",
  "    else if (sub === 189) { for (var i = 0; i < 4; i++) i32r[i] = Math.imul(i16a[i + 4], i16b[i + 4]); }",
  "    else if (sub === 190) { for (var i = 0; i < 4; i++) u32r[i] = (u16a[i] * u16b[i]) >>> 0; }",
  "    else if (sub === 191) { for (var i = 0; i < 4; i++) u32r[i] = (u16a[i + 4] * u16b[i + 4]) >>> 0; }",
  "    else if (sub === 206) { for (var i = 0; i < 2; i++) i64r[i] = BigInt.asIntN(64, i64a[i] + i64b[i]); }",
  "    else if (sub === 209) { for (var i = 0; i < 2; i++) i64r[i] = BigInt.asIntN(64, i64a[i] - i64b[i]); }",
  "    else if (sub === 213) { for (var i = 0; i < 2; i++) i64r[i] = BigInt.asIntN(64, i64a[i] * i64b[i]); }",
  "    else if (sub >= 214 && sub <= 219) { for (var i = 0; i < 2; i++) { var c = sub===214?i64a[i]===i64b[i]:sub===215?i64a[i]!==i64b[i]:sub===216?i64a[i]<i64b[i]:sub===217?i64a[i]>i64b[i]:sub===218?i64a[i]<=i64b[i]:i64a[i]>=i64b[i]; i64r[i] = c ? -1n : 0n; } }",
  "    else if (sub === 220) { for (var i = 0; i < 2; i++) i64r[i] = BigInt(i32a[i]) * BigInt(i32b[i]); }",
  "    else if (sub === 221) { for (var i = 0; i < 2; i++) i64r[i] = BigInt(i32a[i + 2]) * BigInt(i32b[i + 2]); }",
  "    else if (sub === 222) { for (var i = 0; i < 2; i++) i64r[i] = BigInt(u32a[i]) * BigInt(u32b[i]); }",
  "    else if (sub === 223) { for (var i = 0; i < 2; i++) i64r[i] = BigInt(u32a[i + 2]) * BigInt(u32b[i + 2]); }",
  "    else if (sub === 228) { for (var i = 0; i < 4; i++) f32r[i] = Math.fround(f32a[i] + f32b[i]); }",
  "    else if (sub === 229) { for (var i = 0; i < 4; i++) f32r[i] = Math.fround(f32a[i] - f32b[i]); }",
  "    else if (sub === 230) { for (var i = 0; i < 4; i++) f32r[i] = Math.fround(f32a[i] * f32b[i]); }",
  "    else if (sub === 231) { for (var i = 0; i < 4; i++) f32r[i] = Math.fround(f32a[i] / f32b[i]); }",
  "    else if (sub === 232 || sub === 269) { for (var i = 0; i < 4; i++) f32r[i] = Math.min(f32a[i], f32b[i]); }",
  "    else if (sub === 233 || sub === 270) { for (var i = 0; i < 4; i++) f32r[i] = Math.max(f32a[i], f32b[i]); }",
  "    else if (sub === 234) { for (var i = 0; i < 4; i++) f32r[i] = f32b[i] < f32a[i] ? f32b[i] : f32a[i]; }",
  "    else if (sub === 235) { for (var i = 0; i < 4; i++) f32r[i] = f32a[i] < f32b[i] ? f32b[i] : f32a[i]; }",
  "    else if (sub === 240) { for (var i = 0; i < 2; i++) f64r[i] = f64a[i] + f64b[i]; }",
  "    else if (sub === 241) { for (var i = 0; i < 2; i++) f64r[i] = f64a[i] - f64b[i]; }",
  "    else if (sub === 242) { for (var i = 0; i < 2; i++) f64r[i] = f64a[i] * f64b[i]; }",
  "    else if (sub === 243) { for (var i = 0; i < 2; i++) f64r[i] = f64a[i] / f64b[i]; }",
  "    else if (sub === 244 || sub === 271) { for (var i = 0; i < 2; i++) f64r[i] = Math.min(f64a[i], f64b[i]); }",
  "    else if (sub === 245 || sub === 272) { for (var i = 0; i < 2; i++) f64r[i] = Math.max(f64a[i], f64b[i]); }",
  "    else if (sub === 246) { for (var i = 0; i < 2; i++) f64r[i] = f64b[i] < f64a[i] ? f64b[i] : f64a[i]; }",
  "    else if (sub === 247) { for (var i = 0; i < 2; i++) f64r[i] = f64a[i] < f64b[i] ? f64b[i] : f64a[i]; }",
  "    return r;",
  "  }"
]

/--
Pure Lean replacement for Binaryen's `wasm2js --emscripten`.
Compiles a `WasmModule` directly into a JS `__wasm2jsInstantiate__` module string.
-/
def compileWasm2Js (m : WasmModule) : String := Id.run do
  let memIs64 :=
    (m.memories[0]?.map (·.is64) |>.getD false) ||
    (m.imports.any fun imp => match imp.desc with | .memory lim => lim.is64 | _ => false)
  let mut tblTypes : Array TableType := #[]
  for imp in m.imports do
    if let .table tt := imp.desc then tblTypes := tblTypes.push tt
  for tt in m.tables do tblTypes := tblTypes.push tt
  let tbl64 (i : Nat) : Bool := (tblTypes[i]?.map (·.limits.is64)).getD false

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
  out := out.push "  function __clz64(x) { var u = BigInt.asUintN(64, x); if (u === 0n) return 64n; var hi = Number(u >> 32n); return hi ? BigInt(Math.clz32(hi)) : BigInt(32 + Math.clz32(Number(u & 0xffffffffn))); }"
  out := out.push "  function __ctz64(x) { var u = BigInt.asUintN(64, x); if (u === 0n) return 64n; var lo = Number(u & 0xffffffffn); return lo ? BigInt(__ctz32(lo)) : BigInt(32 + __ctz32(Number(u >> 32n))); }"
  out := out.push "  function __popcnt64(x) { var u = BigInt.asUintN(64, x); return BigInt(__popcnt32(Number(u & 0xffffffffn)) + __popcnt32(Number(u >> 32n))); }"
  out := out.push "  function __nearest(x) { if (!Number.isFinite(x)) return x; var r = Math.round(x); return (Math.abs(x - r) === 0.5 && (r & 1)) ? r - 1 : r; }"
  out := out.push "  function __truncSatS32(x) { return Number.isNaN(x) ? 0 : (x >= 2147483647 ? 2147483647 : (x <= -2147483648 ? -2147483648 : Math.trunc(x) | 0)); }"
  out := out.push "  function __truncSatU32(x) { return Number.isNaN(x) || x <= 0 ? 0 : (x >= 4294967295 ? -1 : (Math.trunc(x) >>> 0) | 0); }"

  -- Emit complete SIMD v128 scalarized helpers only when module uses SIMD instructions
  let usesSimd := m.codes.any fun b => b.instrs.any fun ins =>
    match ins with | .simdBytes16 .. | .simdMem .. | .simdMemLane .. | .simdLane .. | .simdNoImm .. => true | _ => false
  if usesSimd then
    out := out ++ wasm2JsSimdHelpers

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
    out := out.push (compileFuncToJs m fIdx body ft funcNames globalNames memIs64 tbl64)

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
    out := out.push "  wasmTable = { get: function(i) { return __tblArr[i]; }, set: function(i, f) { __tblArr[i] = f; }, grow: function(n, v) { var o = __tblArr.length; for (var i = 0; i < n; i++) __tblArr.push(v || null); return o; }, get length() { return __tblArr.length; } };"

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
