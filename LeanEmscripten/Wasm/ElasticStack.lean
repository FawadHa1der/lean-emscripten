import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser
import LeanEmscripten.Wasm.SizePasses
import LeanEmscripten.Wasm.Asyncify

namespace LeanEmscripten.Wasm

/-!
# Pure-Wasm Pthread-Safe Elastic Linear Stack (`LeanEmscripten.Wasm.ElasticStack`)

Eliminates WebAssembly native call-stack exhaustion (e.g., Chrome Web Worker's
~500 KiB native stack ceiling) across **all** compiled code (Lean elaborator,
C++ kernel, C++ IR interpreter, or arbitrary C/C++/Rust Wasm32/Wasm64 binaries)
with **zero JSPI, zero JS trampoline calls, zero browser-floor bump, and zero
user linear-memory (Memory 0) side effects**.

## Architecture
1. **Surgical Tarjan SCC Targeting (`computeElasticTargetSet`)**:
   Computes the module call graph (including exact-type-matched `call_indirect`
   table targets), partitions it into Strongly Connected Components using iterative
   Tarjan's algorithm, and instruments ONLY cyclic SCCs (plus between-SCC bridges),
   leaving acyclic leaves and top-level callers 100% uninstrumented. Also supports
   explicit user targeting via `-sELASTIC_STACK_ONLY` / `-sELASTIC_STACK_EXCLUDE`.
2. **Disjoint Private Continuation Memory (`memory[spillMemIdx]`)**:
   Appends a private, unexported, non-shared 32-bit Wasm memory (`initial = 0` pages,
   grows lazily via `memory.grow`).
   - **Hardware/spec-enforced Memory 0 isolation**: Elastic Stack never writes a
     single byte into user linear memory (Memory 0), eliminating all `malloc`
     re-entrancy and aliasing hazards!
   - **Automatic pthread thread-locality**: Under WebAssembly Threads, non-shared
     defined memories and mutable Wasm globals are natively per-Worker thread-local
     with zero locks and zero TLS ABI changes.
   - **Zero overhead for shallow threads**: Threads that stay below `segmentDepth`
     never grow `memory[spillMemIdx]` (0 bytes allocated).
3. **Callee-Entry Segmented Unwind/Rewind + Flat Trampoline Loop**:
   Instrumented functions run 100% natively up to `segmentDepth` frames (default 128).
   When depth hits `segmentDepth`, the callee stages its parameters in `memory[spillMemIdx]`
   and sets `state = 1, isLeaf = 1`; the active segment unwinds its frames onto
   `memory[spillMemIdx]` (leaving C++ shadow-stack `__stack_pointer` frames pinned
   in place!), returns to the flat `__elastic_trampoline` loop at native depth 0,
   executes the callee on a fresh native stack, and rewinds the parent segment to
   the exact suspended call site (propagating both return values AND Wasm
   `$__cpp_exception` exceptions across arbitrarily many segment boundaries!).
4. **Verified Translation Validation (`validateElasticModule`)**:
   Every transformed module is checked against the formal structural & isolation
   invariants proved in `LeanEmscripten/Proofs/ElasticStack.lean`.
-/

/-- Configuration options for the Elastic Linear Stack pass. -/
structure ElasticStackConfig where
  segmentDepth   : Nat := 128
  slabBytes      : Nat := 1048576      -- 1 MiB growth step
  maxBytes       : Nat := 67108864     -- 64 MiB cap per thread
  onlyList       : Array String := #[]
  excludeList    : Array String := #[]
  ignoreIndirect : Bool := false
  validate       : Bool := true
  deriving Repr, Inhabited

/-- Summary statistics returned alongside the transformed module. -/
structure ElasticStackResult where
  wasmModule        : WasmModule
  instrumentedCount : Nat := 0
  targetSet         : Std.HashSet Nat := {}
  spillMemIdx       : Nat := 0
  validated         : Bool := true
  deriving Inhabited

/-- Check whether every type in `ts` can be serialized into linear memory (`memory[spillMemIdx]`). -/
def allStorableTypes (ts : Array ValType) : Bool :=
  ts.all fun vt => (valTypeByteSize vt).isSome

/-- Emit a load from `memory[spillMemIdx]` at `[addrExpr + off]` into `dstLocal`. -/
private def emitSpillLoadLocal (spillMemIdx : Nat) (ptrLocal : Nat) (off : Nat)
    (vt : ValType) (dstLocal : Nat) : Array Instr :=
  let ma : MemArg := { align := 0, offset := off, memIdx := some spillMemIdx }
  let loadIns : Instr := match vt with
    | .i32 => .memOp 0x28 ma
    | .i64 => .memOp 0x29 ma
    | .f32 => .memOp 0x2a ma
    | .f64 => .memOp 0x2b ma
    | .v128 => .simdMem 0 ma
    | _ => .memOp 0x28 ma
  #[.localGet ptrLocal, loadIns, .localSet dstLocal]

/-- Emit a store of `srcLocal` into `memory[spillMemIdx]` at `[ptrLocal + off]`. -/
private def emitSpillStoreLocal (spillMemIdx : Nat) (ptrLocal : Nat) (off : Nat)
    (vt : ValType) (srcLocal : Nat) : Array Instr :=
  let ma : MemArg := { align := 0, offset := off, memIdx := some spillMemIdx }
  let storeIns : Instr := match vt with
    | .i32 => .memOp 0x36 ma
    | .i64 => .memOp 0x37 ma
    | .f32 => .memOp 0x38 ma
    | .f64 => .memOp 0x39 ma
    | .v128 => .simdMem 11 ma
    | _ => .memOp 0x36 ma
  #[.localGet ptrLocal, .localGet srcLocal, storeIns]

/-- Emit a load from constant staging-area address `off` in `memory[spillMemIdx]` onto operand stack. -/
private def emitStageLoadVal (spillMemIdx : Nat) (off : Nat) (vt : ValType) : Array Instr :=
  let ma : MemArg := { align := 0, offset := off, memIdx := some spillMemIdx }
  let loadIns : Instr := match vt with
    | .i32 => .memOp 0x28 ma
    | .i64 => .memOp 0x29 ma
    | .f32 => .memOp 0x2a ma
    | .f64 => .memOp 0x2b ma
    | .v128 => .simdMem 0 ma
    | _ => .memOp 0x28 ma
  #[.i32Const 0, loadIns]

/-- Emit a store of `srcLocal` into constant staging-area address `off` in `memory[spillMemIdx]`. -/
private def emitStageStoreLocal (spillMemIdx : Nat) (off : Nat) (vt : ValType) (srcLocal : Nat) : Array Instr :=
  let ma : MemArg := { align := 0, offset := off, memIdx := some spillMemIdx }
  let storeIns : Instr := match vt with
    | .i32 => .memOp 0x36 ma
    | .i64 => .memOp 0x37 ma
    | .f32 => .memOp 0x38 ma
    | .f64 => .memOp 0x39 ma
    | .v128 => .simdMem 11 ma
    | _ => .memOp 0x36 ma
  #[.i32Const 0, .localGet srcLocal, storeIns]

/-- Compute byte offsets for staging an array of `ValType`s starting at offset `0`. -/
private def computeStageOffsets (ts : Array ValType) : Array (Nat × ValType) × Nat := Id.run do
  let mut off : Nat := 0
  let mut out : Array (Nat × ValType) := Array.mkEmpty ts.size
  for vt in ts do
    let sz := (valTypeByteSize vt).getD 4
    out := out.push (off, vt)
    off := off + sz
  return (out, off)

/--
Iterative Tarjan's Strongly Connected Components over directed graph `adj : Array (Array Nat)`
on vertices `0 .. n - 1`. Returns array of SCCs (each SCC is an array of vertex indices).
Purely iterative so it handles 50,000+ function modules without exhausting Lean's stack.
-/
def computeTarjanSccs (adj : Array (Array Nat)) : Array (Array Nat) := Id.run do
  let n := adj.size
  let mut indexOf : Array Nat := Array.replicate n 0 -- 0 = unvisited, else 1-based discovery time
  let mut lowlink : Array Nat := Array.replicate n 0
  let mut onStack : Array Bool := Array.replicate n false
  let mut tarjanStack : Array Nat := #[]
  let mut nextIdx : Nat := 1
  let mut sccs : Array (Array Nat) := #[]

  -- Explicit DFS work stack: `(vertex, nextNeighborIdx)`
  let mut dfs : Array (Nat × Nat) := #[]

  for start in [:n] do
    if indexOf[start]! != 0 then continue
    indexOf := indexOf.set! start nextIdx
    lowlink := lowlink.set! start nextIdx
    nextIdx := nextIdx + 1
    tarjanStack := tarjanStack.push start
    onStack := onStack.set! start true
    dfs := dfs.push (start, 0)

    while h : dfs.size > 0 do
      let (v, ei) := dfs[dfs.size - 1]
      let nbrs := adj[v]!
      if ei < nbrs.size then
        dfs := dfs.set! (dfs.size - 1) (v, ei + 1)
        let w := nbrs[ei]!
        if w < n then
          if indexOf[w]! == 0 then
            indexOf := indexOf.set! w nextIdx
            lowlink := lowlink.set! w nextIdx
            nextIdx := nextIdx + 1
            tarjanStack := tarjanStack.push w
            onStack := onStack.set! w true
            dfs := dfs.push (w, 0)
          else if onStack[w]! then
            if indexOf[w]! < lowlink[v]! then
              lowlink := lowlink.set! v indexOf[w]!
      else
        dfs := dfs.pop
        if h2 : dfs.size > 0 then
          let (p, _) := dfs[dfs.size - 1]
          if lowlink[v]! < lowlink[p]! then
            lowlink := lowlink.set! p lowlink[v]!
        if lowlink[v]! == indexOf[v]! then
          let mut comp : Array Nat := #[]
          while h3 : tarjanStack.size > 0 do
            let w := tarjanStack[tarjanStack.size - 1]
            tarjanStack := tarjanStack.pop
            onStack := onStack.set! w false
            comp := comp.push w
            if w == v then break
          sccs := sccs.push comp

  return sccs

/--
Compute the exact set of defined function indices (`nImp + ci`) to instrument with
Elastic Linear Stack:
- Builds the intra-module call graph (direct calls + exact-signature-matched `call_indirect`
  targets unless `cfg.ignoreIndirect`).
- Finds all cyclic SCCs (size > 1, or self-loop) via iterative Tarjan's algorithm.
- When `cfg.onlyList` is empty: adds between-SCC bridges (`reachFromCyc ∩ canReachCyc`)
  so no uninstrumented function ever sits on a path between two instrumented functions.
- When `cfg.onlyList` is non-empty: surgically instruments ONLY functions matching `onlyList`!
- Excludes `cfg.excludeList` and any function with non-storable reference-typed params/results.
-/
def computeElasticTargetSet (m : WasmModule) (cfg : ElasticStackConfig) : Std.HashSet Nat := Id.run do
  let nImp := m.numImportedFuncs
  let nDef := m.codes.size
  if nDef == 0 then return {}

  -- Collect function names from `name` section and exports for glob filtering
  let ns := parseNameSection m
  let mut exportNameByFunc : Std.HashMap Nat String := {}
  for ex in m.exports do
    if ex.kind == .func then exportNameByFunc := exportNameByFunc.insert ex.index ex.name
  let funcNameOf (fIdx : Nat) : Option String :=
    match ns.funcNames.get? fIdx with
    | some nm => some nm
    | none => exportNameByFunc.get? fIdx

  let isStorableFunc (ci : Nat) : Bool :=
    match m.getFunctionType? (nImp + ci) with
    | some ft => allStorableTypes ft.params && allStorableTypes ft.results
    | none => false

  let isIntrinsic (nm : String) : Bool :=
    nm == "__lean_emscripten_elastic_stack_bytes" ||
    nm == "__lean_emscripten_elastic_stack_limit" ||
    nm == "__lean_emscripten_elastic_stack_depth"

  let matchesExclude (ci : Nat) : Bool :=
    match funcNameOf (nImp + ci) with
    | some nm => isIntrinsic nm || cfg.excludeList.any (fun pat => globMatch pat nm)
    | none => false

  let matchesOnly (ci : Nat) : Bool :=
    if cfg.onlyList.isEmpty then true
    else
      match funcNameOf (nImp + ci) with
      | some nm => cfg.onlyList.any (fun pat => globMatch pat nm)
      | none => false

  -- Collect table-referenced defined functions grouped by canonical FuncType
  let mut tblFuncsByType : Std.HashMap FuncType (Array Nat) := {}
  if !cfg.ignoreIndirect then
    let mut addrTaken : Std.HashSet Nat := {}
    for el in m.elements do
      if let .activeFuncs _ fidxs := el then
        for f in fidxs do
          if f >= nImp && f - nImp < nDef then addrTaken := addrTaken.insert (f - nImp)
    for body in m.codes do
      for ins in body.instrs do
        if let .refFunc f := ins then
          if f >= nImp && f - nImp < nDef then addrTaken := addrTaken.insert (f - nImp)
    for ci in addrTaken.toList do
      if let some ft := m.getFunctionType? (nImp + ci) then
        tblFuncsByType := tblFuncsByType.insert ft ((tblFuncsByType.getD ft #[]).push ci)

  -- Build directed adjacency lists `adj : Array (Array Nat)` on vertices `0 .. nDef - 1`
  let mut adj : Array (Array Nat) := Array.mkEmpty nDef
  let mut revAdj : Array (Array Nat) := Array.replicate nDef #[]
  for ci in [:nDef] do
    let mut edges : Array Nat := #[]
    let mut seen : Std.HashSet Nat := {}
    for ins in m.codes[ci]!.instrs do
      match ins with
      | .call g | .returnCall g =>
        if g >= nImp && g - nImp < nDef then
          let dj := g - nImp
          if !seen.contains dj then
            seen := seen.insert dj
            edges := edges.push dj
      | .callIndirect tidx _ | .returnCallIndirect tidx _ =>
        if !cfg.ignoreIndirect then
          if let some ft := m.types[tidx]? then
            for dj in tblFuncsByType.getD ft #[] do
              if !seen.contains dj then
                seen := seen.insert dj
                edges := edges.push dj
      | _ => pure ()
    adj := adj.push edges
    for dj in edges do
      revAdj := revAdj.set! dj (revAdj[dj]!.push ci)

  -- Explicit surgical whitelist mode (`-sELASTIC_STACK_ONLY`)
  if !cfg.onlyList.isEmpty then
    let mut res : Std.HashSet Nat := {}
    for ci in [:nDef] do
      if matchesOnly ci && !matchesExclude ci && isStorableFunc ci then
        res := res.insert (nImp + ci)
    return res

  -- Automatic Tarjan SCC mode: select all cyclic SCCs
  let sccs := computeTarjanSccs adj
  let mut cycVerts : Std.HashSet Nat := {}
  for comp in sccs do
    if comp.size > 1 then
      for v in comp do cycVerts := cycVerts.insert v
    else if comp.size == 1 then
      let v := comp[0]!
      if adj[v]!.contains v then
        cycVerts := cycVerts.insert v

  if cycVerts.isEmpty then return {}

  -- Between-SCC closure: add any vertex `u` that is BOTH reachable from `cycVerts`
  -- AND can reach `cycVerts` (guarantees no uninstrumented node sits between instrumented nodes!)
  let bfsReach (graph : Array (Array Nat)) (seeds : Std.HashSet Nat) : Std.HashSet Nat := Id.run do
    let mut vis := seeds
    let mut queue : Array Nat := seeds.toList.toArray
    let mut qi : Nat := 0
    while qi < queue.size do
      let u := queue[qi]!
      qi := qi + 1
      for w in graph[u]! do
        if !vis.contains w then
          vis := vis.insert w
          queue := queue.push w
    return vis

  let reachFwd := bfsReach adj cycVerts
  let reachBwd := bfsReach revAdj cycVerts

  let mut targetSet : Std.HashSet Nat := {}
  for ci in [:nDef] do
    if reachFwd.contains ci && reachBwd.contains ci && !matchesExclude ci && isStorableFunc ci then
      targetSet := targetSet.insert (nImp + ci)
  return targetSet

/-- Detect Emscripten's Wasm exception tag (if any) and whether the module uses Legacy EH or Exnref `try_table`. -/
private def detectExceptionConfig (m : WasmModule) : Option (Nat × ValType × Bool) := Id.run do
  let mut usesLegacy := false
  let mut usesTryTable := false
  let mut usesThrow := false
  for body in m.codes do
    for ins in body.instrs do
      match ins with
      | .tryLegacy _ | .catchLegacy _ => usesLegacy := true
      | .tryTable _ _ => usesTryTable := true
      | .throw _ => usesThrow := true
      | _ => pure ()
  if !usesLegacy && !usesTryTable && !usesThrow then
    return none

  -- Prefer imported tag named "__cpp_exception", else first 1-scalar-param tag
  let mut tagIdx : Nat := 0
  let mut fallback : Option (Nat × ValType) := none
  for imp in m.imports do
    if let .tag tt := imp.desc then
      let ps := (m.types[tt.typeIdx]?.map (·.params)).getD #[]
      if ps.size == 1 && (valTypeByteSize ps[0]!).isSome then
        if imp.field == "__cpp_exception" then
          return some (tagIdx, ps[0]!, usesLegacy || !usesTryTable)
        if fallback.isNone then
          fallback := some (tagIdx, ps[0]!)
      tagIdx := tagIdx + 1
  for tt in m.tags do
    let ps := (m.types[tt.typeIdx]?.map (·.params)).getD #[]
    if ps.size == 1 && (valTypeByteSize ps[0]!).isSome then
      if fallback.isNone then
        fallback := some (tagIdx, ps[0]!)
    tagIdx := tagIdx + 1

  match fallback with
  | some (ti, vt) => return some (ti, vt, usesLegacy || !usesTryTable)
  | none => return none

/-- Context for lowering an `ASStmt` tree into Elastic-Stack unwind/rewind Wasm bytecode. -/
private structure ElasticEmitCtx where
  spillMemIdx     : Nat
  gState          : Nat
  gDepth          : Nat
  gIsLeaf         : Nat
  callIdxLocal    : Nat
  isLeafLocal     : Nat
  entryDepthLocal : Nat
  unwindFid       : Nat
  retTmpFor       : ValType → Nat
  blockTypeFor    : Array ValType → BlockType
  exnTag?         : Option (Nat × ValType)
  exportWrapOf    : Std.HashMap Nat Nat -- used to isolate calls inside non-hoisted catch_all+rethrow

/-- Emit instructions restoring `$__elastic_depth = entryDepthLocal + 1` inside a catch handler. -/
private def emitRestoreDepthInCatch (ctx : ElasticEmitCtx) : Array Instr :=
  #[.localGet ctx.entryDepthLocal, .i32Const 1, .simple 0x6a, .globalSet ctx.gDepth]

/-- Rewrite direct calls to `targetSet` inside a non-hoisted `catch_all + rethrow` arm to use `export_wrap_f`. -/
private def isolateCallsForRethrow (exportWrapOf : Std.HashMap Nat Nat) (ins : Array Instr) : Array Instr :=
  ins.map fun i =>
    match i with
    | .call f => match exportWrapOf.get? f with | some w => .call w | none => i
    | .returnCall f => match exportWrapOf.get? f with | some w => .returnCall w | none => i
    | other => other

/-- Emit an Elastic-Stack instrumented `ASStmt` list (supports state 0=normal, 1=unwind, 2=rewind-ret, 3=rewind-throw). -/
private partial def emitElasticStmts (ctx : ElasticEmitCtx) (emittedFrames : Array (Option Nat))
    (stmts : Array ASStmt) : Array Instr := Id.run do
  let mut out : Array Instr := #[]
  let mut i := 0
  while i < stmts.size do
    -- Coalesce consecutive synchronous statements into ONE `if (state == 0)` guard!
    if (stmtCallIds stmts[i]!).isEmpty then
      let mut syncRun : Array ASStmt := #[]
      while i < stmts.size && (stmtCallIds stmts[i]!).isEmpty do
        syncRun := syncRun.push stmts[i]!
        i := i + 1
      let efGuard := emittedFrames.push none
      let mut inner : Array Instr := #[]
      for s in syncRun do
        inner := inner ++ emitSyncStmt ctx.blockTypeFor efGuard s
      if !inner.isEmpty then
        out := out ++ #[.globalGet ctx.gState, .simple 0x45, .«if» .empty] ++ inner ++ #[.simple 0x0b]
    else
      let s := stmts[i]!
      i := i + 1
      match s with
      | .asyncCall cid callIns retLocs =>
        -- Enter if normal (state == 0) OR rewinding directly to this call site (callIdxLocal == cid)
        let efCallIf := emittedFrames.push none
        let efElseIf := efCallIf.push none
        let efUnwIf := efElseIf.push none
        let unwDepth := resolveFrameDepth efUnwIf ctx.unwindFid

        out := out ++ #[
          .globalGet ctx.gState, .simple 0x45,
          .localGet ctx.callIdxLocal, .i32Const (cid : Int), .simple 0x46,
          .simple 0x72,
          .«if» .empty,
            -- Check if we are the LEAF frame finishing a rewind: `(state != 0) && (isLeafLocal != 0)`
            .globalGet ctx.gState, .i32Const 0, .simple 0x47, -- i32.ne
            .localGet ctx.isLeafLocal, .i32Const 0, .simple 0x47,
            .simple 0x71, -- i32.and
            .«if» .empty
        ]
        -- Leaf rewind completion: either re-throw (state == 3) OR load staged return values (state == 2)!
        match ctx.exnTag? with
        | some (tagIdx, exnVt) =>
          out := out ++ #[
            .globalGet ctx.gState, .i32Const 3, .simple 0x46,
            .«if» .empty,
              .i32Const 0, .globalSet ctx.gState,
              .i32Const 0, .localSet ctx.callIdxLocal,
              .i32Const 0, .localSet ctx.isLeafLocal
          ] ++ emitStageLoadVal ctx.spillMemIdx 0 exnVt ++ #[
              .throw tagIdx,
            .simple 0x05,
              .i32Const 0, .globalSet ctx.gState,
              .i32Const 0, .localSet ctx.callIdxLocal,
              .i32Const 0, .localSet ctx.isLeafLocal
          ]
          let (retOffs, _) := computeStageOffsets (retLocs.map (·.2))
          for ri in [:retLocs.size] do
            let (dstLoc, _) := retLocs[ri]!
            let (off, vt) := retOffs[ri]!
            out := out ++ emitStageLoadVal ctx.spillMemIdx off vt |>.push (.localSet dstLoc)
          out := out.push (.simple 0x0b)
        | none =>
          out := out ++ #[
            .i32Const 0, .globalSet ctx.gState,
            .i32Const 0, .localSet ctx.callIdxLocal,
            .i32Const 0, .localSet ctx.isLeafLocal
          ]
          let (retOffs, _) := computeStageOffsets (retLocs.map (·.2))
          for ri in [:retLocs.size] do
            let (dstLoc, _) := retLocs[ri]!
            let (off, vt) := retOffs[ri]!
            out := out ++ emitStageLoadVal ctx.spillMemIdx off vt |>.push (.localSet dstLoc)

        -- Else: normal call (`state == 0`) OR intermediate rewind frame (`state >= 2, isLeaf == 0`)
        out := out.push (.simple 0x05) ++ callIns
        let mut scratchPairs : Array (Nat × Nat) := #[]
        for ri in (List.range retLocs.size).reverse do
          let (dstLoc, vt) := retLocs[ri]!
          let tmpLoc := ctx.retTmpFor vt
          out := out.push (.localSet tmpLoc)
          scratchPairs := scratchPairs.push (tmpLoc, dstLoc)
        -- Check if callee triggered unwind (`state == 1`)
        out := out ++ #[
          .globalGet ctx.gState, .i32Const 1, .simple 0x46,
          .«if» .empty,
            .i32Const (cid : Int), .localSet ctx.callIdxLocal,
            .globalGet ctx.gIsLeaf, .localSet ctx.isLeafLocal,
            .i32Const 0, .globalSet ctx.gIsLeaf,
            .br unwDepth,
          .simple 0x0b,
          .i32Const 0, .localSet ctx.callIdxLocal,
          .i32Const 0, .localSet ctx.isLeafLocal
        ]
        for (tmpLoc, dstLoc) in scratchPairs do
          if tmpLoc != dstLoc then
            out := out.push (.localGet tmpLoc) |>.push (.localSet dstLoc)
        out := out ++ #[.simple 0x0b, .simple 0x0b] -- end leaf-if, end call-if

      | .block fid body =>
        let ids := stmtsCallIds body
        let efGuard := emittedFrames.push none
        let efBlk := efGuard.push (some fid)
        out := out ++
          #[.globalGet ctx.gState, .simple 0x45] ++
          emitInCallIdSet ctx.callIdxLocal ids ++
          #[.simple 0x72, .«if» .empty, .block .empty] ++
          emitElasticStmts ctx efBlk body ++
          #[.simple 0x0b, .simple 0x0b]

      | .loop fid body =>
        let ids := stmtsCallIds body
        let efGuard := emittedFrames.push none
        let efLoop := efGuard.push (some fid)
        out := out ++
          #[.globalGet ctx.gState, .simple 0x45] ++
          emitInCallIdSet ctx.callIdxLocal ids ++
          #[.simple 0x72, .«if» .empty, .loop .empty] ++
          emitElasticStmts ctx efLoop body ++
          #[.simple 0x0b, .simple 0x0b]

      | .ifElse fid condLoc thenBody elseBody =>
        let thenIds := stmtsCallIds thenBody
        let elseIds := stmtsCallIds elseBody
        let allIds := thenIds ++ elseIds
        let efGuard := emittedFrames.push none
        let efIf := efGuard.push (some fid)
        out := out ++
          #[.globalGet ctx.gState, .simple 0x45] ++
          emitInCallIdSet ctx.callIdxLocal allIds ++
          #[.simple 0x72, .«if» .empty]
        -- Enter then-branch if `(state == 0 && condLoc != 0) || (state >= 2 && callIdxLocal ∈ thenIds)`
        let condExpr : Array Instr :=
          if thenIds.isEmpty then
            #[.globalGet ctx.gState, .simple 0x45, .localGet condLoc, .simple 0x45, .simple 0x45, .simple 0x71]
          else
            #[.globalGet ctx.gState, .simple 0x45, .localGet condLoc, .simple 0x45, .simple 0x45, .simple 0x71,
              .globalGet ctx.gState, .i32Const 2, .simple 0x4f] ++ -- i32.ge_u (matches state 2 AND 3!)
            emitInCallIdSet ctx.callIdxLocal thenIds ++
            #[.simple 0x71, .simple 0x72]
        out := out ++ condExpr ++ #[.«if» .empty] ++ emitElasticStmts ctx efIf thenBody
        if !elseBody.isEmpty then
          out := out ++ #[.simple 0x05] ++ emitElasticStmts ctx efIf elseBody
        out := out ++ #[.simple 0x0b, .simple 0x0b]

      | .tryTable fid catches body =>
        let ids := stmtsCallIds body
        let efGuard := emittedFrames.push none
        out := out ++
          #[.globalGet ctx.gState, .simple 0x45] ++
          emitInCallIdSet ctx.callIdxLocal ids ++
          #[.simple 0x72, .«if» .empty] ++
          emitTryTableCore ctx.blockTypeFor efGuard fid catches (fun efBody =>
            emitElasticStmts ctx efBody body) ++
          #[.simple 0x0b]

      | .tryLegacy fid caughtArmLocal body catches delegateFid =>
        let bodyIds := stmtsCallIds body
        let catchesIds := catches.foldl (init := #[]) fun acc (_, _, cb) => acc ++ stmtsCallIds cb
        let allIds := bodyIds ++ catchesIds
        let efGuard := emittedFrames.push none
        out := out ++
          #[.globalGet ctx.gState, .simple 0x45] ++
          emitInCallIdSet ctx.callIdxLocal allIds ++
          #[.simple 0x72, .«if» .empty]
        match delegateFid with
        | some dFid =>
          let dDepth := resolveFrameDepth efGuard dFid
          let efTry := efGuard.push (some fid)
          out := out ++ #[.tryLegacy .empty] ++ emitElasticStmts ctx efTry body ++ #[.delegate dDepth, .simple 0x0b]
        | none =>
          let hasUntypedCatchRethrow := catches.any fun (tagOpt, _, cb) =>
            tagOpt.isNone && stmtsHasRethrow fid cb
          if catchesIds.isEmpty || hasUntypedCatchRethrow then
            let efTry := efGuard.push (some fid)
            out := out ++ #[.tryLegacy .empty] ++ emitElasticStmts ctx efTry body
            for (tagOpt, cLocs, cBody) in catches do
              out := out.push (match tagOpt with | some t => .catchLegacy t | none => .simple 0x19)
              for ri in (List.range cLocs.size).reverse do
                out := out.push (.localSet cLocs[ri]!.1)
              out := out ++ emitRestoreDepthInCatch ctx
              let syncIns := cBody.foldl (init := #[]) fun acc st => acc ++ emitSyncStmt ctx.blockTypeFor efTry st
              out := out ++ isolateCallsForRethrow ctx.exportWrapOf syncIns
            out := out ++ #[.simple 0x0b, .simple 0x0b]
          else
            let efOuterBlk := efGuard.push (some fid)
            out := out.push (.block .empty)
            out := out ++
              #[.globalGet ctx.gState, .simple 0x45] ++
              emitInCallIdSet ctx.callIdxLocal bodyIds ++
              #[.simple 0x72, .«if» .empty,
                .globalGet ctx.gState, .simple 0x45, .«if» .empty,
                  .i32Const 0, .localSet caughtArmLocal,
                .simple 0x0b]
            let efTryIf := efOuterBlk.push none
            let efTry := efTryIf.push none
            out := out ++ #[.tryLegacy .empty] ++ emitElasticStmts ctx efTry body
            for ci in [:catches.size] do
              let (tagOpt, cLocs, _) := catches[ci]!
              out := out.push (match tagOpt with | some t => .catchLegacy t | none => .simple 0x19)
              for ri in (List.range cLocs.size).reverse do
                out := out.push (.localSet cLocs[ri]!.1)
              out := out ++ emitRestoreDepthInCatch ctx
              out := out ++ #[.i32Const ((ci + 1) : Int), .localSet caughtArmLocal]
            out := out ++ #[.simple 0x0b, .simple 0x0b]
            for ci in [:catches.size] do
              let (tagOpt, cLocs, cBody0) := catches[ci]!
              let cBody := match tagOpt with
                | some t => rewriteRethrow fid t cLocs cBody0
                | none => cBody0
              let armIds := stmtsCallIds cBody
              let condArm : Array Instr :=
                #[.globalGet ctx.gState, .simple 0x45,
                  .localGet caughtArmLocal, .i32Const ((ci + 1) : Int), .simple 0x46,
                  .simple 0x71] ++
                (if armIds.isEmpty then #[]
                 else
                   #[.globalGet ctx.gState, .i32Const 2, .simple 0x4f] ++ -- state >= 2 (2 or 3!)
                   emitInCallIdSet ctx.callIdxLocal armIds ++
                   #[.simple 0x71, .simple 0x72])
              let efArmIf := efOuterBlk.push none
              out := out ++ condArm ++ #[.«if» .empty] ++ emitElasticStmts ctx efArmIf cBody ++ #[.simple 0x0b]
            out := out ++ #[.simple 0x0b, .simple 0x0b]
      | _ => pure ()
  return out

/-- Build the `$__elastic_ensure(needed : i32)` memory-growth helper for `memory[spillMemIdx]`. -/
private def buildEnsureHelperBody (spillMemIdx gSp gLimit slabPages maxPages : Nat) : FuncBody :=
  -- param 0: needed (i32)
  -- local 1: curEnd (i32), local 2: availPages (i32), local 3: growPages (i32), local 4: oldPages (i32)
  let instrs : Array Instr := #[
    .globalGet gSp, .localGet 0, .simple 0x6a, .localTee 1,
    .globalGet gLimit, .simple 0x4b, -- i32.gt_u: curEnd > gLimit
    .«if» .empty,
      -- pagesNeeded = ((curEnd - gLimit) + 65535) >>> 16
      .localGet 1, .globalGet gLimit, .simple 0x6b,
      .i32Const 65535, .simple 0x6a,
      .i32Const 16, .simple 0x76, -- i32.shr_u
      .localTee 3,
      .i32Const (slabPages : Int), .simple 0x49, -- i32.lt_u
      .«if» .empty,
        .i32Const (slabPages : Int), .localSet 3,
      .simple 0x0b,
      -- availPages = maxPages - memory.size spillMemIdx
      .i32Const (maxPages : Int), .memorySize spillMemIdx, .simple 0x6b,
      .localTee 2,
      .localGet 3, .simple 0x49, -- availPages < growPages
      .«if» .empty,
        .localGet 2, .localSet 3,
      .simple 0x0b,
      -- If growPages == 0 (exceeded maxBytes cap) -> clean trap!
      .localGet 3, .simple 0x45,
      .«if» .empty, .simple 0x00, .simple 0x0b,
      -- oldPages = memory.grow spillMemIdx growPages
      .localGet 3, .memoryGrow spillMemIdx, .localTee 4,
      .i32Const (-1), .simple 0x46,
      .«if» .empty, .simple 0x00, .simple 0x0b,
      -- gLimit = (oldPages + growPages) << 16
      .localGet 4, .localGet 3, .simple 0x6a,
      .i32Const 16, .simple 0x74, -- i32.shl
      .globalSet gLimit,
    .simple 0x0b,
    .simple 0x0b -- function end
  ]
  { locals := #[{ count := 4, valType := .i32 }], instrs := instrs }

/--
Build a single dispatch chunk function `(localIdx : i32, curState : i32) -> ()` handling
up to 64 target functions via a compact `br_table` (keeping max Wasm block nesting ≤ 65!).
-/
private def buildDispatchChunkBody (m : WasmModule) (spillMemIdx gState : Nat)
    (chunkTargets : Array Nat) : FuncBody := Id.run do
  -- param 0: localIdx (0 .. chunkTargets.size - 1)
  -- param 1: curState (0 = fresh call loading args from mem1[0..], >=2 = rewind passing dummy args)
  -- locals 2..6: scratch return temps for i32, i64, f32, f64, v128
  let k := chunkTargets.size
  let tmpI32 := 2
  let tmpI64 := 3
  let tmpF32 := 4
  let tmpF64 := 5
  let mut hasV128 := false
  for fIdx in chunkTargets do
    if let some ft := m.getFunctionType? fIdx then
      if ft.results.any (· == .v128) then hasV128 := true
  let tmpV128 := 6
  let tmpFor : ValType → Nat
    | .i32 => tmpI32
    | .i64 => tmpI64
    | .f32 => tmpF32
    | .f64 => tmpF64
    | .v128 => tmpV128
    | _ => tmpI32

  -- Emit `block $done { block $case_{k-1} { ... block $case_0 { br_table [0..k-1] k } case_0; br k } ... case_{k-1}; br 0 } end`
  let mut instrs : Array Instr := #[.block .empty] -- $done (outermost)
  for _ in [:k] do
    instrs := instrs.push (.block .empty)
  let targets := Array.range k
  instrs := instrs ++ #[.localGet 0, .brTable targets k]

  for ci in [:k] do
    let fIdx := chunkTargets[ci]!
    let ft := m.getFunctionType? fIdx |>.getD { params := #[], results := #[] }
    let (paramOffs, _) := computeStageOffsets ft.params
    let (retOffs, _) := computeStageOffsets ft.results
    instrs := instrs.push (.simple 0x0b) -- end $case_ci
    -- Push arguments: if curState == 0 load from Staging Area, else dummy constants!
    if !ft.params.isEmpty then
      for pi in [:ft.params.size] do
        let (off, vt) := paramOffs[pi]!
        instrs := instrs ++ #[
          .localGet 1, .simple 0x45,
          .«if» (.valType vt)
        ] ++ emitStageLoadVal spillMemIdx off vt ++ #[
          .simple 0x05,
          emitDummyConst vt,
          .simple 0x0b
        ]
    instrs := instrs.push (.call fIdx)
    -- Pop results into temps and store into Staging Area iff `gState == 0`!
    if !ft.results.isEmpty then
      for ri in (List.range ft.results.size).reverse do
        instrs := instrs.push (.localSet (tmpFor ft.results[ri]!))
      instrs := instrs ++ #[.globalGet gState, .simple 0x45, .«if» .empty]
      for ri in [:ft.results.size] do
        let (off, vt) := retOffs[ri]!
        instrs := instrs ++ emitStageStoreLocal spillMemIdx off vt (tmpFor vt)
      instrs := instrs.push (.simple 0x0b)
    -- Break to `$done` (depth = k - 1 - ci)
    instrs := instrs.push (.br (k - 1 - ci))

  instrs := instrs.push (.simple 0x0b) -- end $done
  instrs := instrs.push (.simple 0x0b) -- function end

  let mut decls : Array LocalDecl := #[
    { count := 1, valType := .i32 },
    { count := 1, valType := .i64 },
    { count := 1, valType := .f32 },
    { count := 1, valType := .f64 }
  ]
  if hasV128 then decls := decls.push { count := 1, valType := .v128 }
  return { locals := decls, instrs := instrs }

/-- Emit binary-search dispatch over `chunkFuncs[lo..hi)` on `chunkIdxLocal` (max nesting ≤ log2(numChunks)!). -/
private partial def emitChunkBinarySearch (chunkFuncs : Array Nat) (chunkIdxLocal localIdxLocal curStateLocal : Nat)
    (lo hi : Nat) : Array Instr :=
  if hi <= lo then #[.simple 0x00]
  else if lo + 1 == hi then
    #[.localGet localIdxLocal, .localGet curStateLocal, .call chunkFuncs[lo]!]
  else
    let mid := (lo + hi) / 2
    #[.localGet chunkIdxLocal, .i32Const (mid : Int), .simple 0x49, .«if» .empty] ++
    emitChunkBinarySearch chunkFuncs chunkIdxLocal localIdxLocal curStateLocal lo mid ++
    #[.simple 0x05] ++
    emitChunkBinarySearch chunkFuncs chunkIdxLocal localIdxLocal curStateLocal mid hi ++
    #[.simple 0x0b]

/--
Build the flat `__elastic_trampoline(initNextFn : i32) -> ()` loop.
Precondition: Caller pushed its own parent segment root `fid` onto `memory[spillMemIdx]`
and incremented `gSegDepth` by 1. Runs `initNextFn` and all nested segments iteratively
at constant native depth until `gSegDepth` returns to `baseSegDepth`, propagating both
normal return values (in Staging Area `mem1[0..]`) and `$__cpp_exception` payloads!
-/
private def buildTrampolineBody (spillMemIdx gDepth gState gSp gNextFn gSegDepth ensureFn : Nat)
    (chunkFuncs : Array Nat) (exnCfg? : Option (Nat × ValType × Bool)) : FuncBody := Id.run do
  -- param 0: initNextFn (i32)
  -- local 1: baseSegDepth (i32)
  -- local 2: curFn (i32)
  -- local 3: curState (i32)
  -- local 4: threw (i32)
  -- local 5: chunkIdx (i32)
  -- local 6: localIdx (i32)
  -- local 7 (optional): exnTmp (exnVt)
  let baseSegDepth := 1
  let curFn := 2
  let curState := 3
  let threw := 4
  let chunkIdx := 5
  let localIdx := 6
  let exnTmp := 7

  let dispatchCall : Array Instr :=
    #[.localGet curFn, .i32Const 6, .simple 0x76, .localSet chunkIdx,
      .localGet curFn, .i32Const 63, .simple 0x71, .localSet localIdx] ++
    emitChunkBinarySearch chunkFuncs chunkIdx localIdx curState 0 chunkFuncs.size

  let guardedDispatch : Array Instr :=
    match exnCfg? with
    | none => dispatchCall
    | some (tagIdx, exnVt, useLegacy) =>
      if useLegacy then
        #[.tryLegacy .empty] ++ dispatchCall ++ #[
          .catchLegacy tagIdx,
          .localSet exnTmp
        ] ++ emitStageStoreLocal spillMemIdx 0 exnVt exnTmp ++ #[
          .i32Const 1, .localSet threw,
          .i32Const 0, .globalSet gState,
          .simple 0x0b
        ]
      else
        #[.block .empty, .block (.valType exnVt), .tryTable .empty #[.catch tagIdx 0]] ++
        dispatchCall ++ #[
          .simple 0x0b, -- end try_table
          .br 1,        -- normal exit -> $done
          .simple 0x0b, -- end $caught
          .localSet exnTmp
        ] ++ emitStageStoreLocal spillMemIdx 0 exnVt exnTmp ++ #[
          .i32Const 1, .localSet threw,
          .i32Const 0, .globalSet gState,
          .simple 0x0b  -- end $done
        ]

  let finishThrow : Array Instr :=
    match exnCfg? with
    | none => #[]
    | some (tagIdx, exnVt, _) =>
      #[.localGet threw, .«if» .empty] ++
      emitStageLoadVal spillMemIdx 0 exnVt ++ #[.throw tagIdx, .simple 0x0b]

  let spStoreMa : MemArg := { align := 0, offset := 0, memIdx := some spillMemIdx }
  let spLoadMa : MemArg := { align := 0, offset := 0, memIdx := some spillMemIdx }

  let instrs : Array Instr := #[
    .globalGet gSegDepth, .i32Const 1, .simple 0x6b, .localSet baseSegDepth,
    .localGet 0, .localSet curFn,
    .i32Const 0, .localSet curState,
    .loop .empty,
      .i32Const 0, .globalSet gDepth,
      .localGet curState, .globalSet gState,
      .i32Const 0, .localSet threw
  ] ++ guardedDispatch ++ #[
      -- Did the segment spill (`gState == 1`)?
      .globalGet gState, .i32Const 1, .simple 0x46,
      .«if» .empty,
        -- Push `curFn` onto Segment-Root Stack in `memory[spillMemIdx]`
        .i32Const 4, .call ensureFn,
        .globalGet gSp, .localGet curFn, .memOp 0x36 spStoreMa,
        .globalGet gSp, .i32Const 4, .simple 0x6a, .globalSet gSp,
        .globalGet gSegDepth, .i32Const 1, .simple 0x6a, .globalSet gSegDepth,
        .globalGet gNextFn, .localSet curFn,
        .i32Const 0, .localSet curState,
        .br 1, -- continue $loop!
      .simple 0x05,
        -- Segment finished! Pop parent segment root if `gSegDepth > baseSegDepth`
        .globalGet gSegDepth, .localGet baseSegDepth, .simple 0x4b, -- i32.gt_u
        .«if» .empty,
          .globalGet gSp, .i32Const 4, .simple 0x6b, .localTee localIdx, .globalSet gSp,
          .localGet localIdx, .memOp 0x28 spLoadMa, .localSet curFn,
          .globalGet gSegDepth, .i32Const 1, .simple 0x6b, .globalSet gSegDepth,
          -- Next state: 3 (rewind-throw) if threw, else 2 (rewind-return)
          .i32Const 3, .i32Const 2, .localGet threw, .simple 0x1b, .localSet curState,
          .br 2, -- continue $loop!
        .simple 0x0b,
      .simple 0x0b,
    .simple 0x0b, -- end loop
    .i32Const 0, .globalSet gState
  ] ++ finishThrow ++ #[.simple 0x0b] -- function end

  let mut decls : Array LocalDecl := #[{ count := 6, valType := .i32 }]
  if let some (_, exnVt, _) := exnCfg? then
    decls := decls.push { count := 1, valType := exnVt }
  return { locals := decls, instrs := instrs }

/--
Build a boundary wrapper for instrumented function `fIdx` (with compact ID `fid`):
- When `alwaysRoot = true` (`export_wrap_f`, used for exports, `start`, and `-sELASTIC_STACK_ONLY`
  callers): ALWAYS saves `gDepth`, sets `gDepth := 0`, calls `fIdx`, runs trampoline if `gState == 1`,
  and restores `gDepth` (including on uncaught exceptions!).
- When `alwaysRoot = false` (`table_wrap_f`, used for internal callers & table entries):
  if `gDepth != 0`, forwards directly to `fIdx`; if `gDepth == 0`, acts as a trampoline root!
-/
private def buildBoundaryWrapperBody (ft : FuncType) (fIdx fid : Nat)
    (spillMemIdx gDepth gState gSp gNextFn gSegDepth ensureFn trampFn : Nat)
    (exnCfg? : Option (Nat × ValType × Bool)) (alwaysRoot : Bool) : FuncBody := Id.run do
  let nParams := ft.params.size
  let savedDepthLocal := nParams
  let mut nextLoc := nParams + 1
  let mut retLocs : Array (Nat × ValType) := #[]
  for rt in ft.results do
    retLocs := retLocs.push (nextLoc, rt)
    nextLoc := nextLoc + 1
  let (retOffs, _) := computeStageOffsets ft.results
  let spMa : MemArg := { align := 0, offset := 0, memIdx := some spillMemIdx }

  let mut pushArgs : Array Instr := Array.mkEmpty nParams
  for p in [:nParams] do pushArgs := pushArgs.push (.localGet p)

  let mut saveRets : Array Instr := #[]
  for ri in (List.range retLocs.size).reverse do
    saveRets := saveRets.push (.localSet retLocs[ri]!.1)

  let mut loadStagedRets : Array Instr := #[]
  for ri in [:retLocs.size] do
    let (dstLoc, _) := retLocs[ri]!
    let (off, vt) := retOffs[ri]!
    loadStagedRets := loadStagedRets ++ emitStageLoadVal spillMemIdx off vt |>.push (.localSet dstLoc)

  let mut pushRets : Array Instr := Array.mkEmpty retLocs.size
  for (rl, _) in retLocs do pushRets := pushRets.push (.localGet rl)

  let rootCore : Array Instr :=
    pushArgs ++ #[.call fIdx] ++ saveRets ++ #[
      .globalGet gState, .i32Const 1, .simple 0x46,
      .«if» .empty,
        .i32Const 4, .call ensureFn,
        .globalGet gSp, .i32Const (fid : Int), .memOp 0x36 spMa,
        .globalGet gSp, .i32Const 4, .simple 0x6a, .globalSet gSp,
        .globalGet gSegDepth, .i32Const 1, .simple 0x6a, .globalSet gSegDepth,
        .globalGet gNextFn, .call trampFn
    ] ++ loadStagedRets ++ #[.simple 0x0b]

  let mut decls : Array LocalDecl := #[{ count := 1, valType := .i32 }]
  for rt in ft.results do decls := decls.push { count := 1, valType := rt }

  if !alwaysRoot then
    let instrs : Array Instr := #[
      .globalGet gDepth, .i32Const 0, .simple 0x47, -- gDepth != 0 -> inside S_target!
      .«if» .empty
    ] ++ pushArgs ++ #[.call fIdx, .simple 0x0f, .simple 0x0b] ++
      rootCore ++ pushRets ++ #[.simple 0x0b]
    return { locals := decls, instrs := instrs }
  else
    -- Always save/zero/restore `gDepth` (even across uncaught exceptions!)
    let bodyWithExn : Array Instr :=
      match exnCfg? with
      | none =>
        #[.globalGet gDepth, .localSet savedDepthLocal,
          .i32Const 0, .globalSet gDepth] ++ rootCore ++ #[
          .localGet savedDepthLocal, .globalSet gDepth
        ] ++ pushRets ++ #[.simple 0x0b]
      | some (tagIdx, exnVt, useLegacy) =>
        let exnLoc := nextLoc
        let _ := exnLoc
        if useLegacy then
          #[.globalGet gDepth, .localSet savedDepthLocal,
            .i32Const 0, .globalSet gDepth,
            .tryLegacy .empty] ++ rootCore ++ #[
            .catchLegacy tagIdx,
            .localGet savedDepthLocal, .globalSet gDepth,
            .throw tagIdx,
            .simple 0x0b,
            .localGet savedDepthLocal, .globalSet gDepth
          ] ++ pushRets ++ #[.simple 0x0b]
        else
          #[.globalGet gDepth, .localSet savedDepthLocal,
            .i32Const 0, .globalSet gDepth,
            .block .empty,
              .block (.valType exnVt),
                .tryTable .empty #[.catch tagIdx 0]
          ] ++ rootCore ++ #[
                .simple 0x0b,
                .br 1,
              .simple 0x0b,
              .localGet savedDepthLocal, .globalSet gDepth,
              .throw tagIdx,
            .simple 0x0b,
            .localGet savedDepthLocal, .globalSet gDepth
          ] ++ pushRets ++ #[.simple 0x0b]
    return { locals := decls, instrs := bodyWithExn }

/--
Formally verified translation validator for `applyElasticStackPass`:
Checks directly on the `(orig, out)` Wasm modules:
1. Imports and Data segments are preserved bit-for-bit identically (`out.imports == orig.imports`, `out.datas == orig.datas`).
2. Exactly one private, non-shared, 0-initial-page memory (`spillMemIdx`) was appended; all original memories untouched.
3. Every original export in `orig.exports` is preserved in `out.exports` with identical `name`, `kind`, and `FuncType`.
4. **SCC Boundary Completeness**: No uninstrumented original function (`u ∉ targetSet`) contains any direct
   `.call f` or `.returnCall f` targeting an unwrapped `f ∈ targetSet`!
5. **Memory 0 Isolation**: Every generated helper/trampoline/wrapper function (`ci ≥ orig.codes.size`)
   performs memory operations ONLY on `memIdx = some spillMemIdx` (never touches Memory 0!).
-/
def validateElasticModule (orig out : WasmModule) (targetSet : Std.HashSet Nat) (spillMemIdx : Nat) : Bool := Id.run do
  if targetSet.isEmpty then
    return out.codes.size == orig.codes.size && out.exports.size == orig.exports.size

  -- 1. Imports & Datas preserved verbatim
  if out.imports != orig.imports then return false
  if out.datas.size != orig.datas.size then return false
  for i in [:orig.datas.size] do
    if out.datas[i]!.flags != orig.datas[i]!.flags ||
       out.datas[i]!.memIdx != orig.datas[i]!.memIdx ||
       out.datas[i]!.data != orig.datas[i]!.data then
      return false

  -- 2. Private spill memory appended cleanly; original memories untouched
  if out.memories.size != orig.memories.size + 1 then return false
  for i in [:orig.memories.size] do
    if out.memories[i]! != orig.memories[i]! then return false
  let spillLim := out.memories[orig.memories.size]!
  if spillLim.initial != 0 || spillLim.isShared || spillLim.is64 then return false

  -- 3. Every original export preserved with identical name, kind, and FuncType
  if out.exports.size != orig.exports.size then return false
  for i in [:orig.exports.size] do
    let e0 := orig.exports[i]!
    let e1 := out.exports[i]!
    if e0.name != e1.name || e0.kind != e1.kind then return false
    if e0.kind == .func then
      if orig.getFunctionType? e0.index != out.getFunctionType? e1.index then
        return false

  -- 4. SCC boundary completeness: no uninstrumented original function directly calls an unwrapped target
  let nImp := orig.numImportedFuncs
  for ci in [:orig.codes.size] do
    let fIdx := nImp + ci
    if !targetSet.contains fIdx then
      for ins in out.codes[ci]!.instrs do
        match ins with
        | .call g | .returnCall g =>
          if targetSet.contains g then return false
        | _ => pure ()

  -- 5. Memory 0 isolation: generated runtime/trampoline/wrapper functions ONLY access `spillMemIdx`
  for ci in [orig.codes.size : out.codes.size] do
    for ins in out.codes[ci]!.instrs do
      match ins with
      | .memOp _ ma | .simdMem _ ma | .simdMemLane _ ma _ | .atomicMem _ ma =>
        if ma.memIdx != some spillMemIdx then return false
      | .memorySize mi | .memoryGrow mi | .memoryFill mi =>
        if mi != spillMemIdx then return false
      | .memoryCopy d s =>
        if d != spillMemIdx || s != spillMemIdx then return false
      | .memoryInit _ mi =>
        if mi != spillMemIdx then return false
      | _ => pure ()

  return true

/--
Pure body rewriter for Elastic Linear Stack introspection intrinsics (`() -> i32`):
- `__lean_emscripten_elastic_stack_bytes` → returns current thread's live spill bytes (`global.get gSp`)
- `__lean_emscripten_elastic_stack_limit` → returns configured spill byte ceiling (`i32.const maxBytes`)
- `__lean_emscripten_elastic_stack_depth` → returns current thread's native segment depth (`global.get gDepth`)
Any other symbol name returns `none` (left untouched).
-/
def rewriteElasticIntrinsicBody (nm : String) (gSp gDepth maxBytes : Nat) : Option FuncBody :=
  if nm == "__lean_emscripten_elastic_stack_bytes" then
    some { locals := #[], instrs := #[.globalGet gSp, .i32Const 256, .simple 0x6b, .simple 0x0b] }
  else if nm == "__lean_emscripten_elastic_stack_limit" then
    some { locals := #[], instrs := #[.i32Const (Int.ofNat maxBytes), .simple 0x0b] }
  else if nm == "__lean_emscripten_elastic_stack_depth" then
    some { locals := #[], instrs := #[.globalGet gDepth, .simple 0x0b] }
  else
    none

/--
Apply the Pure-Wasm Pthread-Safe Elastic Linear Stack transformation to `m`.
When no cyclic SCCs (or `-sELASTIC_STACK_ONLY` targets) exist, returns `m` untouched.
-/
def applyElasticStackPass (m : WasmModule) (cfg : ElasticStackConfig := {}) : ElasticStackResult := Id.run do
  let segDepth := max 1 cfg.segmentDepth
  let initTargets := computeElasticTargetSet m cfg
  if initTargets.isEmpty then
    return { wasmModule := m, instrumentedCount := 0, targetSet := {}, spillMemIdx := 0, validated := true }

  let memIs64 :=
    (m.memories[0]?.map (·.is64) |>.getD false) ||
    (m.imports.any fun imp => match imp.desc with | .memory lim => lim.is64 | _ => false)

  let mut globalTypes : Array ValType := #[]
  for imp in m.imports do
    if let .global vt _ := imp.desc then globalTypes := globalTypes.push vt
  for g in m.globals do globalTypes := globalTypes.push g.valType

  let mut tblTypes : Array TableType := #[]
  for imp in m.imports do
    if let .table tt := imp.desc then tblTypes := tblTypes.push tt
  for tt in m.tables do tblTypes := tblTypes.push tt
  let tbl64 (i : Nat) : Bool := (tblTypes[i]?.map (·.limits.is64)).getD false
  let tblElem (i : Nat) : ValType := (tblTypes[i]?.map (·.elemType)).getD .funcref

  -- Pre-flatten candidate targets so any unsupported WasmGC body is excluded cleanly before emitting globals/wrappers
  let nImp := m.numImportedFuncs
  let mut flattenedMap : Std.HashMap Nat (Array ASStmt × Array (Nat × ValType) × Array ValType × Nat) := {}
  let mut finalTargetList : Array Nat := #[]
  let mut finalTargetSet : Std.HashSet Nat := {}
  let mut maxSigBytes : Nat := 16

  for ci in [:m.codes.size] do
    let fIdx := nImp + ci
    if !initTargets.contains fIdx then continue
    let some ft := m.getFunctionType? fIdx | continue
    let some flat := flattenToASStmt m ft m.codes[ci]! globalTypes memIs64 tbl64 tblElem initTargets cfg.ignoreIndirect
      | continue
    -- Note: even if totalCalls == 0 (unlikely in a cycle, possible with `-sELASTIC_STACK_ONLY`), still safe to instrument!
    flattenedMap := flattenedMap.insert fIdx flat
    finalTargetList := finalTargetList.push fIdx
    finalTargetSet := finalTargetSet.insert fIdx
    let (_, pBytes) := computeStageOffsets ft.params
    let (_, rBytes) := computeStageOffsets ft.results
    maxSigBytes := max maxSigBytes (max pBytes rBytes)

  if finalTargetList.isEmpty then
    return { wasmModule := m, instrumentedCount := 0, targetSet := {}, spillMemIdx := 0, validated := true }

  -- If any initTarget failed to flatten, re-flatten with exact `finalTargetSet` so call sites match 100%
  if finalTargetSet.size < initTargets.size then
    flattenedMap := {}
    let mut kept : Array Nat := #[]
    for fIdx in finalTargetList do
      let ci := fIdx - nImp
      let some ft := m.getFunctionType? fIdx | continue
      if let some flat := flattenToASStmt m ft m.codes[ci]! globalTypes memIs64 tbl64 tblElem finalTargetSet cfg.ignoreIndirect then
        flattenedMap := flattenedMap.insert fIdx flat
        kept := kept.push fIdx
    finalTargetList := kept
    finalTargetSet := Std.HashSet.ofList kept.toList

  let exnCfg? := detectExceptionConfig m
  let exnTag? := exnCfg?.map fun (ti, vt, _) => (ti, vt)

  -- 1. Append private disjoint continuation memory (`memory[spillMemIdx]`, initial=0, non-shared, 32-bit)
  let spillMemIdx := m.numImportedMemories + m.memories.size
  let slabPages := max 1 ((cfg.slabBytes + 65535) / 65536)
  let maxPages := max slabPages ((cfg.maxBytes + 65535) / 65536)
  let argBufSize := max 256 (alignMemory (maxSigBytes + 16) 16)

  let mut mod : WasmModule := {
    m with
    memories := m.memories.push { flags := limitsHasMax, initial := 0, maximum := some maxPages }
  }

  -- 2. Append 7 private mutable `i32` thread-local globals
  let gBase := mod.numImportedGlobals + mod.globals.size
  let gDepth    := gBase
  let gState    := gBase + 1
  let gSp       := gBase + 2
  let gLimit    := gBase + 3
  let gNextFn   := gBase + 4
  let gIsLeaf   := gBase + 5
  let gSegDepth := gBase + 6
  mod := {
    mod with
    globals := mod.globals
      |>.push { valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] }
      |>.push { valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] }
      |>.push { valType := .i32, mutable := true, init := #[.i32Const (argBufSize : Int), .simple 0x0b] }
      |>.push { valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] }
      |>.push { valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] }
      |>.push { valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] }
      |>.push { valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] }
  }

  -- 3. Intern helper function types
  let (mod1, i32VoidT) := mod.internFuncType { params := #[.i32], results := #[] }
  let (mod2, i32i32VoidT) := mod1.internFuncType { params := #[.i32, .i32], results := #[] }
  mod := mod2

  -- Reserve function indices for:
  -- - `ensureFn` (1 func)
  -- - `chunkFuncs` (`numChunks` funcs, 64 targets per chunk)
  -- - `trampFn` (1 func)
  -- - `tableWrapOf[f]` (1 per target)
  -- - `exportWrapOf[f]` (1 per target, used for exports / `start` / rethrow isolation / `-sELASTIC_STACK_ONLY`)
  let helperBase := mod.numImportedFuncs + mod.funcTypes.size
  let ensureFn := helperBase
  let chunkSize : Nat := 64
  let numChunks := (finalTargetList.size + chunkSize - 1) / chunkSize
  let chunkBase := ensureFn + 1
  let mut chunkFuncs : Array Nat := Array.mkEmpty numChunks
  for c in [:numChunks] do chunkFuncs := chunkFuncs.push (chunkBase + c)
  let trampFn := chunkBase + numChunks
  let wrapBase := trampFn + 1

  let mut fidOf : Std.HashMap Nat Nat := {}
  let mut tableWrapOf : Std.HashMap Nat Nat := {}
  let mut exportWrapOf : Std.HashMap Nat Nat := {}
  let onlyMode := !cfg.onlyList.isEmpty

  for k in [:finalTargetList.size] do
    let fIdx := finalTargetList[k]!
    fidOf := fidOf.insert fIdx k
    let tw := wrapBase + 2 * k
    let ew := wrapBase + 2 * k + 1
    tableWrapOf := tableWrapOf.insert fIdx (if onlyMode then ew else tw)
    exportWrapOf := exportWrapOf.insert fIdx ew

  -- 4. Instrument every target function body in `finalTargetList`
  let mut newCodes := mod.codes
  for k in [:finalTargetList.size] do
    let fIdx := finalTargetList[k]!
    let ci := fIdx - nImp
    let some ft := mod.getFunctionType? fIdx | continue
    let some (stmts, funcRetLocals, flatLocalTypes, _) := flattenedMap.get? fIdx | continue

    -- Pre-intern multi-value `try_table` trampoline block types
    let multiSigs := stmts.foldl (init := #[]) fun acc st => collectMultiResultSigs st acc
    let mut multiSigMap : Std.HashMap (Array ValType) Nat := {}
    for sig in multiSigs do
      if !multiSigMap.contains sig then
        let (mod', tidx) := mod.internFuncType { params := #[], results := sig }
        mod := mod'
        multiSigMap := multiSigMap.insert sig tidx
    let blockTypeFor (ts : Array ValType) : BlockType :=
      if ts.isEmpty then .empty
      else if ts.size == 1 then .valType ts[0]!
      else match multiSigMap.get? ts with
        | some tidx => .typeIdx tidx
        | none => .empty

    -- Allocate Elastic Stack bookkeeping locals (NOT saved in spill frame!)
    let numSavedLocals := flatLocalTypes.size
    let callIdxLocal    := numSavedLocals
    let isLeafLocal     := numSavedLocals + 1
    let entryDepthLocal := numSavedLocals + 2
    let savePtrLocal    := numSavedLocals + 3
    let retTmpI32       := numSavedLocals + 4
    let retTmpI64       := numSavedLocals + 5
    let retTmpF32       := numSavedLocals + 6
    let retTmpF64       := numSavedLocals + 7
    let mut finalLocalTypes := flatLocalTypes
      |>.push .i32 |>.push .i32 |>.push .i32 |>.push .i32
      |>.push .i32 |>.push .i64 |>.push .f32 |>.push .f64
    let mut extraTmpMap : Std.HashMap ValType Nat := {}
    for extraVt in #[ValType.v128, ValType.funcref, ValType.externref, ValType.exnref] do
      if flatLocalTypes.any (· == extraVt) then
        extraTmpMap := extraTmpMap.insert extraVt finalLocalTypes.size
        finalLocalTypes := finalLocalTypes.push extraVt
    let retTmpFor : ValType → Nat
      | .i32 => retTmpI32
      | .i64 => retTmpI64
      | .f32 => retTmpF32
      | .f64 => retTmpF64
      | vt => (extraTmpMap.get? vt).getD retTmpI32

    -- Frame layout in `memory[spillMemIdx]`: `[callIdx (4B) | isLeaf (4B) | storable locals...]`
    let mut frameSize : Nat := 8
    let mut localOffsets : Array (Nat × ValType × Nat) := Array.mkEmpty numSavedLocals
    for li in [:numSavedLocals] do
      let vt := flatLocalTypes[li]!
      if let some sz := valTypeByteSize vt then
        localOffsets := localOffsets.push (li, vt, frameSize)
        frameSize := frameSize + sz

    let (paramOffs, _) := computeStageOffsets ft.params
    let spMa0 : MemArg := { align := 0, offset := 0, memIdx := some spillMemIdx }
    let spMa4 : MemArg := { align := 0, offset := 4, memIdx := some spillMemIdx }

    -- Prologue:
    -- 1. Capture entryDepthLocal := gDepth
    -- 2. If state == 0: check `entryDepthLocal >= segDepth` -> stage params, set state=1/isLeaf=1/nextFn=k, return dummy;
    --    else increment `gDepth := entryDepthLocal + 1`.
    -- 3. Else (state == 2 or 3): pop frame from `memory[spillMemIdx]`, restore callIdx/isLeaf/locals, increment `gDepth`!
    let mut stageParamsIns : Array Instr := #[]
    for pi in [:ft.params.size] do
      let (off, vt) := paramOffs[pi]!
      stageParamsIns := stageParamsIns ++ emitStageStoreLocal spillMemIdx off vt pi

    let mut dummyRets : Array Instr := Array.mkEmpty ft.results.size
    for rt in ft.results do dummyRets := dummyRets.push (emitDummyConst rt)

    let mut restoreLocalsIns : Array Instr := #[]
    for (li, vt, off) in localOffsets do
      restoreLocalsIns := restoreLocalsIns ++ emitSpillLoadLocal spillMemIdx savePtrLocal off vt li

    let prologue : Array Instr := #[
      .globalGet gDepth, .localSet entryDepthLocal,
      .globalGet gState, .simple 0x45,
      .«if» .empty,
        .localGet entryDepthLocal, .i32Const (segDepth : Int), .simple 0x4f, -- i32.ge_u
        .«if» .empty,
          .i32Const 4, .call ensureFn
    ] ++ stageParamsIns ++ #[
          .i32Const (k : Int), .globalSet gNextFn,
          .i32Const 1, .globalSet gIsLeaf,
          .i32Const 1, .globalSet gState
    ] ++ dummyRets ++ #[
          .simple 0x0f, -- return dummy immediately to trigger unwind!
        .simple 0x0b,
        .localGet entryDepthLocal, .i32Const 1, .simple 0x6a, .globalSet gDepth,
      .simple 0x05,
        -- Rewind entry (`state == 2` or `state == 3`): pop & restore saved frame
        .globalGet gSp, .i32Const (frameSize : Int), .simple 0x6b,
        .localTee savePtrLocal, .globalSet gSp,
        .localGet savePtrLocal, .memOp 0x28 spMa0, .localSet callIdxLocal,
        .localGet savePtrLocal, .memOp 0x28 spMa4, .localSet isLeafLocal
    ] ++ restoreLocalsIns ++ #[
        .localGet entryDepthLocal, .i32Const 1, .simple 0x6a, .globalSet gDepth,
      .simple 0x0b
    ]

    -- Lower body statements; also redirect any `.refFunc t` (for `t ∈ finalTargetSet`) to `tableWrapOf[t]`
    let unwindFid : Nat := 999999999
    let ctx : ElasticEmitCtx := {
      spillMemIdx := spillMemIdx
      gState := gState
      gDepth := gDepth
      gIsLeaf := gIsLeaf
      callIdxLocal := callIdxLocal
      isLeafLocal := isLeafLocal
      entryDepthLocal := entryDepthLocal
      unwindFid := unwindFid
      retTmpFor := retTmpFor
      blockTypeFor := blockTypeFor
      exnTag? := exnTag?
      exportWrapOf := exportWrapOf
    }
    let initFrames : Array (Option Nat) := #[some unwindFid, some 0]
    let loweredBody0 := emitElasticStmts ctx initFrames stmts
    let loweredBody := loweredBody0.map fun ins =>
      match ins with
      | .refFunc f => match tableWrapOf.get? f with | some w => .refFunc w | none => ins
      | other => other

    let mut normalRet : Array Instr := #[.localGet entryDepthLocal, .globalSet gDepth]
    for (rl, _) in funcRetLocals do normalRet := normalRet.push (.localGet rl)
    normalRet := normalRet.push (.simple 0x0f)

    -- Unwind epilogue: ensure capacity, save `(callIdx, isLeaf, locals)`, advance `gSp`, restore `gDepth`, return dummy
    let mut storeLocalsIns : Array Instr := #[]
    for (li, vt, off) in localOffsets do
      storeLocalsIns := storeLocalsIns ++ emitSpillStoreLocal spillMemIdx savePtrLocal off vt li

    let epilogue : Array Instr := #[
      .i32Const (frameSize : Int), .call ensureFn,
      .globalGet gSp, .localTee savePtrLocal,
      .localGet callIdxLocal, .memOp 0x36 spMa0,
      .localGet savePtrLocal, .localGet isLeafLocal, .memOp 0x36 spMa4
    ] ++ storeLocalsIns ++ #[
      .localGet savePtrLocal, .i32Const (frameSize : Int), .simple 0x6a, .globalSet gSp,
      .localGet entryDepthLocal, .globalSet gDepth
    ] ++ dummyRets ++ #[.simple 0x0b] -- function end

    let fullInstrs : Array Instr :=
      prologue ++
      #[.block .empty, .block .empty] ++
      loweredBody ++
      #[.simple 0x0b] ++ normalRet ++ #[.simple 0x0b] ++
      epilogue

    let nonParamLocals := finalLocalTypes.extract ft.params.size finalLocalTypes.size
    newCodes := newCodes.set! ci {
      locals := packLocalDecls nonParamLocals
      instrs := fullInstrs
    }

  -- 5. Redirect direct calls & ref.func in ALL uninstrumented original functions to `tableWrapOf`
  for ci in [:m.codes.size] do
    let fIdx := nImp + ci
    if finalTargetSet.contains fIdx then continue
    let body := newCodes[ci]!
    let mut changed := false
    let mut outIns : Array Instr := Array.mkEmpty body.instrs.size
    for ins in body.instrs do
      match ins with
      | .call g =>
        match tableWrapOf.get? g with
        | some w => outIns := outIns.push (.call w); changed := true
        | none => outIns := outIns.push ins
      | .returnCall g =>
        match tableWrapOf.get? g with
        | some w => outIns := outIns.push (.returnCall w); changed := true
        | none => outIns := outIns.push ins
      | .refFunc g =>
        match tableWrapOf.get? g with
        | some w => outIns := outIns.push (.refFunc w); changed := true
        | none => outIns := outIns.push ins
      | _ => outIns := outIns.push ins
    if changed then
      newCodes := newCodes.set! ci { body with instrs := outIns }

  -- 5b. Rewrite any linked Elastic Stack introspection intrinsics (`() -> i32`) in place
  -- so C/C++ and JS callers observe live per-thread spill bytes, limit, and native segment depth!
  let ns := parseNameSection m
  let mut expNameByFn : Std.HashMap Nat String := {}
  for ex in m.exports do
    if ex.kind == .func then expNameByFn := expNameByFn.insert ex.index ex.name
  let effectiveMaxBytes := maxPages * 65536
  for ci in [:m.codes.size] do
    let fIdx := nImp + ci
    if finalTargetSet.contains fIdx then continue
    if let some ft := m.getFunctionType? fIdx then
      if ft.params.isEmpty && ft.results == #[.i32] then
        let fnNm? := match ns.funcNames.get? fIdx with
          | some nm => some nm
          | none => expNameByFn.get? fIdx
        if let some nm := fnNm? then
          if let some intrBody := rewriteElasticIntrinsicBody nm gSp gDepth effectiveMaxBytes then
            newCodes := newCodes.set! ci intrBody

  -- 6. Build helper functions (`ensureFn`, `chunkFuncs`, `trampFn`, and per-target `tableWrap`/`exportWrap`)
  let mut extraFuncTypes : Array Nat := #[i32VoidT]
  let mut extraCodes : Array FuncBody := #[buildEnsureHelperBody spillMemIdx gSp gLimit slabPages maxPages]

  for c in [:numChunks] do
    let lo := c * chunkSize
    let hi := min finalTargetList.size (lo + chunkSize)
    let chunkTargets := finalTargetList.extract lo hi
    extraFuncTypes := extraFuncTypes.push i32i32VoidT
    extraCodes := extraCodes.push (buildDispatchChunkBody mod spillMemIdx gState chunkTargets)

  extraFuncTypes := extraFuncTypes.push i32VoidT
  extraCodes := extraCodes.push (buildTrampolineBody spillMemIdx gDepth gState gSp gNextFn gSegDepth ensureFn chunkFuncs exnCfg?)

  for k in [:finalTargetList.size] do
    let fIdx := finalTargetList[k]!
    let tidx := mod.getFunctionTypeIdx? fIdx |>.getD 0
    let ft := mod.types[tidx]?.getD { params := #[], results := #[] }
    let twBody := buildBoundaryWrapperBody ft fIdx k spillMemIdx gDepth gState gSp gNextFn gSegDepth ensureFn trampFn exnCfg? false
    let ewBody := buildBoundaryWrapperBody ft fIdx k spillMemIdx gDepth gState gSp gNextFn gSegDepth ensureFn trampFn exnCfg? true
    extraFuncTypes := extraFuncTypes.push tidx |>.push tidx
    extraCodes := extraCodes.push twBody |>.push ewBody

  -- 7. Redirect exports, `start`, element table segments, and global `ref.func` initializers
  let newExports := mod.exports.map fun ex =>
    if ex.kind == .func then
      match exportWrapOf.get? ex.index with
      | some ew => { ex with index := ew }
      | none => ex
    else ex

  let newStart := mod.start.map fun s => exportWrapOf.getD s s

  let newElems := mod.elements.map fun el =>
    match el with
    | .activeFuncs offExpr fidxs =>
      .activeFuncs offExpr (fidxs.map fun f => tableWrapOf.getD f f)
    | other => other

  let newGlobals := mod.globals.map fun g =>
    { g with init := g.init.map fun ins =>
        match ins with
        | .refFunc f => match tableWrapOf.get? f with | some w => .refFunc w | none => ins
        | other => other }

  let outMod : WasmModule := {
    mod with
    funcTypes := mod.funcTypes ++ extraFuncTypes
    codes := newCodes ++ extraCodes
    exports := newExports
    start := newStart
    elements := newElems
    globals := newGlobals
  }

  -- 8. Run formally verified translation validator before committing!
  let isValid := if cfg.validate then validateElasticModule m outMod finalTargetSet spillMemIdx else true
  if !isValid then
    return { wasmModule := m, instrumentedCount := 0, targetSet := {}, spillMemIdx := 0, validated := false }

  return {
    wasmModule := outMod
    instrumentedCount := finalTargetList.size
    targetSet := finalTargetSet
    spillMemIdx := spillMemIdx
    validated := true
  }

end LeanEmscripten.Wasm
