import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser
import LeanEmscripten.Wasm.Asyncify

namespace LeanEmscripten.Wasm

/-!
# Elastic Linear Stack — Target Selection, EH ABI Detection & ModuleBuilder
(`LeanEmscripten.Wasm.ElasticStack.Target`)

Contains:
1. Configuration & result types (`ElasticStackConfig`, `ElasticStackResult`, `RefSpillTable`,
   `ElasticExnMode`, `DetectedEhKind`).
2. Iterative Tarjan SCC analysis (`computeTarjanSccs`) and surgical target-set selection
   (`computeElasticTargetSet`).
3. Explicit exception ABI detection (`detectExceptionInfo`), honoring `useLegacyExceptions`
   from `WASM_LEGACY_EXCEPTIONS` (R2-5) so throw-only Legacy EH modules are never upgraded
   to `exnref`/`try_table`.
4. Stateful `ElasticModuleBuilder` producing appended memory/global/table/function indices
   by construction so parallel index arithmetic can never drift.
-/

/-- Configuration options for the Elastic Linear Stack pass. -/
structure ElasticStackConfig where
  segmentDepth        : Nat := 128
  slabBytes           : Nat := 1048576      -- 1 MiB growth step
  maxBytes            : Nat := 67108864     -- 64 MiB cap per thread
  onlyList            : Array String := #[]
  excludeList         : Array String := #[]
  ignoreIndirect      : Bool := false
  /-- Optional fail-closed ceiling on instrumented target function count (`0` = unlimited).
  Prevents accidental giant indirect-SCC blowups on large closure-table binaries. -/
  maxTargets          : Nat := 0
  validate            : Bool := true
  /-- Explicit EH ABI override from `WASM_LEGACY_EXCEPTIONS`:
  - `some true`  → Legacy Wasm EH (`try`/`catch`/`rethrow`, never emits `exnref`/`try_table`)
  - `some false` → Modern Exnref EH (`try_table`/`catch_all_ref`/`throw_ref`)
  - `none`       → Heuristic detection defaulting throw-only modules to Legacy EH (safe fallback) -/
  useLegacyExceptions : Option Bool := none
  deriving Repr, Inhabited

/-- Summary statistics returned alongside the transformed module. -/
structure ElasticStackResult where
  wasmModule        : WasmModule
  instrumentedCount : Nat := 0
  totalFuncs        : Nat := 0
  targetSet             : Std.HashSet Nat := {}
  spillMemIdx           : Nat := 0
  depthIsoDirectCount   : Nat := 0
  depthIsoIndirectCount : Nat := 0
  validated             : Bool := true
  error?                : Option String := none
  deriving Inhabited

/--
Convert an unsigned 32-bit value to the canonical signed `i32` immediate (`[-2^31, 2^31 - 1]`)
required by WebAssembly `i32.const` SLEB128 encoding (prevents invalid 5-byte varints at `≥ 2 GiB`).
-/
def u32ToSignedI32 (u : Nat) : Int :=
  let lo := u % 0x100000000
  if lo ≥ 0x80000000 then Int.ofNat lo - 0x100000000 else Int.ofNat lo

/-- Check whether every type in `ts` can be serialized into linear memory (`memory[spillMemIdx]`). -/
def allStorableTypes (ts : Array ValType) : Bool :=
  ts.all fun vt => (valTypeByteSize vt).isSome

/-- Heap-type immediate for `ref.null` of a spillable reference `ValType`. -/
def spillableRefHeapType? : ValType → Option Int
  | .funcref   => some (-16)
  | .externref => some (-17)
  | .exnref    => some (-23)
  | _          => none

/-- Check whether a local `ValType` can be spilled (either in linear `memory[spillMemIdx]` or a private ref table). -/
def isSpillableLocalType (vt : ValType) : Bool :=
  (valTypeByteSize vt).isSome || (spillableRefHeapType? vt).isSome

/-- Check whether every type in `ts` can be spilled/staged via linear `memory[spillMemIdx]` or private ref tables (`#59`, `#61`). -/
def allSpillableTypes (ts : Array ValType) : Bool :=
  ts.all isSpillableLocalType

/-- Private per-reftype spill table bookkeeping (one per ref type actually used in target locals/params/results). -/
structure RefSpillTable where
  valType    : ValType
  heapType   : Int
  tableIdx   : Nat
  gSp        : Nat
  gLimit     : Nat
  ensureFn   : Nat
  stageSlots : Nat := 0
  deriving Repr, Inhabited

/-- Exception propagation strategy selected for the module (handles multi-tag Legacy EH & Exnref `catch_all_ref`). -/
inductive ElasticExnMode where
  | none
  | exnref (gPendingExn : Nat)
  | legacy (tags : Array (Nat × Array ValType)) (gPendingTag : Nat)
  deriving Repr, Inhabited

/-- Raw module EH inspection result before allocating Elastic Stack globals. -/
inductive DetectedEhKind where
  | none
  | exnref
  | legacy (tags : Array (Nat × Array ValType))
  | unsupported (reason : String)
  deriving Repr, Inhabited

/-- Compute byte offsets for staging an array of `ValType`s starting at offset `0`. -/
def computeStageOffsets (ts : Array ValType) : Array (Nat × ValType) × Nat := Id.run do
  let mut off : Nat := 0
  let mut out : Array (Nat × ValType) := Array.mkEmpty ts.size
  for vt in ts do
    let sz := (valTypeByteSize vt).getD 4
    out := out.push (off, vt)
    off := off + sz
  return (out, off)

/--
Stateful builder for appending memories, globals, tables, function types, and functions
to a `WasmModule`. Every appended entity receives its exact Wasm index **by construction**,
maintaining `mod.funcTypes.size == mod.codes.size` and eliminating manual index arithmetic.
-/
structure ElasticModuleBuilder where
  mod : WasmModule

def ElasticModuleBuilder.addMemory (b : ElasticModuleBuilder) (lim : Limits) : ElasticModuleBuilder × Nat :=
  let idx := b.mod.numImportedMemories + b.mod.memories.size
  ({ mod := { b.mod with memories := b.mod.memories.push lim } }, idx)

def ElasticModuleBuilder.addGlobal (b : ElasticModuleBuilder) (g : GlobalDef) : ElasticModuleBuilder × Nat :=
  let idx := b.mod.numImportedGlobals + b.mod.globals.size
  ({ mod := { b.mod with globals := b.mod.globals.push g } }, idx)

def ElasticModuleBuilder.addTable (b : ElasticModuleBuilder) (tt : TableType) : ElasticModuleBuilder × Nat :=
  let idx := b.mod.numImportedTables + b.mod.tables.size
  ({ mod := { b.mod with tables := b.mod.tables.push tt } }, idx)

def ElasticModuleBuilder.internFuncType (b : ElasticModuleBuilder) (ft : FuncType) : ElasticModuleBuilder × Nat :=
  let (m', tid) := b.mod.internFuncType ft
  ({ mod := m' }, tid)

/-- Reserve a defined function slot (placeholder body `{ locals := #[], instrs := #[.simple 0x0b] }`)
and return its exact Wasm function index. Call `setFuncBody` once the body is built. -/
def ElasticModuleBuilder.reserveFunc (b : ElasticModuleBuilder) (typeIdx : Nat) : ElasticModuleBuilder × Nat :=
  let fIdx := b.mod.numImportedFuncs + b.mod.funcTypes.size
  let placeholder : FuncBody := { locals := #[], instrs := #[.simple 0x0b] }
  ({ mod := { b.mod with funcTypes := b.mod.funcTypes.push typeIdx, codes := b.mod.codes.push placeholder } }, fIdx)

/-- Replace the body of defined function `fIdx`. -/
def ElasticModuleBuilder.setFuncBody (b : ElasticModuleBuilder) (fIdx : Nat) (body : FuncBody) : ElasticModuleBuilder :=
  let ci := fIdx - b.mod.numImportedFuncs
  if ci < b.mod.codes.size then
    { mod := { b.mod with codes := b.mod.codes.set! ci body } }
  else b

/-- Append a complete function and return its exact Wasm function index. -/
def ElasticModuleBuilder.addFunc (b : ElasticModuleBuilder) (typeIdx : Nat) (body : FuncBody) : ElasticModuleBuilder × Nat :=
  let (b1, fIdx) := b.reserveFunc typeIdx
  (b1.setFuncBody fIdx body, fIdx)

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

/-- Returns `true` iff `nm` is one of the Elastic Linear Stack introspection intrinsics (`() -> i32`). -/
def isElasticIntrinsicName (nm : String) : Bool :=
  nm == "__lean_emscripten_elastic_stack_bytes" ||
  nm == "__lean_emscripten_elastic_stack_limit" ||
  nm == "__lean_emscripten_elastic_stack_depth"

/--
Return every glob pattern in `cfg.onlyList` that matches 0 eligible defined functions in `m`
(where eligibility requires a name in the `name` section or exports, not excluded by
`cfg.excludeList`/Elastic intrinsics, and storable parameter/result types).
Returns `#[]` immediately whenever `cfg.onlyList.isEmpty`.
Used by `applyElasticStackPass` to fail closed on symbol/namespace drift in `-sELASTIC_STACK_ONLY`.
-/
def findUnmatchedElasticOnlyPatterns (m : WasmModule) (cfg : ElasticStackConfig) : Array String :=
  if cfg.onlyList.isEmpty then #[]
  else Id.run do
    let nImp := m.numImportedFuncs
    let nDef := m.codes.size
    let ns := parseNameSection m
    let mut exportNameByFunc : Std.HashMap Nat String := {}
    for ex in m.exports do
      if ex.kind == .func then exportNameByFunc := exportNameByFunc.insert ex.index ex.name
    let mut matched : Array Bool := Array.replicate cfg.onlyList.size false
    let mut remaining : Nat := cfg.onlyList.size
    for ci in [:nDef] do
      if remaining == 0 then break
      let fIdx := nImp + ci
      let fnNm? := match ns.funcNames.get? fIdx with
        | some nm => some nm
        | none => exportNameByFunc.get? fIdx
      if let some nm := fnNm? then
        let excluded := isElasticIntrinsicName nm || cfg.excludeList.any (fun pat => globMatch pat nm)
        if !excluded then
          let spillable := match m.getFunctionType? fIdx with
            | some ft => allSpillableTypes ft.params && allSpillableTypes ft.results
            | none => false
          if spillable then
            for pi in [:cfg.onlyList.size] do
              if !matched[pi]! && globMatch cfg.onlyList[pi]! nm then
                matched := matched.set! pi true
                remaining := remaining - 1
    let mut unmatched : Array String := #[]
    for pi in [:cfg.onlyList.size] do
      if !matched[pi]! then
        unmatched := unmatched.push cfg.onlyList[pi]!
    return unmatched

/-- Collect all function indices referenced via `.refFunc` inside an instruction array. -/
def collectRefFuncsInInstrs (ins : Array Instr) : Array Nat :=
  ins.foldl (init := #[]) fun acc i =>
    match i with
    | .refFunc f => acc.push f
    | _ => acc

/--
Collect every address-taken function index across the entire module (`#60`):
1. All 8 structured `ElemSegment` forms (`activeFuncs`, `passiveFuncs`, `activeTableFuncs`,
   `declarativeFuncs`, `activeExprs`, `passiveExprs`, `activeTableExprs`, `declarativeExprs`),
2. Wasm 3.0 `tableInitExprs`,
3. Global initializer expressions, and
4. Function body `ref.func` instructions.
Single source of truth shared by `computeElasticTargetSet` and `depthIsoSet`.
-/
def collectAddressTakenFuncs (m : WasmModule) : Array Nat :=
  let fromElems := m.elements.foldl (init := #[]) fun acc el => acc ++ el.collectFuncIndices
  let fromTblInit := m.tableInitExprs.foldl (init := fromElems) fun acc exprOpt =>
    acc ++ (exprOpt.map collectRefFuncsInInstrs).getD #[]
  let fromGlobals := m.globals.foldl (init := fromTblInit) fun acc g =>
    acc ++ collectRefFuncsInInstrs g.init
  m.codes.foldl (init := fromGlobals) fun acc body =>
    acc ++ collectRefFuncsInInstrs body.instrs

/--
Compute `inCycleBridge : Array Bool` (indexed by defined function `ci ∈ [:nDef]`) marking every
defined function in a cyclic SCC or on a between-SCC bridge path (`reachFwd && reachBwd`),
using O(V + E) virtual signature hubs over ALL 8 `ElemSegment` forms + `tableInitExprs` (`#60`).
-/
private def computeAutoSccReach (m : WasmModule) (ignoreIndirect : Bool) : Array Bool := Id.run do
  let nImp := m.numImportedFuncs
  let nDef := m.codes.size
  if nDef == 0 then return #[]

  let mut hubOfType : Std.HashMap FuncType Nat := {}
  let mut hubTargets : Array (Array Nat) := #[]
  if !ignoreIndirect then
    let mut addrTaken : Array Bool := Array.replicate nDef false
    for f in collectAddressTakenFuncs m do
      if f >= nImp && f - nImp < nDef then
        addrTaken := addrTaken.setIfInBounds (f - nImp) true
    for ci in [:nDef] do
      if addrTaken.getD ci false then
        if let some ft := m.getFunctionType? (nImp + ci) then
          match hubOfType.get? ft with
          | some hi =>
            hubTargets := hubTargets.modify hi (·.push ci)
          | none =>
            let hi := hubTargets.size
            hubOfType := hubOfType.insert ft hi
            hubTargets := hubTargets.push #[ci]

  let numVerts := nDef + hubTargets.size
  let mut adj : Array (Array Nat) := Array.mkEmpty numVerts
  let mut revAdj : Array (Array Nat) := Array.replicate numVerts #[]
  for ci in [:nDef] do
    let mut edges : Array Nat := #[]
    let mut seen : Std.HashSet Nat := {}
    let bodyInstrs := match m.codes[ci]? with | some b => b.instrs | none => #[]
    for ins in bodyInstrs do
      match ins with
      | .call g | .returnCall g =>
        if g >= nImp && g - nImp < nDef then
          let dj := g - nImp
          if !seen.contains dj then
            seen := seen.insert dj
            edges := edges.push dj
      | .callIndirect tidx _ | .returnCallIndirect tidx _ =>
        if !ignoreIndirect then
          if let some ft := m.types[tidx]? then
            if let some hi := hubOfType.get? ft then
              let hubVert := nDef + hi
              if !seen.contains hubVert then
                seen := seen.insert hubVert
                edges := edges.push hubVert
      | _ => pure ()
    adj := adj.push edges
    for w in edges do
      revAdj := revAdj.modify w (·.push ci)

  for hi in [:hubTargets.size] do
    let hubVert := nDef + hi
    let tgts := hubTargets.getD hi #[]
    adj := adj.push tgts
    for dj in tgts do
      revAdj := revAdj.modify dj (·.push hubVert)

  let sccs := computeTarjanSccs adj
  let mut cycVerts : Array Bool := Array.replicate numVerts false
  let mut cycSeedList : Array Nat := #[]
  for comp in sccs do
    if comp.size > 1 then
      for v in comp do
        if !cycVerts.getD v true then
          cycVerts := cycVerts.setIfInBounds v true
          cycSeedList := cycSeedList.push v
    else if comp.size == 1 then
      let v := comp.getD 0 numVerts
      if v < nDef && (adj.getD v #[]).contains v then
        if !cycVerts.getD v true then
          cycVerts := cycVerts.setIfInBounds v true
          cycSeedList := cycSeedList.push v

  if cycSeedList.isEmpty then return Array.replicate nDef false

  let bfsReach (graph : Array (Array Nat)) : Array Bool := Id.run do
    let mut vis := cycVerts
    let mut queue := cycSeedList
    let mut qi : Nat := 0
    while qi < queue.size do
      let u := queue.getD qi numVerts
      qi := qi + 1
      for w in graph.getD u #[] do
        if !vis.getD w true then
          vis := vis.setIfInBounds w true
          queue := queue.push w
    return vis

  let reachFwd := bfsReach adj
  let reachBwd := bfsReach revAdj
  let mut res : Array Bool := Array.mkEmpty nDef
  for ci in [:nDef] do
    res := res.push (reachFwd.getD ci false && reachBwd.getD ci false)
  return res

/--
Return every un-excluded defined function index (`nImp + ci`) that sits inside a recursive SCC
or between-SCC bridge in auto-SCC mode (`cfg.onlyList.isEmpty`) yet has a non-spillable
signature (e.g., WasmGC concrete `(ref $t)` param/result), so `applyElasticStackPass` can fail
closed instead of silently breaking the cycle into unspilled native recursion (`#61`).
Returns `#[]` immediately when `cfg.onlyList` is non-empty.
-/
def findUnspillableCycleFuncs (m : WasmModule) (cfg : ElasticStackConfig) : Array Nat :=
  if !cfg.onlyList.isEmpty then #[]
  else Id.run do
    let nImp := m.numImportedFuncs
    let nDef := m.codes.size
    if nDef == 0 then return #[]
    let ns := parseNameSection m
    let mut exportNameByFunc : Std.HashMap Nat String := {}
    for ex in m.exports do
      if ex.kind == .func then exportNameByFunc := exportNameByFunc.insert ex.index ex.name
    let funcNameOf (fIdx : Nat) : Option String :=
      match ns.funcNames.get? fIdx with
      | some nm => some nm
      | none => exportNameByFunc.get? fIdx
    let matchesExclude (ci : Nat) : Bool :=
      match funcNameOf (nImp + ci) with
      | some nm => isElasticIntrinsicName nm || cfg.excludeList.any (fun pat => globMatch pat nm)
      | none => false
    let isSpillableFunc (ci : Nat) : Bool :=
      match m.getFunctionType? (nImp + ci) with
      | some ft => allSpillableTypes ft.params && allSpillableTypes ft.results
      | none => false
    let inCyc := computeAutoSccReach m cfg.ignoreIndirect
    let mut bad : Array Nat := #[]
    for ci in [:nDef] do
      if inCyc.getD ci false && !matchesExclude ci && !isSpillableFunc ci then
        bad := bad.push (nImp + ci)
    return bad

/--
Compute the exact set of defined function indices (`nImp + ci`) to instrument with
Elastic Linear Stack:
- When `cfg.onlyList` is non-empty: short-circuits immediately in O(N) before graph construction,
  surgically instrumenting ONLY functions matching `onlyList`!
- Otherwise builds the intra-module call graph (direct calls + O(V + E) virtual per-signature
  hubs across ALL 8 `ElemSegment` forms + `tableInitExprs` unless `cfg.ignoreIndirect`).
- Finds all cyclic SCCs (size > 1, or self-loop) via iterative Tarjan's algorithm and adds
  between-SCC bridges (`reachFwd ∩ reachBwd`).
- Excludes `cfg.excludeList`, Elastic Stack intrinsics, and any function with non-spillable
  (e.g., WasmGC concrete `(ref $t)`) params/results; numeric, `v128`, `funcref`, `externref`,
  and `exnref` signatures are ALL supported (`#59`, `#61`).
-/
def computeElasticTargetSet (m : WasmModule) (cfg : ElasticStackConfig) : Std.HashSet Nat := Id.run do
  let nImp := m.numImportedFuncs
  let nDef := m.codes.size
  if nDef == 0 then return {}

  let ns := parseNameSection m
  let mut exportNameByFunc : Std.HashMap Nat String := {}
  for ex in m.exports do
    if ex.kind == .func then exportNameByFunc := exportNameByFunc.insert ex.index ex.name
  let funcNameOf (fIdx : Nat) : Option String :=
    match ns.funcNames.get? fIdx with
    | some nm => some nm
    | none => exportNameByFunc.get? fIdx

  let isSpillableFunc (ci : Nat) : Bool :=
    match m.getFunctionType? (nImp + ci) with
    | some ft => allSpillableTypes ft.params && allSpillableTypes ft.results
    | none => false

  let matchesExclude (ci : Nat) : Bool :=
    match funcNameOf (nImp + ci) with
    | some nm => isElasticIntrinsicName nm || cfg.excludeList.any (fun pat => globMatch pat nm)
    | none => false

  -- Explicit surgical whitelist mode (`-sELASTIC_STACK_ONLY`): short-circuit BEFORE building
  -- the call graph so surgical instrumentation on 100k+ function modules runs in O(N)!
  if !cfg.onlyList.isEmpty then
    let mut res : Std.HashSet Nat := {}
    for ci in [:nDef] do
      let matchesOnly := match funcNameOf (nImp + ci) with
        | some nm => cfg.onlyList.any (fun pat => globMatch pat nm)
        | none => false
      if matchesOnly && !matchesExclude ci && isSpillableFunc ci then
        res := res.insert (nImp + ci)
    return res

  let inCyc := computeAutoSccReach m cfg.ignoreIndirect
  let mut targetSet : Std.HashSet Nat := {}
  for ci in [:nDef] do
    if inCyc.getD ci false && !matchesExclude ci && isSpillableFunc ci then
      targetSet := targetSet.insert (nImp + ci)
  return targetSet

/-- Predicate matching indirect call instructions that can reach arbitrary table/ref callees. -/
def instrIsIndirectCall : Instr → Bool
  | .callIndirect _ _ | .returnCallIndirect _ _ | .callRef _ | .returnCallRef _ => true
  | _ => false

/--
Sound conservative re-entrancy analysis over the module's direct call graph:
Computes `canReenter : Array Bool` (indexed by Wasm function index `0 .. nImp + nDef - 1`) such that
`canReenter[f] = true` whenever `f` can transitively reach:
1. any imported function (`f < nImp`, whose host/JS code could re-enter exports or `wasmTable`),
2. any function in `finalTargetSet`, or
3. any indirect call (`call_indirect`, `return_call_indirect`, `call_ref`, `return_call_ref`).

Conversely, any non-target defined function `g` with `canReenter[g] = false` is provably a closed
pure-Wasm helper tree that can NEVER observe `gDepth` or re-enter `finalTargetSet`, so it does not
need a `depthIsoWrap` wrapper when called directly from an instrumented target function.
-/
def computeCanReenterTarget (m : WasmModule) (finalTargetSet : Std.HashSet Nat) : Array Bool := Id.run do
  let nImp := m.numImportedFuncs
  let nDef := m.codes.size
  let total := nImp + nDef
  if total == 0 then return #[]
  let mut canReenter : Array Bool := Array.replicate total false
  let mut queue : Array Nat := Array.mkEmpty (nImp + finalTargetSet.size)
  for fIdx in [:nImp] do
    canReenter := canReenter.set! fIdx true
    queue := queue.push fIdx
  let mut directCallers : Array (Array Nat) := Array.replicate total #[]
  for ci in [:nDef] do
    let fIdx := nImp + ci
    let mut isSeed := finalTargetSet.contains fIdx
    for ins in m.codes[ci]!.instrs do
      match ins with
      | .call g | .returnCall g =>
        if g < total then
          directCallers := directCallers.modify g (·.push fIdx)
      | other =>
        if instrIsIndirectCall other then
          isSeed := true
    if isSeed && !canReenter[fIdx]! then
      canReenter := canReenter.set! fIdx true
      queue := queue.push fIdx
  let mut qi : Nat := 0
  while qi < queue.size do
    let u := queue[qi]!
    qi := qi + 1
    for caller in directCallers[u]! do
      if !canReenter[caller]! then
        canReenter := canReenter.set! caller true
        queue := queue.push caller
  return canReenter

/--
Inspect module tags, EH instructions, and explicit `useLegacyOpt` (`WASM_LEGACY_EXCEPTIONS`) to
choose the exact Elastic Stack exception mode:
- Pure MVP modules (no EH instructions and no tags) → `.none` (emits zero EH instructions;
  catching JS exceptions thrown across spilled segments in `-fno-exceptions` builds is unsupported).
- Legacy Wasm EH (`useLegacyOpt = some true`, or legacy ops / throw-only module without `try_table`/`throw_ref`)
  → `.legacy tags` covering ALL declared Wasm tags (e.g. `__cpp_exception`, 2-param `__c_longjmp`),
  never emitting `exnref` globals or `try_table` (fixes R2-5!). Note: unwinding foreign JS exceptions
  through parent-segment C++ RAII destructors requires Modern Exnref EH (`-sWASM_LEGACY_EXCEPTIONS=0`).
- Modern Exnref EH (`useLegacyOpt = some false` or `try_table`/`throw_ref` present) → `.exnref`
  (`catch_all_ref` + private `exnref` global + `throw_ref`), transparently propagating ALL Wasm tags
  (any arity) AND foreign JS exceptions across arbitrary spilled segments!
-/
def detectExceptionInfo (m : WasmModule) (useLegacyOpt : Option Bool := none) : DetectedEhKind := Id.run do
  let mut usesLegacy := false
  let mut usesExnref := false
  let mut usesThrow := false
  for body in m.codes do
    for ins in body.instrs do
      match ins with
      | .tryLegacy _ | .catchLegacy _ | .simple 0x19 | .rethrow _ | .delegate _ => usesLegacy := true
      | .tryTable _ _ | .simple 0x0a => usesExnref := true
      | .throw _ => usesThrow := true
      | _ => pure ()

  let mut allTags : Array (Nat × Array ValType) := #[]
  let mut tagIdx : Nat := 0
  for imp in m.imports do
    if let .tag tt := imp.desc then
      let ps := (m.types[tt.typeIdx]?.map (·.params)).getD #[]
      allTags := allTags.push (tagIdx, ps)
      tagIdx := tagIdx + 1
  for tt in m.tags do
    let ps := (m.types[tt.typeIdx]?.map (·.params)).getD #[]
    allTags := allTags.push (tagIdx, ps)
    tagIdx := tagIdx + 1

  if !usesLegacy && !usesExnref && !usesThrow && allTags.isEmpty then
    return .none

  let chooseLegacy : Bool :=
    match useLegacyOpt with
    | some true  => true
    | some false => usesLegacy -- respect actual legacy instructions if present
    | none       => usesLegacy || !usesExnref

  if chooseLegacy then
    for (ti, ps) in allTags do
      if !allStorableTypes ps then
        return .unsupported s!"Legacy Wasm EH tag {ti} has non-storable parameter types; cannot spill across Elastic Stack segments"
    return .legacy allTags
  else
    return .exnref

end LeanEmscripten.Wasm
