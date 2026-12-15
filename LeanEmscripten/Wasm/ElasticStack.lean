import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser
import LeanEmscripten.Wasm.SizePasses
import LeanEmscripten.Wasm.Asyncify
import LeanEmscripten.Wasm.ElasticStack.Target
import LeanEmscripten.Wasm.ElasticStack.Codegen
import LeanEmscripten.Wasm.ElasticStack.Validate

namespace LeanEmscripten.Wasm

/-!
# Pure-Wasm Pthread-Safe Elastic Linear Stack (`LeanEmscripten.Wasm.ElasticStack`)

Eliminates WebAssembly native call-stack exhaustion (e.g., Chrome Web Worker's
~500 KiB native stack ceiling) across compiled Wasm32/Wasm64 binaries with
**zero JSPI, zero JS trampoline calls, and zero user linear-memory (Memory 0) side effects**.

**Target Requirements & Limitations:**
- Requires WebAssembly **Multi-Memory** (Chrome 120+, Firefox 125+, Safari 18.4+, Node 22+);
  incompatible with `WASM=0` (`WASM2JS`), `ASYNCIFY`, `SIDE_MODULE`, `MAIN_MODULE`, `SPLIT_MODULE`,
  Emscripten JS exceptions (`-fexceptions` without `-fwasm-exceptions`), and JS longjmp
  (`-sSUPPORT_LONGJMP=emscripten`).
- **Exception unwinding across spilled segments:**
  - Plain C / `-fno-exceptions` (`exnMode == .none`): emits zero Wasm EH opcodes; catching JS
    exceptions thrown across spilled segments without re-instantiating is unsupported.
  - Legacy Wasm EH (`-fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=1`): unwinds all declared Wasm
    tags (`__cpp_exception`, 2-param `__c_longjmp`, etc.) through parent-segment RAII destructors;
    unwinding foreign JS exceptions through parent-segment destructors requires Modern Exnref EH.
  - Modern Exnref EH (`-fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0`): unwinds ALL Wasm tags AND
    foreign JS exceptions through parent-segment RAII destructors via `catch_all_ref`/`throw_ref`.

Submodules:
- `ElasticStack/Target.lean`: Config, Tarjan SCC target selection, EH ABI detection, `ElasticModuleBuilder`.
- `ElasticStack/Codegen.lean`: Statement lowering, growth helpers, chunk dispatch, trampoline & wrappers.
- `ElasticStack/Validate.lean`: Pure translation validator (`validateElasticStructural`, `validateElasticModule`).
-/

/--
Convert an unsigned 32-bit value to the canonical signed `i32` immediate (`[-2^31, 2^31 - 1]`)
required by WebAssembly `i32.const` SLEB128 encoding (prevents invalid 5-byte varints at `≥ 2 GiB`).
-/
def u32ToSignedI32 (u : Nat) : Int :=
  let lo := u % 0x100000000
  if lo ≥ 0x80000000 then Int.ofNat lo - 0x100000000 else Int.ofNat lo

/-- Compute effective capped spill-memory ceiling in bytes (`≤ 65535 * 65536 = 0xFFFF0000`),
guaranteeing `(oldPages + growPages) << 16` never wraps `u32` and `i32.const` always fits in `i32`. -/
def effectiveElasticMaxBytes (cfg : ElasticStackConfig) : Nat :=
  let slabPages := min (max 1 ((cfg.slabBytes + 65535) / 65536)) 65535
  let maxPages := min (max slabPages ((cfg.maxBytes + 65535) / 65536)) 65535
  maxPages * 65536

/--
Pure body rewriter for Elastic Linear Stack introspection intrinsics (`() -> i32`):
- `__lean_emscripten_elastic_stack_bytes` → returns current thread's live spill bytes (`gSp - argBufSize`, 0 when idle)
- `__lean_emscripten_elastic_stack_limit` → returns configured spill byte ceiling (`i32.const (u32ToSignedI32 maxBytes)`)
- `__lean_emscripten_elastic_stack_depth` → returns current thread's native segment depth (`global.get gDepth`)
Any other symbol name returns `none` (left untouched).
-/
def rewriteElasticIntrinsicBody (nm : String) (gSp gDepth argBufSize maxBytes : Nat) : Option FuncBody :=
  if nm == "__lean_emscripten_elastic_stack_bytes" then
    some { locals := #[], instrs := #[.globalGet gSp, .i32Const (u32ToSignedI32 argBufSize), .simple 0x6b, .simple 0x0b] }
  else if nm == "__lean_emscripten_elastic_stack_limit" then
    some { locals := #[], instrs := #[.i32Const (u32ToSignedI32 maxBytes), .simple 0x0b] }
  else if nm == "__lean_emscripten_elastic_stack_depth" then
    some { locals := #[], instrs := #[.globalGet gDepth, .simple 0x0b] }
  else
    none

/-- Pure body rewriter for `__lean_emscripten_elastic_stack_limit` on acyclic modules (no cyclic SCCs). -/
def rewriteAcyclicElasticLimitBody (nm : String) (maxBytes : Nat) : Option FuncBody :=
  if nm == "__lean_emscripten_elastic_stack_limit" then
    some { locals := #[], instrs := #[.i32Const (u32ToSignedI32 maxBytes), .simple 0x0b] }
  else
    none

/-- Check whether `m` defines any `() -> i32` function named `__lean_emscripten_elastic_stack_limit`. -/
def hasElasticLimitIntrinsic (m : WasmModule) : Bool := Id.run do
  let ns := parseNameSection m
  let mut expNameByFn : Std.HashMap Nat String := {}
  for ex in m.exports do
    if ex.kind == .func then expNameByFn := expNameByFn.insert ex.index ex.name
  let nImp := m.numImportedFuncs
  for ci in [:m.codes.size] do
    let fIdx := nImp + ci
    if let some ft := m.getFunctionType? fIdx then
      if ft.params.isEmpty && ft.results == #[.i32] then
        let fnNm? := match ns.funcNames.get? fIdx with
          | some nm => some nm
          | none => expNameByFn.get? fIdx
        if fnNm? == some "__lean_emscripten_elastic_stack_limit" then
          return true
  return false

/-- Rewrite `__lean_emscripten_elastic_stack_limit()` on acyclic modules so `bytes() >= limit()` never sees `0 >= 0`. -/
def rewriteAcyclicElasticLimitIntrinsics (m : WasmModule) (maxBytes : Nat) : WasmModule :=
  if !hasElasticLimitIntrinsic m then m
  else Id.run do
    let ns := parseNameSection m
    let mut expNameByFn : Std.HashMap Nat String := {}
    for ex in m.exports do
      if ex.kind == .func then expNameByFn := expNameByFn.insert ex.index ex.name
    let nImp := m.numImportedFuncs
    let mut newCodes := m.codes
    for ci in [:m.codes.size] do
      let fIdx := nImp + ci
      if let some ft := m.getFunctionType? fIdx then
        if ft.params.isEmpty && ft.results == #[.i32] then
          let fnNm? := match ns.funcNames.get? fIdx with
            | some nm => some nm
            | none => expNameByFn.get? fIdx
          if let some nm := fnNm? then
            if let some intrBody := rewriteAcyclicElasticLimitBody nm maxBytes then
              newCodes := newCodes.set! ci intrBody
    return { m with codes := newCodes }

/--
Apply the Pure-Wasm Pthread-Safe Elastic Linear Stack transformation to `m`.
When no cyclic SCCs (or `-sELASTIC_STACK_ONLY` targets) exist, leaves all non-intrinsic code
untouched while rewriting `__lean_emscripten_elastic_stack_limit()` to the configured ceiling.
Fails closed (`error? = some msg`, `validated = false`) on unsupported constructs
(`.raw` element segments, `.callRef`/`.returnCallRef`, non-spillable GC ref locals,
unsupported legacy EH tags) or translation-validation failure.
-/
def applyElasticStackPass (m : WasmModule) (cfg : ElasticStackConfig := {}) : ElasticStackResult := Id.run do
  let segDepth := max 1 cfg.segmentDepth
  let unmatchedOnly := findUnmatchedElasticOnlyPatterns m cfg
  if !unmatchedOnly.isEmpty then
    let patList := ", ".intercalate unmatchedOnly.toList
    return {
      wasmModule := m, instrumentedCount := 0, totalFuncs := m.codes.size,
      targetSet := {}, spillMemIdx := 0, validated := false,
      error? := some s!"ELASTIC_STACK=1: ELASTIC_STACK_ONLY pattern(s) matched 0 eligible functions: {patList} (check symbol/glob names; wasm-ld emits demangled C++ names unless --no-demangle is passed)"
    }
  let initTargets := computeElasticTargetSet m cfg
  let cfgEffectiveMaxBytes := effectiveElasticMaxBytes cfg
  if initTargets.isEmpty then
    let mOut := rewriteAcyclicElasticLimitIntrinsics m cfgEffectiveMaxBytes
    return { wasmModule := mOut, instrumentedCount := 0, totalFuncs := m.codes.size, targetSet := {}, spillMemIdx := 0, validated := true }

  if cfg.maxTargets > 0 && initTargets.size > cfg.maxTargets then
    return {
      wasmModule := m, instrumentedCount := 0, totalFuncs := m.codes.size,
      targetSet := initTargets, spillMemIdx := 0, validated := false,
      error? := some s!"ELASTIC_STACK=1: target set size ({initTargets.size}/{m.codes.size} functions) exceeds ELASTIC_STACK_MAX_TARGETS={cfg.maxTargets}; use -sELASTIC_STACK_IGNORE_INDIRECT=1 or -sELASTIC_STACK_ONLY=... to scope closure-table indirect SCCs"
    }

  -- R2-6.1 fail-closed check: reject Emscripten JS exceptions / JS setjmp-longjmp (`env.invoke_*` imports)
  -- which bounce recursive frames through JS and defeat Elastic Stack native-depth bounding.
  for imp in m.imports do
    if imp.module == "env" && imp.field.startsWith "invoke_" then
      return {
        wasmModule := m, instrumentedCount := 0, totalFuncs := m.codes.size,
        targetSet := initTargets, spillMemIdx := 0, validated := false,
        error? := some s!"ELASTIC_STACK=1 cannot be combined with Emscripten JS exceptions/longjmp (found import `env.{imp.field}`); use -fwasm-exceptions and/or -sSUPPORT_LONGJMP=wasm"
      }

  -- B11 fail-closed check: reject `.raw` element segments and `.callRef`/`.returnCallRef`
  for el in m.elements do
    if let .raw flags _ := el then
      return {
        wasmModule := m, instrumentedCount := 0, totalFuncs := m.codes.size,
        targetSet := initTargets, spillMemIdx := 0, validated := false,
        error? := some s!"ELASTIC_STACK=1 does not yet support non-standard element segment (flags={flags}); refusing unsafe silent skip"
      }
  for body in m.codes do
    for ins in body.instrs do
      match ins with
      | .callRef _ | .returnCallRef _ =>
        return {
          wasmModule := m, instrumentedCount := 0, totalFuncs := m.codes.size,
          targetSet := initTargets, spillMemIdx := 0, validated := false,
          error? := some "ELASTIC_STACK=1 does not yet support typed function-reference calls (`call_ref`/`return_call_ref`); refusing unsafe silent skip"
        }
      | _ => pure ()

  let ehInfo := detectExceptionInfo m cfg.useLegacyExceptions
  match ehInfo with
  | .unsupported reason =>
    return {
      wasmModule := m, instrumentedCount := 0, totalFuncs := m.codes.size,
      targetSet := initTargets, spillMemIdx := 0, validated := false,
      error? := some s!"ELASTIC_STACK=1: {reason}"
    }
  | _ => pure ()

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

  -- Pre-flatten candidate targets; fail closed if any target fails to flatten or has non-spillable GC ref locals.
  -- Single source of truth for indirect-call handling: when `ELASTIC_STACK_ONLY` is non-empty OR
  -- `ELASTIC_STACK_IGNORE_INDIRECT=1`, every target in `m.elements` uses `exportWrapOf` (`alwaysRoot = true`)
  -- and every indirect call in targets is depth-isolated via `depthIsoIndirectOf`, so indirect calls
  -- can NEVER return `gState == 1`. Passing `forceRootTableWrap` (not `cfg.ignoreIndirect`) to
  -- `flattenToASStmt` avoids dead `.asyncCall` wrappers and preserves `return_call_indirect` tail calls
  -- in `ELASTIC_STACK_ONLY` mode even when `IGNORE_INDIRECT=0`!
  let forceRootTableWrap := !cfg.onlyList.isEmpty || cfg.ignoreIndirect
  let nImp := m.numImportedFuncs
  let mut flattenedMap : Std.HashMap Nat (Array ASStmt × Array (Nat × ValType) × Array ValType × Nat) := {}
  let mut finalTargetList : Array Nat := #[]
  let mut finalTargetSet : Std.HashSet Nat := {}
  let mut maxSigBytes : Nat := 16

  if let .legacy tags := ehInfo then
    for (_, ps) in tags do
      let (_, tb) := computeStageOffsets ps
      maxSigBytes := max maxSigBytes tb

  for ci in [:m.codes.size] do
    let fIdx := nImp + ci
    if !initTargets.contains fIdx then continue
    let some ft := m.getFunctionType? fIdx | continue
    let some flat := flattenToASStmt m ft m.codes[ci]! globalTypes memIs64 tbl64 tblElem initTargets forceRootTableWrap
      | return {
          wasmModule := m, instrumentedCount := 0, totalFuncs := m.codes.size,
          targetSet := initTargets, spillMemIdx := 0, validated := false,
          error? := some s!"ELASTIC_STACK=1: target function index {fIdx} contains unsupported Wasm instruction for CFG flattening"
        }
    let (_, _, flatLocalTypes, _) := flat
    for vt in flatLocalTypes do
      if !isSpillableLocalType vt then
        return {
          wasmModule := m, instrumentedCount := 0, totalFuncs := m.codes.size,
          targetSet := initTargets, spillMemIdx := 0, validated := false,
          error? := some s!"ELASTIC_STACK=1: target function index {fIdx} contains non-spillable reference local type `{repr vt}`"
        }
    flattenedMap := flattenedMap.insert fIdx flat
    finalTargetList := finalTargetList.push fIdx
    finalTargetSet := finalTargetSet.insert fIdx
    let (_, pBytes) := computeStageOffsets ft.params
    let (_, rBytes) := computeStageOffsets ft.results
    maxSigBytes := max maxSigBytes (max pBytes rBytes)

  if finalTargetList.isEmpty then
    let mOut := rewriteAcyclicElasticLimitIntrinsics m cfgEffectiveMaxBytes
    return { wasmModule := mOut, instrumentedCount := 0, totalFuncs := m.codes.size, targetSet := {}, spillMemIdx := 0, validated := true }

  -- Identify spillable reference types (`exnref`, `funcref`, `externref`) actually used in target locals (Bug B7)
  let mut neededRefTypes : Array ValType := #[]
  for candVt in #[ValType.exnref, ValType.funcref, ValType.externref] do
    let mut used := false
    for fIdx in finalTargetList do
      if let some (_, _, flatLocalTypes, _) := flattenedMap.get? fIdx then
        if flatLocalTypes.any (· == candVt) then used := true
    if used then neededRefTypes := neededRefTypes.push candVt

  -- Identify Elastic Stack introspection intrinsics (`() -> i32`) so `depthIsoSet` does NOT
  -- wrap them (they are pure leaf getters; wrapping `__lean_emscripten_elastic_stack_depth`
  -- would zero `gDepth` before reading it!).
  let ns := parseNameSection m
  let mut expNameByFn : Std.HashMap Nat String := {}
  for ex in m.exports do
    if ex.kind == .func then expNameByFn := expNameByFn.insert ex.index ex.name
  let mut intrinsicFnNames : Std.HashMap Nat String := {}
  for ci in [:m.codes.size] do
    let fIdx := nImp + ci
    if !finalTargetSet.contains fIdx then
      if let some ft := m.getFunctionType? fIdx then
        if ft.params.isEmpty && ft.results == #[.i32] then
          let fnNm? := match ns.funcNames.get? fIdx with
            | some nm => some nm
            | none => expNameByFn.get? fIdx
          if let some nm := fnNm? then
            if isElasticIntrinsicName nm then
              intrinsicFnNames := intrinsicFnNames.insert fIdx nm

  -- Unified `gDepth` isolation (fixes B5, R2-1, R2-2, Maintainability #2, and closure-table scaling!):
  -- Guarantee NO non-target code that could transitively re-enter `finalTargetSet` (via imports,
  -- indirect calls, or direct calls to targets) can ever execute with `gDepth != 0`:
  -- 1. Direct non-target callees `g ∉ finalTargetSet` called from `finalTargetList` are wrapped in
  --    `depthIsoWrapOf[g]` ONLY when `canReenter[g]` is true (pure closed non-reentrant helpers and
  --    Elastic Stack introspection intrinsics stay unwrapped with zero overhead!).
  -- 2. Indirect calls (`call_indirect` / `return_call_indirect`) inside `finalTargetList`:
  --    - When `forceRootTableWrap = true` (`IGNORE_INDIRECT=1` or `ELASTIC_STACK_ONLY`), EVERY target
  --      in `m.elements` uses `exportWrapOf` (`alwaysRoot = true`), so we emit ONE tiny
  --      `depthIsoIndirectOf[(tidx, tblIdx)]` call-site helper per distinct `(typeIdx, tableIdx)`
  --      signature (~10-50 helpers total!) and leave ALL non-target `m.elements` entries 100% untouched!
  --      (Eliminates ~125,000 unnecessary `elements` wrappers on Lean 4!)
  --    - When `forceRootTableWrap = false` (full indirect SCC mode), `call_indirect` inside targets
  --      is a spillable target call, so matching non-target `canReenter` entries in `m.elements`/
  --      `ref.func` use `depthIsoWrapOf`.
  let canReenter := computeCanReenterTarget m finalTargetSet

  let mut depthIsoSet : Std.HashSet Nat := {}
  let mut depthIsoList : Array Nat := #[]
  let recordDepthIso (fnIdx : Nat) (s : Std.HashSet Nat) (l : Array Nat) : Std.HashSet Nat × Array Nat :=
    if s.contains fnIdx || intrinsicFnNames.contains fnIdx || !canReenter.getD fnIdx true then (s, l)
    else (s.insert fnIdx, l.push fnIdx)

  let mut targetIndirectTypes : Std.HashSet FuncType := {}
  let mut indirectIsoSeen : Std.HashSet (Nat × Nat) := {}
  let mut indirectIsoPairs : Array (Nat × Nat) := #[]
  for fIdx in finalTargetList do
    let ci := fIdx - nImp
    for ins in m.codes[ci]!.instrs do
      match ins with
      | .call g | .returnCall g =>
        if !finalTargetSet.contains g then
          let (s', l') := recordDepthIso g depthIsoSet depthIsoList
          depthIsoSet := s'; depthIsoList := l'
      | .callIndirect tidx tblIdx | .returnCallIndirect tidx tblIdx =>
        if forceRootTableWrap then
          if !indirectIsoSeen.contains (tidx, tblIdx) then
            indirectIsoSeen := indirectIsoSeen.insert (tidx, tblIdx)
            indirectIsoPairs := indirectIsoPairs.push (tidx, tblIdx)
        else
          if let some ft := m.types[tidx]? then
            targetIndirectTypes := targetIndirectTypes.insert ft
      | _ => pure ()

  if !forceRootTableWrap && !targetIndirectTypes.isEmpty then
    for el in m.elements do
      if let .activeFuncs _ fidxs := el then
        for f in fidxs do
          if !finalTargetSet.contains f then
            if let some ft := m.getFunctionType? f then
              if targetIndirectTypes.contains ft then
                let (s', l') := recordDepthIso f depthIsoSet depthIsoList
                depthIsoSet := s'; depthIsoList := l'
    for g in m.globals do
      for ins in g.init do
        if let .refFunc f := ins then
          if !finalTargetSet.contains f then
            if let some ft := m.getFunctionType? f then
              if targetIndirectTypes.contains ft then
                let (s', l') := recordDepthIso f depthIsoSet depthIsoList
                depthIsoSet := s'; depthIsoList := l'
    for body in m.codes do
      for ins in body.instrs do
        if let .refFunc f := ins then
          if !finalTargetSet.contains f then
            if let some ft := m.getFunctionType? f then
              if targetIndirectTypes.contains ft then
                let (s', l') := recordDepthIso f depthIsoSet depthIsoList
                depthIsoSet := s'; depthIsoList := l'

  -- 1. Build module extensions via `ElasticModuleBuilder` (all indices assigned by construction!)
  let slabPages := min (max 1 ((cfg.slabBytes + 65535) / 65536)) 65535
  let maxPages := min (max slabPages ((cfg.maxBytes + 65535) / 65536)) 65535
  let argBufSize := max 256 (alignMemory (maxSigBytes + 16) 16)

  let mut b : ElasticModuleBuilder := { mod := m }
  let (b', spillMemIdx) := b.addMemory { flags := limitsHasMax, initial := 0, maximum := some maxPages }
  b := b'

  let zeroI32Global : GlobalDef := { valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] }
  let (b', gDepth)    := b.addGlobal zeroI32Global; b := b'
  let (b', gState)    := b.addGlobal zeroI32Global; b := b'
  let (b', gSp)       := b.addGlobal { valType := .i32, mutable := true, init := #[.i32Const (u32ToSignedI32 argBufSize), .simple 0x0b] }; b := b'
  let (b', gLimit)    := b.addGlobal zeroI32Global; b := b'
  let (b', gNextFn)   := b.addGlobal zeroI32Global; b := b'
  let (b', gIsLeaf)   := b.addGlobal zeroI32Global; b := b'
  let (b', gSegDepth) := b.addGlobal zeroI32Global; b := b'

  let mut exnMode : ElasticExnMode := .none
  match ehInfo with
  | .none => exnMode := .none
  | .exnref =>
    let (b', gPendingExn) := b.addGlobal { valType := .exnref, mutable := true, init := #[.refNull (-23), .simple 0x0b] }
    b := b'; exnMode := .exnref gPendingExn
  | .legacy tags =>
    let (b', gPendingTag) := b.addGlobal zeroI32Global
    b := b'; exnMode := .legacy tags gPendingTag
  | .unsupported _ => exnMode := .none

  -- 2. Intern helper types and allocate helper/wrapper function slots BY CONSTRUCTION
  let (b', i32VoidT) := b.internFuncType { params := #[.i32], results := #[] }; b := b'
  let (b', i32i32VoidT) := b.internFuncType { params := #[.i32, .i32], results := #[] }; b := b'

  let (b', ensureFn) := b.addFunc i32VoidT (buildEnsureHelperBody spillMemIdx gSp gLimit slabPages maxPages)
  b := b'

  let mut rethrowPendingFn? : Option Nat := none
  match exnMode with
  | .none => pure ()
  | _ =>
    let (b1, voidVoidT) := b.internFuncType { params := #[], results := #[] }
    let (b2, rf) := b1.addFunc voidVoidT { locals := #[], instrs := emitRewindPendingThrow spillMemIdx exnMode ++ #[.simple 0x0b] }
    b := b2
    rethrowPendingFn? := some rf

  let mut refTables : Array RefSpillTable := Array.mkEmpty neededRefTypes.size
  for vt in neededRefTypes do
    let ht := (spillableRefHeapType? vt).getD (-23)
    let (b1, tblIdx) := b.addTable { elemType := vt, limits := { flags := limitsHasMax, initial := 0, maximum := some 1048576 } }
    let (b2, gRefSp) := b1.addGlobal zeroI32Global
    let (b3, gRefLim) := b2.addGlobal zeroI32Global
    let (b4, rEnsFn) := b3.reserveFunc i32VoidT
    let rt : RefSpillTable := { valType := vt, heapType := ht, tableIdx := tblIdx, gSp := gRefSp, gLimit := gRefLim, ensureFn := rEnsFn }
    b := b4.setFuncBody rEnsFn (buildEnsureRefTableBody rt)
    refTables := refTables.push rt

  let chunkSize : Nat := 64
  let numChunks := max 1 ((finalTargetList.size + chunkSize - 1) / chunkSize)
  let mut chunkFuncs : Array Nat := Array.mkEmpty numChunks
  for c in [:numChunks] do
    let lo := c * chunkSize
    let hi := min finalTargetList.size (lo + chunkSize)
    let chunkTargets := finalTargetList.extract lo hi
    let (b', cf) := b.addFunc i32i32VoidT (buildDispatchChunkBody b.mod spillMemIdx gState chunkTargets)
    b := b'
    chunkFuncs := chunkFuncs.push cf

  let (b', trampFn) := b.addFunc i32VoidT (buildTrampolineBody spillMemIdx gDepth gState gSp gNextFn gSegDepth ensureFn chunkFuncs exnMode refTables rethrowPendingFn?)
  b := b'

  let mut tableWrapOf : Std.HashMap Nat Nat := {}
  let mut exportWrapOf : Std.HashMap Nat Nat := {}
  for k in [:finalTargetList.size] do
    let fIdx := finalTargetList[k]!
    let tidx := b.mod.getFunctionTypeIdx? fIdx |>.getD 0
    let ft := b.mod.types[tidx]?.getD { params := #[], results := #[] }
    let ewBody := buildBoundaryWrapperBody ft fIdx k spillMemIdx gDepth gState gSp gNextFn gSegDepth ensureFn trampFn exnMode refTables true
    let (b1, ew) := b.addFunc tidx ewBody
    if forceRootTableWrap then
      b := b1
      tableWrapOf := tableWrapOf.insert fIdx ew
      exportWrapOf := exportWrapOf.insert fIdx ew
    else
      let twBody := buildBoundaryWrapperBody ft fIdx k spillMemIdx gDepth gState gSp gNextFn gSegDepth ensureFn trampFn exnMode refTables false
      let (b2, tw) := b1.addFunc tidx twBody
      b := b2
      tableWrapOf := tableWrapOf.insert fIdx tw
      exportWrapOf := exportWrapOf.insert fIdx ew

  let mut depthIsoWrapOf : Std.HashMap Nat Nat := {}
  for calleeIdx in depthIsoList do
    let tidx := b.mod.getFunctionTypeIdx? calleeIdx |>.getD 0
    let ft := b.mod.types[tidx]?.getD { params := #[], results := #[] }
    let (b', dw) := b.addFunc tidx (buildDepthIsolateWrapperBody ft calleeIdx gDepth exnMode)
    b := b'
    depthIsoWrapOf := depthIsoWrapOf.insert calleeIdx dw

  let mut depthIsoIndirectOf : Std.HashMap (Nat × Nat) Nat := {}
  for (tidx, tblIdx) in indirectIsoPairs do
    if let some ft := b.mod.types[tidx]? then
      let idxVt : ValType := if tbl64 tblIdx then .i64 else .i32
      let (b1, helperTidx) := b.internFuncType { params := ft.params.push idxVt, results := ft.results }
      let (b2, iw) := b1.addFunc helperTidx (buildDepthIsolateIndirectBody ft tidx tblIdx gDepth exnMode)
      b := b2
      depthIsoIndirectOf := depthIsoIndirectOf.insert (tidx, tblIdx) iw

  -- 3. Instrument every target function body in `finalTargetList`
  for k in [:finalTargetList.size] do
    let fIdx := finalTargetList[k]!
    let some ft := b.mod.getFunctionType? fIdx | continue
    let some (stmts, funcRetLocals, flatLocalTypes, _) := flattenedMap.get? fIdx | continue

    let multiSigs := stmts.foldl (init := #[]) fun acc st => collectMultiResultSigs st acc
    let mut multiSigMap : Std.HashMap (Array ValType) Nat := {}
    for sig in multiSigs do
      if !multiSigMap.contains sig then
        let (b', tidx) := b.internFuncType { params := #[], results := sig }
        b := b'
        multiSigMap := multiSigMap.insert sig tidx
    let blockTypeFor (ts : Array ValType) : BlockType :=
      if ts.isEmpty then .empty
      else if ts.size == 1 then .valType ts[0]!
      else match multiSigMap.get? ts with
        | some tidx => .typeIdx tidx
        | none => .empty

    let numSavedLocals  := flatLocalTypes.size
    let callIdxLocal    := numSavedLocals
    let isLeafLocal     := numSavedLocals + 1
    let entryDepthLocal := numSavedLocals + 2
    let savePtrLocal    := numSavedLocals + 3
    let mut finalLocalTypes := flatLocalTypes
      |>.push .i32 |>.push .i32 |>.push .i32 |>.push .i32

    let maxRetCounts := collectMaxCallRetCounts stmts {}
    let mut retTmpPools : Std.HashMap ValType (Array Nat) := {}
    for vt in #[ValType.i32, ValType.i64, ValType.f32, ValType.f64, ValType.v128, ValType.funcref, ValType.externref, ValType.exnref] do
      let cnt := maxRetCounts.getD vt 0
      if cnt > 0 then
        let mut pool : Array Nat := Array.mkEmpty cnt
        for _ in [:cnt] do
          pool := pool.push finalLocalTypes.size
          finalLocalTypes := finalLocalTypes.push vt
        retTmpPools := retTmpPools.insert vt pool
    let retTmpFor (vt : ValType) (pos : Nat) : Nat :=
      ((retTmpPools.get? vt).bind (fun p => p[pos]?)).getD callIdxLocal

    let mut frameSize : Nat := 8
    let mut localOffsets : Array (Nat × ValType × Nat) := Array.mkEmpty numSavedLocals
    let mut refLocalGroups : Std.HashMap ValType (Array Nat) := {}
    for li in [:numSavedLocals] do
      let vt := flatLocalTypes[li]!
      if let some sz := valTypeByteSize vt then
        localOffsets := localOffsets.push (li, vt, frameSize)
        frameSize := frameSize + sz
      else
        refLocalGroups := refLocalGroups.insert vt ((refLocalGroups.getD vt #[]).push li)

    let (paramOffs, _) := computeStageOffsets ft.params
    let spMa0 : MemArg := { align := 0, offset := 0, memIdx := some spillMemIdx }
    let spMa4 : MemArg := { align := 0, offset := 4, memIdx := some spillMemIdx }

    let mut stageParamsIns : Array Instr := #[]
    for pi in [:ft.params.size] do
      let (off, vt) := paramOffs[pi]!
      stageParamsIns := stageParamsIns ++ emitStageStoreLocal spillMemIdx off vt pi

    let mut dummyRets : Array Instr := Array.mkEmpty ft.results.size
    for rt in ft.results do dummyRets := dummyRets.push (emitDummyConst rt)

    let mut restoreLocalsIns : Array Instr := #[]
    for (li, vt, off) in localOffsets do
      restoreLocalsIns := restoreLocalsIns ++ emitSpillLoadLocal spillMemIdx savePtrLocal off vt li
    for rt in refTables do
      let locs := refLocalGroups.getD rt.valType #[]
      if !locs.isEmpty then
        restoreLocalsIns := restoreLocalsIns ++ #[
          .globalGet rt.gSp, .i32Const (locs.size : Int), .simple 0x6b,
          .localTee savePtrLocal, .globalSet rt.gSp
        ]
        for rj in [:locs.size] do
          let li := locs[rj]!
          restoreLocalsIns := restoreLocalsIns ++ #[
            .localGet savePtrLocal, .i32Const (rj : Int), .simple 0x6a, .tableGet rt.tableIdx, .localSet li,
            .localGet savePtrLocal, .i32Const (rj : Int), .simple 0x6a, .refNull rt.heapType, .tableSet rt.tableIdx
          ]

    let prologue : Array Instr := #[
      .globalGet gDepth, .localSet entryDepthLocal,
      .globalGet gState, .simple 0x45,
      .«if» .empty,
        .localGet entryDepthLocal, .i32Const (segDepth : Int), .simple 0x4f,
        .«if» .empty,
          .i32Const 4, .call ensureFn
    ] ++ stageParamsIns ++ #[
          .i32Const (k : Int), .globalSet gNextFn,
          .i32Const 1, .globalSet gIsLeaf,
          .i32Const 1, .globalSet gState
    ] ++ dummyRets ++ #[
          .simple 0x0f,
        .simple 0x0b,
        .localGet entryDepthLocal, .i32Const 1, .simple 0x6a, .globalSet gDepth,
      .simple 0x05,
        .globalGet gSp, .i32Const (frameSize : Int), .simple 0x6b,
        .localTee savePtrLocal, .globalSet gSp,
        .localGet savePtrLocal, .memOp 0x28 spMa0, .localSet callIdxLocal,
        .localGet savePtrLocal, .memOp 0x28 spMa4, .localSet isLeafLocal
    ] ++ restoreLocalsIns ++ #[
        .localGet entryDepthLocal, .i32Const 1, .simple 0x6a, .globalSet gDepth,
      .simple 0x0b
    ]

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
      exnMode := exnMode
      exportWrapOf := exportWrapOf
      rethrowPendingFn? := rethrowPendingFn?
      depthIsoWrapOf := depthIsoWrapOf
      depthIsoIndirectOf := depthIsoIndirectOf
    }
    let initFrames : Array (Option Nat) := #[some unwindFid, some 0]
    let loweredBody0 := emitElasticStmts ctx initFrames stmts
    -- Note: `.returnCall` / `.returnCallIndirect` are ALREADY handled cleanly by `emitElasticTailCall`
    -- (preserving direct `entryDepthLocal == 0` tail calls!) and `isolateCallsForRethrow` (wrapping
    -- all tail calls inside un-hoisted catch arms). Only rewrite non-tail `.call`, `.callIndirect`,
    -- and `.refFunc` here so we do not clobber the `entryDepthLocal == 0` fast-path!
    let loweredBody := loweredBody0.map fun ins =>
      match ins with
      | .call g =>
        match depthIsoWrapOf.get? g with | some w => .call w | none => ins
      | .callIndirect tidx tblIdx =>
        match depthIsoIndirectOf.get? (tidx, tblIdx) with | some h => .call h | none => ins
      | .refFunc f =>
        match tableWrapOf.get? f with
        | some w => .refFunc w
        | none =>
          if forceRootTableWrap then ins
          else match depthIsoWrapOf.get? f with | some w => .refFunc w | none => ins
      | other => other

    let mut normalRet : Array Instr := #[.localGet entryDepthLocal, .globalSet gDepth]
    for (rl, _) in funcRetLocals do normalRet := normalRet.push (.localGet rl)
    normalRet := normalRet.push (.simple 0x0f)

    let mut storeLocalsIns : Array Instr := #[]
    for (li, vt, off) in localOffsets do
      storeLocalsIns := storeLocalsIns ++ emitSpillStoreLocal spillMemIdx savePtrLocal off vt li
    let mut storeRefLocalsIns : Array Instr := #[]
    for rt in refTables do
      let locs := refLocalGroups.getD rt.valType #[]
      if !locs.isEmpty then
        storeRefLocalsIns := storeRefLocalsIns ++ #[
          .i32Const (locs.size : Int), .call rt.ensureFn,
          .globalGet rt.gSp, .localSet savePtrLocal
        ]
        for rj in [:locs.size] do
          let li := locs[rj]!
          storeRefLocalsIns := storeRefLocalsIns ++ #[
            .localGet savePtrLocal, .i32Const (rj : Int), .simple 0x6a, .localGet li, .tableSet rt.tableIdx
          ]
        storeRefLocalsIns := storeRefLocalsIns ++ #[
          .localGet savePtrLocal, .i32Const (locs.size : Int), .simple 0x6a, .globalSet rt.gSp
        ]

    let epilogue : Array Instr := #[
      .i32Const (frameSize : Int), .call ensureFn,
      .globalGet gSp, .localTee savePtrLocal,
      .localGet callIdxLocal, .memOp 0x36 spMa0,
      .localGet savePtrLocal, .localGet isLeafLocal, .memOp 0x36 spMa4
    ] ++ storeLocalsIns ++ #[
      .localGet savePtrLocal, .i32Const (frameSize : Int), .simple 0x6a, .globalSet gSp
    ] ++ storeRefLocalsIns ++ #[
      .localGet entryDepthLocal, .globalSet gDepth
    ] ++ dummyRets ++ #[.simple 0x0b]

    let fullInstrs : Array Instr :=
      prologue ++
      #[.block .empty, .block .empty] ++
      loweredBody ++
      #[.simple 0x0b] ++ normalRet ++ #[.simple 0x0b] ++
      epilogue

    let nonParamLocals := finalLocalTypes.extract ft.params.size finalLocalTypes.size
    b := b.setFuncBody fIdx {
      locals := packLocalDecls nonParamLocals
      instrs := fullInstrs
    }

  -- 4. Redirect direct calls to `targetSet` inside uninstrumented original functions (leaving
  --    calls to imports / other uninstrumented functions untouched — Maintainability #2!)
  for ci in [:m.codes.size] do
    let fIdx := nImp + ci
    if finalTargetSet.contains fIdx then continue
    let body := b.mod.codes[ci]!
    let mut changed := false
    let mut outIns : Array Instr := Array.mkEmpty body.instrs.size
    for ins in body.instrs do
      match ins with
      | .call g =>
        match exportWrapOf.get? g with
        | some w => outIns := outIns.push (.call w); changed := true
        | none => outIns := outIns.push ins
      | .returnCall g =>
        match exportWrapOf.get? g with
        | some w => outIns := outIns.push (.returnCall w); changed := true
        | none => outIns := outIns.push ins
      | .refFunc g =>
        match tableWrapOf.get? g with
        | some w => outIns := outIns.push (.refFunc w); changed := true
        | none =>
          if forceRootTableWrap then
            outIns := outIns.push ins
          else
            match depthIsoWrapOf.get? g with
            | some w => outIns := outIns.push (.refFunc w); changed := true
            | none => outIns := outIns.push ins
      | _ => outIns := outIns.push ins
    if changed then
      b := b.setFuncBody fIdx { body with instrs := outIns }

  -- 4b. Rewrite any linked Elastic Stack introspection intrinsics (`() -> i32`) in place
  -- so C/C++ and JS callers observe live per-thread spill bytes, limit, and native segment depth!
  let effectiveMaxBytes := maxPages * 65536
  for (fIdx, nm) in intrinsicFnNames.toList do
    if let some intrBody := rewriteElasticIntrinsicBody nm gSp gDepth argBufSize effectiveMaxBytes then
      b := b.setFuncBody fIdx intrBody

  -- 5. Redirect exports, `start`, element table segments, and global `ref.func` initializers
  --    When `forceRootTableWrap = true`, non-target entries in `elements`/`globals` stay 100%
  --    untouched because call-site `depthIsoIndirectOf` handles `gDepth` isolation inside targets!
  let newExports := b.mod.exports.map fun ex =>
    if ex.kind == .func then
      match exportWrapOf.get? ex.index with
      | some ew => { ex with index := ew }
      | none => ex
    else ex

  let newStart := b.mod.start.map fun s => exportWrapOf.getD s s

  let newElems := b.mod.elements.map fun el =>
    match el with
    | .activeFuncs offExpr fidxs =>
      .activeFuncs offExpr (fidxs.map fun f =>
        match tableWrapOf.get? f with
        | some w => w
        | none => if forceRootTableWrap then f else depthIsoWrapOf.getD f f)
    | other => other

  let newGlobals := b.mod.globals.map fun g =>
    { g with init := g.init.map fun ins =>
        match ins with
        | .refFunc f =>
          match tableWrapOf.get? f with
          | some w => .refFunc w
          | none =>
            if forceRootTableWrap then ins
            else match depthIsoWrapOf.get? f with | some w => .refFunc w | none => ins
        | other => other }

  let outMod : WasmModule := {
    b.mod with
    exports := newExports
    start := newStart
    elements := newElems
    globals := newGlobals
  }

  -- 6. Run translation validator; fail closed on any structural or Memory 0 isolation violation
  let isValid := if cfg.validate then validateElasticModule m outMod finalTargetSet spillMemIdx else true
  if !isValid then
    return {
      wasmModule := m, instrumentedCount := 0, totalFuncs := m.codes.size,
      targetSet := finalTargetSet, spillMemIdx := spillMemIdx,
      depthIsoDirectCount := depthIsoList.size, depthIsoIndirectCount := indirectIsoPairs.size,
      validated := false,
      error? := some "ELASTIC_STACK=1 translation validation failed (`validateElasticModule` returned false)"
    }

  return {
    wasmModule := outMod
    instrumentedCount := finalTargetList.size
    totalFuncs := m.codes.size
    targetSet := finalTargetSet
    spillMemIdx := spillMemIdx
    depthIsoDirectCount := depthIsoList.size
    depthIsoIndirectCount := indirectIsoPairs.size
    validated := true
    error? := none
  }

end LeanEmscripten.Wasm
