import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.SizePasses
import LeanEmscripten.Wasm.Spec.Cfg

namespace LeanEmscripten.Wasm

/-!
# Liveness-Based WebAssembly Local Graph Coloring (`LeanEmscripten.Wasm.LocalColoring`)

Coalesces non-interfering non-parameter WebAssembly locals of identical `ValType`
into minimal local slots using exact structured-CFG backward liveness analysis,
bit-vector interference construction, greedy graph coloring, and a formally
verified soundness checker (`verifyLocalColoring`).

## Why This Matters for WebAssembly Stack Depth
Baseline/tier-1 Wasm JITs (such as V8 Liftoff in Chrome Web Workers, capped at
~500 KiB native stack) allocate a fixed native stack slot per declared Wasm local
for the entire activation. Lean 4's C codegen produces functions with 250-370 locals
across disjoint branches (`whnfEasyCases`: 302 locals, `evalTactic`: 290 locals,
`checkMVar`: 368 locals -> ~2.5 KiB/frame). Coalescing disjoint locals shrinks
these to ~15-35 locals (5-8x smaller Liftoff frames and 10x smaller Elastic Stack
spill frames).

## Soundness Guarantees
1. Parameter indices `0 .. ft.params.size - 1` are never remapped (`cmap p = p`).
2. Every remapped local preserves its exact `ValType`.
3. Backward liveness propagates reads across arbitrary nested `block`/`loop`/`if`/
   `else`/`br`/`br_if`/`br_table`/`try`/`catch`/`catch_all`/`delegate`/`try_table`
   all the way to function entry (`pc = 0`). Any non-parameter local that may be
   read before being written (relying on Wasm's implicit zero-initialization) is
   automatically live at entry and interferes with every local written along any
   path reaching that read.
4. Every transformation is guarded by `verifyLocalColoring`, whose soundness is
   mechanically proved in `LeanEmscripten/Proofs/LocalColoring.lean`.
-/

/-- Compact fixed-width bitset backed by `Array UInt64` for fast O(N/64) dataflow sets. -/
structure LocalBitSet where
  words : Array UInt64
  deriving BEq, Inhabited

namespace LocalBitSet

def empty (numWords : Nat) : LocalBitSet :=
  { words := Array.replicate numWords 0 }

@[inline] def set (bs : LocalBitSet) (bit : Nat) : LocalBitSet :=
  let w := bit >>> 6
  if h : w < bs.words.size then
    let mask : UInt64 := (1 : UInt64) <<< (UInt64.ofNat (bit &&& 63))
    { words := bs.words.set w (bs.words[w] ||| mask) h }
  else bs

@[inline] def clear (bs : LocalBitSet) (bit : Nat) : LocalBitSet :=
  let w := bit >>> 6
  if h : w < bs.words.size then
    let mask : UInt64 := ~~~((1 : UInt64) <<< (UInt64.ofNat (bit &&& 63)))
    { words := bs.words.set w (bs.words[w] &&& mask) h }
  else bs

@[inline] def test (bs : LocalBitSet) (bit : Nat) : Bool :=
  let w := bit >>> 6
  if h : w < bs.words.size then
    let mask : UInt64 := (1 : UInt64) <<< (UInt64.ofNat (bit &&& 63))
    (bs.words[w] &&& mask) != 0
  else false

def union (a b : LocalBitSet) : LocalBitSet := Id.run do
  let n := min a.words.size b.words.size
  let mut out := a.words
  for i in [:n] do
    out := out.set! i (out[i]! ||| b.words[i]!)
  return { words := out }

/-- Return `true` iff every bit set in `a` is also set in `b` (`a ⊆ b`). -/
def isSubsetOf (a b : LocalBitSet) : Bool := Id.run do
  let n := min a.words.size b.words.size
  for i in [:n] do
    if (a.words[i]! &&& (~~~b.words[i]!)) != 0 then
      return false
  return true

/-- Collect all set bit indices `< maxBits`. -/
def toIndices (bs : LocalBitSet) (maxBits : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for wi in [:bs.words.size] do
    let mut w := bs.words[wi]!
    if w != 0 then
      let base := wi <<< 6
      for b in [:64] do
        let idx := base + b
        if idx < maxBits && ((w &&& (1 : UInt64)) != 0) then
          out := out.push idx
        w := w >>> 1
        if w == 0 then break
  return out

/-- Fast popcount of set bits `< maxBits` using bit-clearing (`w &&& (w - 1)`). -/
def popcount (bs : LocalBitSet) (maxBits : Nat) : Nat := Id.run do
  let mut cnt : Nat := 0
  let fullWords := maxBits >>> 6
  let remBits := maxBits &&& 63
  let limit := min bs.words.size (if remBits == 0 then fullWords else fullWords + 1)
  for wi in [:limit] do
    let mut w := bs.words[wi]!
    if wi == fullWords && remBits != 0 then
      w := w &&& (((1 : UInt64) <<< UInt64.ofNat remBits) - 1)
    while w != 0 do
      w := w &&& (w - 1)
      cnt := cnt + 1
  return cnt

end LocalBitSet

/-- Unpack a function's full local type table (`params ++ declared locals`). -/
def unpackAllLocalTypes (ft : FuncType) (body : FuncBody) : Array ValType := Id.run do
  let mut out := ft.params
  for ld in body.locals do
    for _ in [:ld.count] do
      out := out.push ld.valType
  return out

/-- Unpack only the non-parameter local types of a function body. -/
def unpackNonParamLocals (body : FuncBody) : Array ValType := Id.run do
  let mut out : Array ValType := #[]
  for ld in body.locals do
    for _ in [:ld.count] do
      out := out.push ld.valType
  return out

/-- Pure instruction-level local index remapping (leaves all non-local instructions untouched). -/
def remapInstrLocal (cmap : Nat → Nat) : Instr → Instr
  | .localGet x => .localGet (cmap x)
  | .localSet x => .localSet (cmap x)
  | .localTee x => .localTee (cmap x)
  | other => other

/-- Check whether an instruction may throw a WebAssembly exception (conservatively). -/
private def instrMayThrow : Instr → Bool
  | .call _ | .callIndirect _ _ | .callRef _
  | .returnCall _ | .returnCallIndirect _ _ | .returnCallRef _
  | .throw _ | .rethrow _ | .simple 0x0a => true -- 0x0a = throw_ref
  | _ => false

private structure CfgBlockInfo where
  kind        : UInt8 -- 0=func, 1=block, 2=loop, 3=if, 4=tryLegacy, 5=tryTable
  openIdx     : Nat
  elseIdx?    : Option Nat := none
  endIdx      : Nat := 0
  catchStarts : Array Nat := #[] -- instruction index right AFTER each catch/catch_all
  delegate?   : Option Nat := none
  ttTargets   : Array Nat := #[] -- label targets for tryTable catches
  inCatch     : Bool := false
  deriving Inhabited

/--
Build a sound intra-procedural CFG successor table AND certified `Spec.CfgBlockEntry` witness
stack at every PC for a structured WebAssembly function body.
Returns `some (succs, blocksAt)` where `succs.size == blocksAt.size == instrs.size` and
`Spec.verifyWasmCfg instrs succs blocksAt` certifies every control-flow edge (`LC-8`).
-/
def buildWasmCfgWithWitness (instrs : Array Instr)
    : Option (Array (Array Nat) × Array (List Spec.CfgBlockEntry)) := Id.run do
  let n := instrs.size
  if n == 0 then return some (#[], #[])

  -- Pass 1: Match every opener (`block`/`loop`/`if`/`tryLegacy`/`tryTable`) with its
  -- `else`, `catch`/`catch_all`, and `end`/`delegate` positions.
  let mut elseOf : Std.HashMap Nat Nat := {}
  let mut endOf : Std.HashMap Nat Nat := {}
  let mut catchesOf : Std.HashMap Nat (Array Nat) := {}
  let mut delegateOf : Std.HashMap Nat Nat := {}
  let mut funcEnd : Nat := n - 1
  let mut openStack : Array (UInt8 × Option Nat) := #[(0, none)] -- kind=0 func frame (distinct from instrs[0]!)

  for i in [:n] do
    match instrs[i]! with
    | .block _ => openStack := openStack.push (1, some i)
    | .loop _ => openStack := openStack.push (2, some i)
    | .«if» _ => openStack := openStack.push (3, some i)
    | .tryLegacy _ => openStack := openStack.push (4, some i)
    | .tryTable _ _ => openStack := openStack.push (5, some i)
    | .simple 0x05 => -- else
      let some (k, some oidx) := openStack.back? | return none
      if k != 3 then return none
      elseOf := elseOf.insert oidx i
    | .catchLegacy _ | .simple 0x19 => -- catch / catch_all
      let some (k, some oidx) := openStack.back? | return none
      if k != 4 then return none
      let prev := catchesOf.getD oidx #[]
      catchesOf := catchesOf.insert oidx (prev.push (i + 1))
    | .delegate d =>
      let some (k, some oidx) := openStack.back? | return none
      if k != 4 then return none
      endOf := endOf.insert oidx i
      delegateOf := delegateOf.insert oidx d
      openStack := openStack.pop
    | .simple 0x0b => -- end
      match openStack.back? with
      | none => return none
      | some (_, none) =>
        -- Function end: stored in `funcEnd`, NEVER overwriting `endOf[0]`!
        funcEnd := i
        openStack := openStack.pop
      | some (_, some oidx) =>
        endOf := endOf.insert oidx i
        openStack := openStack.pop
    | _ => pure ()

  if !openStack.isEmpty then return none

  -- Pass 2: Compute exact CFG successors and certified block-stack witness for every PC `0 .. n - 1`.
  let exitNode := n
  let mut succs : Array (Array Nat) := Array.replicate n #[]
  let mut blocksAt : Array (List Spec.CfgBlockEntry) := Array.replicate n []
  let mut frames : Array CfgBlockInfo := #[{ kind := 0, openIdx := 0, endIdx := funcEnd }]

  let labelTarget (fs : Array CfgBlockInfo) (depth : Nat) : Option Nat :=
    if depth >= fs.size then none
    else
      let f := fs[fs.size - 1 - depth]!
      if f.kind == 2 then some (f.openIdx + 1) -- loop body entry (`CfgBlockEntry.branchTarget`)!
      else if f.kind == 0 then some exitNode -- func exit!
      else some f.endIdx

  -- Collect all exception handler entry points reachable from a throw inside `frames`.
  let activeCatchHandlers (fs : Array CfgBlockInfo) : Array Nat := Id.run do
    let mut out : Array Nat := #[]
    let mut skipUpTo : Option Nat := none
    for idxRev in [:fs.size] do
      let idx := fs.size - 1 - idxRev
      if let some targetIdx := skipUpTo then
        if idx > targetIdx then continue
        skipUpTo := none
      let f := fs[idx]!
      if f.kind == 4 && !f.inCatch then
        if let some d := f.delegate? then
          -- `delegate d` skips this try and targets the frame `d` levels outside it
          if d < idx then
            skipUpTo := some (idx - 1 - d)
          else
            -- delegates out of function
            break
        else
          for cs in f.catchStarts do
            out := out.push cs
      else if f.kind == 5 then
        for tgt in f.ttTargets do
          out := out.push tgt
    return out

  let toSpecStack (fs : Array CfgBlockInfo) (exnEdges : Array Nat) : List Spec.CfgBlockEntry := Id.run do
    let mut out : List Spec.CfgBlockEntry := []
    for k in [:fs.size] do
      let f := fs[k]!
      let ck : Spec.CtrlKind := match f.kind with
        | 0 => .func
        | 1 => .block
        | 2 => .loop
        | 3 => .«if»
        | 4 => .tryLegacy
        | _ => .tryTable
      let entry : Spec.CfgBlockEntry := {
        kind := ck
        startPc := f.openIdx
        elsePc := f.elseIdx?
        endPc := if f.kind == 0 then exitNode else f.endIdx
        catches := if k + 1 == fs.size then exnEdges else #[]
      }
      out := entry :: out
    return out

  for i in [:n] do
    let ins := instrs[i]!
    let next := if i + 1 < n then i + 1 else exitNode
    let allCatches := activeCatchHandlers frames
    let exnEdges := if instrMayThrow ins then allCatches else #[]
    blocksAt := blocksAt.set! i (toSpecStack frames allCatches)

    match ins with
    | .block _ =>
      let e := endOf.getD i (n - 1)
      frames := frames.push { kind := 1, openIdx := i, endIdx := e }
      succs := succs.set! i #[next]
    | .loop _ =>
      let e := endOf.getD i (n - 1)
      frames := frames.push { kind := 2, openIdx := i, endIdx := e }
      succs := succs.set! i #[next]
    | .«if» _ =>
      let e := endOf.getD i (n - 1)
      let el? := elseOf.get? i
      frames := frames.push { kind := 3, openIdx := i, elseIdx? := el?, endIdx := e }
      blocksAt := blocksAt.set! i (toSpecStack frames allCatches)
      let falseTarget := match el? with
        | some elIdx => if elIdx + 1 < n then elIdx + 1 else exitNode
        | none => e
      succs := succs.set! i #[next, falseTarget]
    | .simple 0x05 => -- else: reached at end of then-branch -> jumps to matching `end`
      let some top := frames.back? | return none
      succs := succs.set! i #[top.endIdx]
    | .tryLegacy _ =>
      let e := endOf.getD i (n - 1)
      let cs := catchesOf.getD i #[]
      let del? := delegateOf.get? i
      frames := frames.push { kind := 4, openIdx := i, endIdx := e, catchStarts := cs, delegate? := del?, inCatch := false }
      succs := succs.set! i #[next]
    | .catchLegacy _ | .simple 0x19 =>
      -- Normal completion of try-body or previous catch arm reaches `catch` -> jump to `end`!
      let some top := frames.back? | return none
      frames := frames.set! (frames.size - 1) { top with inCatch := true }
      succs := succs.set! i #[top.endIdx]
    | .delegate _ =>
      if frames.size <= 1 then return none
      frames := frames.pop
      succs := succs.set! i #[next]
    | .tryTable _ catches =>
      let e := endOf.getD i (n - 1)
      let mut tgts : Array Nat := #[]
      for c in catches do
        let lbl := match c with
          | .catch _ l | .catchRef _ l | .catchAll l | .catchAllRef l => l
        if let some t := labelTarget frames lbl then
          tgts := tgts.push t
      frames := frames.push { kind := 5, openIdx := i, endIdx := e, ttTargets := tgts }
      succs := succs.set! i #[next]
    | .simple 0x0b => -- end
      if frames.isEmpty then return none
      frames := frames.pop
      succs := succs.set! i #[if frames.isEmpty then exitNode else next]
    | .br d =>
      let some t := labelTarget frames d | return none
      succs := succs.set! i #[t]
    | .brIf d | .brOnNull d | .brOnNonNull d | .gcBrOnCast _ _ d _ _ =>
      let some t := labelTarget frames d | return none
      succs := succs.set! i #[next, t]
    | .brTable tgts defTgt =>
      let some dt := labelTarget frames defTgt | return none
      let mut ts : Array Nat := #[dt]
      for d in tgts do
        let some t := labelTarget frames d | return none
        if !ts.contains t then ts := ts.push t
      succs := succs.set! i ts
    | .simple 0x0f | .returnCall _ | .returnCallIndirect _ _ | .returnCallRef _ =>
      -- return / tail call: may exit or throw (if tail call throws inside try, though Wasm tail calls pop frame)
      succs := succs.set! i (#[exitNode] ++ exnEdges)
    | .simple 0x00 => -- unreachable
      succs := succs.set! i #[]
    | .throw _ | .rethrow _ | .simple 0x0a =>
      succs := succs.set! i exnEdges
    | _ =>
      succs := succs.set! i (#[next] ++ exnEdges)

  return some (succs, blocksAt)

/--
Build a sound intra-procedural CFG successor table for a structured WebAssembly function body.
Returns `some succs` where `succs.size == instrs.size` and each entry lists successor
instruction indices (`0 .. instrs.size`, where `instrs.size` is function exit).
Returns `none` if the instruction stream has malformed nesting.
-/
def buildWasmCfg (instrs : Array Instr) : Option (Array (Array Nat)) :=
  (buildWasmCfgWithWitness instrs).map (·.1)

/-- Compute backward liveness `(liveIn, liveOut)` arrays on a CFG. Returns `none` if iteration cap hit. -/
def computeBackwardLiveness (instrs : Array Instr) (succs : Array (Array Nat))
    (numLocals : Nat) (maxIters : Nat := 64) : Option (Array LocalBitSet × Array LocalBitSet) := Id.run do
  let n := instrs.size
  let numWords := (numLocals + 63) >>> 6
  let emptyBs := LocalBitSet.empty numWords
  let mut liveIn : Array LocalBitSet := Array.replicate n emptyBs
  let mut liveOut : Array LocalBitSet := Array.replicate n emptyBs

  for _ in [:maxIters] do
    let mut changed := false
    for rev in [:n] do
      let i := n - 1 - rev
      let si := succs[i]!
      let outBs :=
        if si.size == 0 then emptyBs
        else if si.size == 1 then
          let s0 := si[0]!
          if s0 < n then liveIn[s0]! else emptyBs
        else Id.run do
          let mut acc := emptyBs
          for s in si do
            if s < n then
              acc := acc.union liveIn[s]!
          return acc
      let inBs := match instrs[i]! with
        | .localGet x => outBs.set x
        | .localSet x => outBs.clear x
        | .localTee x => outBs.clear x
        | _ => outBs
      if outBs != liveOut[i]! || inBs != liveIn[i]! then
        liveOut := liveOut.set! i outBs
        liveIn := liveIn.set! i inBs
        changed := true
    if !changed then
      return some (liveIn, liveOut)
  return none

/-- Pure 64-bit word-level check: every bit `< nLocals` set in `a` is also set in `b` (`a ⊆ b`).
64× faster than bit-by-bit scanning; soundness proved directly in `Proofs/LocalColoring.lean`. -/
@[inline] def bitsetSubsetUpto (a b : LocalBitSet) (nLocals : Nat) : Bool :=
  let nw := (nLocals + 63) >>> 6
  Nat.all nw fun w _ =>
    let aw : UInt64 := if h : w < a.words.size then a.words[w] else 0
    let bw : UInt64 := if h : w < b.words.size then b.words[w] else 0
    (aw &&& (~~~bw)) == 0

/-- Pure 64-bit word-level check: every bit `k < nLocals` with `k ≠ skip` set in `a` is also set in `b`. -/
@[inline] def bitsetSubsetExceptUpto (a b : LocalBitSet) (skip nLocals : Nat) : Bool :=
  let nw := (nLocals + 63) >>> 6
  let skipW := skip >>> 6
  let skipMask : UInt64 := ~~~((1 : UInt64) <<< UInt64.ofNat (skip &&& 63))
  Nat.all nw fun w _ =>
    let aw0 : UInt64 := if h : w < a.words.size then a.words[w] else 0
    let aw : UInt64 := if w == skipW then aw0 &&& skipMask else aw0
    let bw : UInt64 := if h : w < b.words.size then b.words[w] else 0
    (aw &&& (~~~bw)) == 0

/-- Pure word-skipping check: no live-out local `y ≠ x` in word `wVal` shares color `cx`. -/
@[inline] def noWriteInterferenceWord (wVal : UInt64) (base x nLocals cx : Nat) (cmap : Array Nat) : Bool :=
  wVal == 0 ||
  Nat.all 64 fun b _ =>
    let y := base + b
    !(y < nLocals) || y == x || ((wVal &&& ((1 : UInt64) <<< UInt64.ofNat b)) == 0) || cmap[y]! != cx

/-- Pure word-skipping check: no live-out local `y ≠ x` shares color `cmap[x]!`. -/
@[inline] def noWriteInterference (outBs : LocalBitSet) (x nLocals : Nat) (cmap : Array Nat) : Bool :=
  let cx := cmap[x]!
  let nw := (nLocals + 63) >>> 6
  Nat.all nw fun w _ =>
    let wVal : UInt64 := if h : w < outBs.words.size then outBs.words[w] else 0
    noWriteInterferenceWord wVal (w <<< 6) x nLocals cx cmap

/-- Pure word-skipping check: pairwise distinct colors for all locals live at function entry (`pc = 0`). -/
@[inline] def entryNonInterference (in0 : LocalBitSet) (nLocals : Nat) (cmap : Array Nat) : Bool :=
  let nw := (nLocals + 63) >>> 6
  Nat.all nw fun wx _ =>
    let wVal : UInt64 := if h : wx < in0.words.size then in0.words[wx] else 0
    wVal == 0 ||
    Nat.all 64 fun b _ =>
      let x := (wx <<< 6) + b
      !(x < nLocals) || ((wVal &&& ((1 : UInt64) <<< UInt64.ofNat b)) == 0) ||
      noWriteInterference in0 x nLocals cmap

/-- Pure per-node dataflow & interference verifier for instruction index `i`. -/
def verifyLocalColoringNode (nLocals n : Nat) (instrs : Array Instr) (succs : Array (Array Nat))
    (liveIn liveOut : Array LocalBitSet) (cmap : Array Nat) (i : Nat) : Bool :=
  let outBs := liveOut[i]!
  let inBs := liveIn[i]!
  let edgesOk := (succs[i]!).all fun s =>
    !(s < n) || bitsetSubsetUpto liveIn[s]! outBs nLocals
  let instrOk :=
    match instrs[i]! with
    | .localGet x =>
      decide (x < nLocals) && inBs.test x && bitsetSubsetUpto outBs inBs nLocals
    | .localSet x | .localTee x =>
      decide (x < nLocals) &&
      bitsetSubsetExceptUpto outBs inBs x nLocals &&
      noWriteInterference outBs x nLocals cmap
    | _ =>
      bitsetSubsetUpto outBs inBs nLocals
  edgesOk && instrOk

/--
Formally verified soundness checker for a proposed local coloring `cmap`:
1. `cmap` has length `nParams + oldNonParams.size`, keeps every parameter `p < nParams` fixed (`cmap[p] = p`),
   and maps every non-parameter local `x` to a valid index in `[nParams, nParams + newNonParams.size)` of the
   EXACT same `ValType`.
2. `(liveIn, liveOut)` satisfies the exact backward dataflow inequalities at every CFG node `i` and edge `i → s`.
3. **Write-vs-Live Non-Interference**: At every `.localSet x` or `.localTee x` at node `i`,
   for every `y ∈ liveOut[i]` with `y ≠ x`, `cmap[x] ≠ cmap[y]`.
4. **Entry Non-Interference (Zero-Init Soundness)**: For every `x, y ∈ liveIn[0]` with `x ≠ y`,
   `cmap[x] ≠ cmap[y]`.
Direct soundness bridge `verifyLocalColoring_sound` is mechanically proved in `LeanEmscripten/Proofs/LocalColoring.lean`.
-/
def verifyLocalColoring (nParams : Nat) (oldNonParams newNonParams : Array ValType)
    (instrs : Array Instr) (succs : Array (Array Nat))
    (liveIn liveOut : Array LocalBitSet) (cmap : Array Nat) : Bool :=
  let nLocals := nParams + oldNonParams.size
  let newTotal := nParams + newNonParams.size
  let n := instrs.size
  decide (cmap.size = nLocals) &&
  decide (liveIn.size = n) &&
  decide (liveOut.size = n) &&
  decide (succs.size = n) &&
  (Nat.all nParams fun p _ => cmap[p]! == p) &&
  (Nat.all oldNonParams.size fun i _ =>
    let dst := cmap[nParams + i]!
    decide (nParams ≤ dst) && decide (dst < newTotal) &&
    newNonParams[dst - nParams]! == oldNonParams[i]!) &&
  (Nat.all n fun i _ => verifyLocalColoringNode nLocals n instrs succs liveIn liveOut cmap i) &&
  (if n == 0 then true else entryNonInterference liveIn[0]! nLocals cmap)

/--
Pure-Lean liveness-based local graph coloring pass for a single Wasm function.
Shrinks declared non-parameter locals by coalescing non-interfering locals of the
same `ValType`, verified by `verifyLocalColoring` before committing.
-/
def colorFunctionLocals (ft : FuncType) (body : FuncBody) (minLocalsToColor : Nat := 4) : FuncBody := Id.run do
  let nParams := ft.params.size
  let oldNonParams := unpackNonParamLocals body
  if oldNonParams.size < minLocalsToColor then return body
  if body.instrs.isEmpty then return body

  let nLocals := nParams + oldNonParams.size
  let some (succs, blocksAt) := buildWasmCfgWithWitness body.instrs | return body
  if !Spec.verifyWasmCfg body.instrs succs blocksAt then return body
  let some (liveIn, liveOut) := computeBackwardLiveness body.instrs succs nLocals | return body

  -- Build adjacency bitsets for interference graph using in-place `Array.modify` (zero COW copies!)
  let numWords := (nLocals + 63) >>> 6
  let mut adj : Array LocalBitSet := Array.replicate nLocals (LocalBitSet.empty numWords)
  let addEdge (g : Array LocalBitSet) (u v : Nat) : Array LocalBitSet :=
    if u == v || u >= nLocals || v >= nLocals then g
    else
      let g1 := g.modify u (·.set v)
      g1.modify v (·.set u)

  -- Write-vs-liveOut edges (bulk union on `x` + symmetric edge on each live `y`)
  for i in [:body.instrs.size] do
    match body.instrs[i]! with
    | .localSet x | .localTee x =>
      if x < nLocals then
        let outCleared := liveOut[i]!.clear x
        adj := adj.modify x (·.union outCleared)
        let liveYs := outCleared.toIndices nLocals
        for y in liveYs do
          if y < nLocals then
            adj := adj.modify y (·.set x)
    | _ => pure ()

  -- Entry-live clique edges (protects zero-initialized locals read before write)
  let entryLive := liveIn[0]!.toIndices nLocals
  for a in [:entryLive.size] do
    for b in [a + 1 : entryLive.size] do
      adj := addEdge adj entryLive[a]! entryLive[b]!

  -- Track which non-param locals are actually referenced in instructions
  let mut used : LocalBitSet := LocalBitSet.empty numWords
  for ins in body.instrs do
    match ins with
    | .localGet x | .localSet x | .localTee x => used := used.set x
    | _ => pure ()

  -- Group referenced non-param locals by ValType and greedily color each group
  let mut groupOrder : Array ValType := #[]
  let mut groups : Std.HashMap ValType (Array Nat) := {}
  for i in [:oldNonParams.size] do
    let lidx := nParams + i
    if used.test lidx then
      let vt := oldNonParams[i]!
      if !groups.contains vt then
        groupOrder := groupOrder.push vt
      groups := groups.insert vt ((groups.getD vt #[]).push lidx)

  let mut cmap : Array Nat := Array.range nLocals
  let mut newNonParams : Array ValType := #[]
  let mut anyUnreferenced := false
  for i in [:oldNonParams.size] do
    if !used.test (nParams + i) then anyUnreferenced := true

  -- Precompute interference degrees once in O(N) before Welsh-Powell sorting
  let degs : Array Nat := adj.map (·.popcount nLocals)

  for vt in groupOrder do
    let members := groups.getD vt #[]
    -- Sort members by descending interference degree (classic Welsh-Powell / Chaitin heuristic)
    let ranked := members.qsort fun a b =>
      let da := degs[a]!
      let db := degs[b]!
      if da != db then da > db else a < b
    let mut localColor : Std.HashMap Nat Nat := {} -- localIdx -> slotIdx in [0 .. numColors-1]
    let mut numColors : Nat := 0
    for x in ranked do
      -- Find smallest color not used by any interfering neighbor already colored
      let nbrs := adj[x]!.toIndices nLocals
      let mut usedColors : Std.HashSet Nat := {}
      for y in nbrs do
        if let some c := localColor.get? y then
          usedColors := usedColors.insert c
      let mut chosen := 0
      while usedColors.contains chosen do
        chosen := chosen + 1
      if chosen >= numColors then numColors := chosen + 1
      localColor := localColor.insert x chosen
    let baseSlot := nParams + newNonParams.size
    for _ in [:numColors] do
      newNonParams := newNonParams.push vt
    for (x, c) in localColor.toList do
      cmap := cmap.set! x (baseSlot + c)

  -- Unreferenced locals can safely map to any same-type slot (or a single slot of their type if none exists)
  if anyUnreferenced then
    for i in [:oldNonParams.size] do
      let lidx := nParams + i
      if !used.test lidx then
        let vt := oldNonParams[i]!
        match newNonParams.findIdx? (· == vt) with
        | some idx => cmap := cmap.set! lidx (nParams + idx)
        | none =>
          -- Completely unused local of a unique type: if we're shrinking, we can drop it cleanly
          -- by only mapping referenced locals! For verifyLocalColoring, allocate 1 slot if needed,
          -- OR skip only when strictly smaller.
          let slot := nParams + newNonParams.size
          newNonParams := newNonParams.push vt
          cmap := cmap.set! lidx slot

  -- Only commit if we actually reduced local count AND passed the verified soundness checker!
  if newNonParams.size >= oldNonParams.size then
    return body

  if !verifyLocalColoring nParams oldNonParams newNonParams body.instrs succs liveIn liveOut cmap then
    return body

  let newInstrs := body.instrs.map (remapInstrLocal fun x => cmap.getD x x)
  return {
    body with
    locals := packLocalDecls newNonParams
    instrs := newInstrs
  }

/-- Apply liveness-based local graph coloring across every defined function in a `WasmModule`. -/
def colorModuleLocals (m : WasmModule) (minLocalsToColor : Nat := 4) : WasmModule := Id.run do
  let nImp := m.numImportedFuncs
  let mut newCodes : Array FuncBody := Array.mkEmpty m.codes.size
  for ci in [:m.codes.size] do
    let ft := m.getFunctionType? (nImp + ci) |>.getD { params := #[], results := #[] }
    newCodes := newCodes.push (colorFunctionLocals ft m.codes[ci]! minLocalsToColor)
  return { m with codes := newCodes }

end LeanEmscripten.Wasm
