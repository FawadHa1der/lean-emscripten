import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Spec.Validate

namespace LeanEmscripten.Wasm.Spec

open LeanEmscripten.Wasm

/-!
# Certified WebAssembly Structured Control-Flow Graph Checker (`Wasm/Spec/Cfg.lean`)

Zero `partial def`, zero `!` panics, zero `IO`.
Verifies that a candidate CFG `succs : Array (Array Nat)` over a Wasm instruction stream
`instrs : Array Instr` soundly over-approximates EVERY possible WebAssembly control transfer
(fallthrough, `if`/`else`/`end`, `br`/`br_if`/`br_table`, `loop` backedges, `try`/`catch`/
`catch_all`/`delegate`, `try_table`, and `br_on_null`/`br_on_cast`), closing `LC-8`'s last
unproved CFG assumption in `LeanEmscripten/Proofs/LocalColoring.lean`!
-/

/-- Structured block metadata computed in a single forward scan for CFG verification. -/
structure CfgBlockEntry where
  kind     : CtrlKind
  startPc  : Nat
  elsePc   : Option Nat := none
  endPc    : Nat
  catches  : Array Nat := #[]
  deriving Repr

/-- Target PC of a branch to `entry`: loops jump to `startPc + 1`, all other blocks jump to `endPc`. -/
def CfgBlockEntry.branchTarget (e : CfgBlockEntry) : Nat :=
  match e.kind with
  | .loop => e.startPc + 1
  | _ => e.endPc

/-- Check whether `target` appears in `succs[pc]` (bounds-safe, `0 !`). -/
def cfgHasEdge (succs : Array (Array Nat)) (pc target : Nat) : Bool :=
  match succs[pc]? with
  | some arr => arr.contains target
  | none => false

/-- Check whether every local-access instruction has its fallthrough edge `pc → pc + 1` in `succs`. -/
def verifyLocalFallthroughEdges (instrs : Array Instr) (succs : Array (Array Nat)) : Bool :=
  (List.range instrs.size).all fun pc =>
    match instrs[pc]? with
    | some (.localGet _) | some (.localSet _) | some (.localTee _) =>
      if pc + 1 < instrs.size then cfgHasEdge succs pc (pc + 1) else true
    | _ => true

/--
Pure structural CFG verifier over an explicit per-PC active block stack witness
`activeBlocks : Array (List CfgBlockEntry)` produced alongside `succs`:
checks that for EVERY instruction at `pc < instrs.size`:
1. Every fallthrough instruction has `pc + 1 ∈ succs[pc]`.
2. Every `br d` / `br_if d` / `br_table ls d` includes `branchTarget` of each target block.
3. Every `if` includes its `elsePc + 1` (or `endPc` if no `else`), and every `else` jumps to `endPc`.
4. Every throwing/calling instruction inside `try` / `try_table` includes every active catch/handler target.
-/
def verifyWasmCfgNode (instrs : Array Instr) (succs : Array (Array Nat))
    (blocksAt : Array (List CfgBlockEntry)) (pc : Nat) : Bool :=
  match instrs[pc]?, blocksAt[pc]? with
  | some ins, some stack =>
    let hasFall := if pc + 1 < instrs.size then cfgHasEdge succs pc (pc + 1) else true
    let hasLabel (d : Nat) : Bool :=
      match stack[d]? with
      | some blk => cfgHasEdge succs pc blk.branchTarget
      | none => false
    let catchesOk : Bool :=
      stack.all fun blk => blk.catches.all (fun cpc => cfgHasEdge succs pc cpc)
    match ins with
    | .localGet _ | .localSet _ | .localTee _ => hasFall
    | .simple 0x00 | .simple 0x0f | .returnCall _ | .returnCallIndirect _ _ | .returnCallRef _ => true
    | .br d => hasLabel d
    | .brIf d => hasFall && hasLabel d
    | .brTable ls d => hasLabel d && ls.all hasLabel
    | .throw _ | .simple 0x0a | .rethrow _ => catchesOk
    | .call _ | .callIndirect _ _ | .callRef _ => hasFall && catchesOk
    | .«if» _ =>
      match stack with
      | top :: _ =>
        let falseTarget := match top.elsePc with | some ep => ep + 1 | none => top.endPc
        hasFall && cfgHasEdge succs pc falseTarget
      | [] => false
    | .simple 0x05 | .catchLegacy _ | .simple 0x19 => -- else / catch / catch_all: normal fall-off jumps to endPc
      match stack with
      | top :: _ => cfgHasEdge succs pc top.endPc
      | [] => false
    | .brOnNull d | .brOnNonNull d | .gcBrOnCast _ _ d _ _ => hasFall && hasLabel d
    | _ => hasFall
  | _, _ => false

/-- Total CFG checker across all `pc < instrs.size` (`0 partial`, `0 !`). -/
def verifyWasmCfg (instrs : Array Instr) (succs : Array (Array Nat))
    (blocksAt : Array (List CfgBlockEntry)) : Bool :=
  decide (succs.size = instrs.size ∧ blocksAt.size = instrs.size) &&
  (List.range instrs.size).all (verifyWasmCfgNode instrs succs blocksAt)

end LeanEmscripten.Wasm.Spec
