import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser
import LeanEmscripten.Wasm.Encoder

namespace LeanEmscripten.Wasm

/-- One node in the combined JS<->Wasm DCE graph (exact `wasm-metadce` JSON schema). -/
structure DceGraphNode where
  name    : String
  reaches : Array String := #[]
  root    : Bool := false
  «export» : Option String := none
  «import» : Option (String × String) := none
  deriving Repr, Inhabited

/-- Parse `wasm-metadce` JSON graph array into `Array DceGraphNode`. -/
def parseDceGraph (json : Lean.Json) : Except String (Array DceGraphNode) := do
  let arr ← json.getArr?
  let mut nodes : Array DceGraphNode := Array.mkEmpty arr.size
  for item in arr do
    let name ← item.getObjValAs? String "name"
    let reaches : Array String :=
      match item.getObjValAs? (Array String) "reaches" with
      | .ok r => r
      | .error _ => #[]
    let root : Bool :=
      match item.getObjValAs? Bool "root" with
      | .ok b => b
      | .error _ => false
    let expOpt : Option String :=
      match item.getObjValAs? String "export" with
      | .ok s => some s
      | .error _ => none
    let impOpt : Option (String × String) :=
      match item.getObjValAs? (Array String) "import" with
      | .ok a => if a.size >= 2 then some (a[0]!, a[1]!) else none
      | .error _ => none
    nodes := nodes.push { name := name, reaches := reaches, root := root, «export» := expOpt, «import» := impOpt }
  return nodes

/-- Collect all `(funcIdx, globalIdx)` references inside an instruction array. -/
private def collectInstrRefs (instrs : Array Instr) : Array Nat × Array Nat := Id.run do
  let mut funcs : Array Nat := #[]
  let mut globs : Array Nat := #[]
  for ins in instrs do
    match ins with
    | .call fi | .returnCall fi | .refFunc fi => funcs := funcs.push fi
    | .globalGet gi | .globalSet gi => globs := globs.push gi
    | _ => pure ()
  return (funcs, globs)

/-- Result of pure Lean `metaDce`: pruned `WasmModule` + list of unused graph node names. -/
structure MetaDceResult where
  wasmModule  : WasmModule
  unusedNodes : Array String
  deriving Inhabited

/--
Pure Lean replacement for Binaryen's `wasm-metadce`.
Computes exact reachability across the combined JS<->Wasm graph, prunes unreachable
Wasm exports, defined functions, imported functions, and globals, remaps all function
and global indices cleanly (including `name` section and active element segments),
and reports all unreachable outer graph nodes back to JS DCE (`applyDCEGraphRemovals`).
-/
def runMetaDce (m : WasmModule) (graph : Array DceGraphNode) : MetaDceResult := Id.run do
  -- Index outer graph nodes
  let mut nodeMap : Std.HashMap String DceGraphNode := {}
  let mut exportToNode : Std.HashMap String String := {}
  let mut importToNode : Std.HashMap (String × String) String := {}
  for n in graph do
    nodeMap := nodeMap.insert n.name n
    if let some e := n.«export» then
      exportToNode := exportToNode.insert e n.name
    if let some imp := n.«import» then
      importToNode := importToNode.insert imp n.name

  -- Map imported func index -> (module, field)
  let mut impFuncKeys : Std.HashMap Nat (String × String) := {}
  let mut impGlobKeys : Std.HashMap Nat (String × String) := {}
  let mut fi : Nat := 0
  let mut gi : Nat := 0
  for imp in m.imports do
    match imp.desc with
    | .func _ =>
      impFuncKeys := impFuncKeys.insert fi (imp.module, imp.field)
      fi := fi + 1
    | .global _ _ =>
      impGlobKeys := impGlobKeys.insert gi (imp.module, imp.field)
      gi := gi + 1
    | _ => pure ()
  let nImpFuncs := fi
  let nImpGlobs := gi

  -- Also index table-referenced functions (any function in an active element segment is reachable if call_indirect is used)
  let mut tableFuncs : Array Nat := #[]
  for el in m.elements do
    match el with
    | .activeFuncs _ fidxs => tableFuncs := tableFuncs ++ fidxs
    | _ => pure ()

  -- BFS worklist over three namespaces: outer graph nodes, wasm funcs, wasm globals
  let mut liveNodes : Std.HashSet String := {}
  let mut liveFuncs : Std.HashSet Nat := {}
  let mut liveGlobs : Std.HashSet Nat := {}
  let mut nodeQueue : Array String := #[]
  let mut funcQueue : Array Nat := #[]
  let mut globQueue : Array Nat := #[]
  let mut tableUsed := false

  let enqueueNode (name : String) (ln : Std.HashSet String) (nq : Array String) :=
    if !ln.contains name then (ln.insert name, nq.push name) else (ln, nq)
  let enqueueFunc (idx : Nat) (lf : Std.HashSet Nat) (fq : Array Nat) :=
    if !lf.contains idx then (lf.insert idx, fq.push idx) else (lf, fq)
  let enqueueGlob (idx : Nat) (lg : Std.HashSet Nat) (gq : Array Nat) :=
    if !lg.contains idx then (lg.insert idx, gq.push idx) else (lg, gq)

  -- Seed roots from outer graph
  for n in graph do
    if n.root then
      (liveNodes, nodeQueue) := enqueueNode n.name liveNodes nodeQueue

  -- Seed start function
  if let some sIdx := m.start then
    (liveFuncs, funcQueue) := enqueueFunc sIdx liveFuncs funcQueue

  -- Seed globals used in data / element offset expressions
  for seg in m.datas do
    if let some expr := seg.offsetExpr then
      let (fs, gs) := collectInstrRefs expr
      for f in fs do (liveFuncs, funcQueue) := enqueueFunc f liveFuncs funcQueue
      for g in gs do (liveGlobs, globQueue) := enqueueGlob g liveGlobs globQueue
  for el in m.elements do
    match el with
    | .activeFuncs expr _ =>
      let (fs, gs) := collectInstrRefs expr
      for f in fs do (liveFuncs, funcQueue) := enqueueFunc f liveFuncs funcQueue
      for g in gs do (liveGlobs, globQueue) := enqueueGlob g liveGlobs globQueue
    | .raw _ _ =>
      -- Be conservative if raw element segments exist
      tableUsed := true

  -- Map export name -> Export
  let mut expMap : Std.HashMap String Export := {}
  for e in m.exports do
    expMap := expMap.insert e.name e
    -- Any Wasm export NOT represented in the outer DCE graph stays conservatively live
    if !exportToNode.contains e.name then
      match e.kind with
      | .func => (liveFuncs, funcQueue) := enqueueFunc e.index liveFuncs funcQueue
      | .global => (liveGlobs, globQueue) := enqueueGlob e.index liveGlobs globQueue
      | .table => tableUsed := true
      | _ => pure ()

  -- Fixed-point BFS propagation
  let mut nHead := 0
  let mut fHead := 0
  let mut gHead := 0
  while nHead < nodeQueue.size || fHead < funcQueue.size || gHead < globQueue.size do
    while nHead < nodeQueue.size do
      let cur := nodeQueue[nHead]!
      nHead := nHead + 1
      if let some node := nodeMap.get? cur then
        for r in node.reaches do
          (liveNodes, nodeQueue) := enqueueNode r liveNodes nodeQueue
        if let some expName := node.«export» then
          if let some exp := expMap.get? expName then
            match exp.kind with
            | .func => (liveFuncs, funcQueue) := enqueueFunc exp.index liveFuncs funcQueue
            | .global => (liveGlobs, globQueue) := enqueueGlob exp.index liveGlobs globQueue
            | .table =>
              if !tableUsed then
                tableUsed := true
                for tf in tableFuncs do
                  (liveFuncs, funcQueue) := enqueueFunc tf liveFuncs funcQueue
            | _ => pure ()

    while fHead < funcQueue.size do
      let curF := funcQueue[fHead]!
      fHead := fHead + 1
      if curF < nImpFuncs then
        if let some key := impFuncKeys.get? curF then
          if let some nodeName := importToNode.get? key then
            (liveNodes, nodeQueue) := enqueueNode nodeName liveNodes nodeQueue
      else
        if let some body := m.codes[curF - nImpFuncs]? then
          let (fs, gs) := collectInstrRefs body.instrs
          for f in fs do (liveFuncs, funcQueue) := enqueueFunc f liveFuncs funcQueue
          for g in gs do (liveGlobs, globQueue) := enqueueGlob g liveGlobs globQueue
          if !tableUsed then
            let usesIndirect := body.instrs.any fun ins =>
              match ins with
              | .callIndirect _ _ | .returnCallIndirect _ _ => true
              | _ => false
            if usesIndirect then
              tableUsed := true
              for tf in tableFuncs do
                (liveFuncs, funcQueue) := enqueueFunc tf liveFuncs funcQueue

    while gHead < globQueue.size do
      let curG := globQueue[gHead]!
      gHead := gHead + 1
      if curG < nImpGlobs then
        if let some key := impGlobKeys.get? curG then
          if let some nodeName := importToNode.get? key then
            (liveNodes, nodeQueue) := enqueueNode nodeName liveNodes nodeQueue
      else
        if let some gdef := m.globals[curG - nImpGlobs]? then
          let (fs, gs) := collectInstrRefs gdef.init
          for f in fs do (liveFuncs, funcQueue) := enqueueFunc f liveFuncs funcQueue
          for g in gs do (liveGlobs, globQueue) := enqueueGlob g liveGlobs globQueue

  -- Collect unused outer graph nodes
  let mut unusedNodes : Array String := #[]
  for n in graph do
    if !liveNodes.contains n.name then
      unusedNodes := unusedNodes.push n.name

  -- Only prune Wasm internals safely when no raw opaque element segments exist (which could hold unremapped func indices)
  let hasRawElem := m.elements.any fun el => match el with | .raw _ _ => true | _ => false
  if hasRawElem then
    -- Still prune dead exports cleanly!
    let keptExports := m.exports.filter fun e =>
      match exportToNode.get? e.name with
      | some nn => liveNodes.contains nn
      | none => true
    return { wasmModule := { m with exports := keptExports }, unusedNodes := unusedNodes }

  -- Build old -> new index maps for functions and globals
  let mut newImports : Array Import := #[]
  let mut funcRemap : Std.HashMap Nat Nat := {}
  let mut globRemap : Std.HashMap Nat Nat := {}
  let mut oldImpF := 0
  let mut newImpF := 0
  let mut oldImpG := 0
  let mut newImpG := 0

  for imp in m.imports do
    match imp.desc with
    | .func _ =>
      if liveFuncs.contains oldImpF then
        funcRemap := funcRemap.insert oldImpF newImpF
        newImports := newImports.push imp
        newImpF := newImpF + 1
      oldImpF := oldImpF + 1
    | .global _ _ =>
      if liveGlobs.contains oldImpG then
        globRemap := globRemap.insert oldImpG newImpG
        newImports := newImports.push imp
        newImpG := newImpG + 1
      oldImpG := oldImpG + 1
    | _ =>
      newImports := newImports.push imp

  let mut newFuncTypes : Array Nat := #[]
  let mut newCodesRaw : Array FuncBody := #[]
  let mut nextF := newImpF
  for i in [:m.funcTypes.size] do
    let oldF := nImpFuncs + i
    if liveFuncs.contains oldF then
      funcRemap := funcRemap.insert oldF nextF
      newFuncTypes := newFuncTypes.push m.funcTypes[i]!
      if let some b := m.codes[i]? then
        newCodesRaw := newCodesRaw.push b
      nextF := nextF + 1

  let mut newGlobalsRaw : Array GlobalDef := #[]
  let mut nextG := newImpG
  for i in [:m.globals.size] do
    let oldG := nImpGlobs + i
    if liveGlobs.contains oldG then
      globRemap := globRemap.insert oldG nextG
      newGlobalsRaw := newGlobalsRaw.push m.globals[i]!
      nextG := nextG + 1

  let remapInstr : Instr → Instr
    | .call f => .call (funcRemap.getD f f)
    | .returnCall f => .returnCall (funcRemap.getD f f)
    | .refFunc f => .refFunc (funcRemap.getD f f)
    | .globalGet g => .globalGet (globRemap.getD g g)
    | .globalSet g => .globalSet (globRemap.getD g g)
    | other => other

  let newCodes := newCodesRaw.map fun b => { b with instrs := b.instrs.map remapInstr }
  let newGlobals := newGlobalsRaw.map fun g => { g with init := g.init.map remapInstr }
  let newDatas := m.datas.map fun seg =>
    { seg with offsetExpr := seg.offsetExpr.map (·.map remapInstr) }
  let newElements := m.elements.map fun el =>
    match el with
    | .activeFuncs off fidxs =>
      .activeFuncs (off.map remapInstr) (fidxs.map fun f => funcRemap.getD f f)
    | raw => raw
  let newStart := m.start.map fun f => funcRemap.getD f f

  let mut newExports : Array Export := #[]
  for e in m.exports do
    let keepByNode := match exportToNode.get? e.name with
      | some nn => liveNodes.contains nn
      | none => true
    if keepByNode then
      match e.kind with
      | .func =>
        if let some nf := funcRemap.get? e.index then
          newExports := newExports.push { e with index := nf }
      | .global =>
        if let some ng := globRemap.get? e.index then
          newExports := newExports.push { e with index := ng }
      | _ =>
        newExports := newExports.push e

  -- Update `name` custom section indices if present
  let newCustoms := m.customSections.map fun cs =>
    if cs.name == "name" then
      let ns := parseNameSection m
      let (fnMap, gMap) := Id.run do
        let mut fnM : Std.HashMap Nat String := {}
        for (oldIdx, nm) in ns.funcNames.toList do
          if let some newIdx := funcRemap.get? oldIdx then
            fnM := fnM.insert newIdx nm
        let mut gM : Std.HashMap Nat String := {}
        for (oldIdx, nm) in ns.globalNames.toList do
          if let some newIdx := globRemap.get? oldIdx then
            gM := gM.insert newIdx nm
        return (fnM, gM)
      let reencoded := encodeNameSection { ns with funcNames := fnMap, globalNames := gMap }
      match parseModule (wasmMagic ++ wasmVersion ++ reencoded) with
      | .ok tmpMod => (tmpMod.getCustomSection? "name").getD cs
      | .error _ => cs
    else
      cs

  return {
    wasmModule := {
      m with
      imports := newImports
      funcTypes := newFuncTypes
      globals := newGlobals
      exports := newExports
      start := newStart
      elements := newElements
      codes := newCodes
      datas := newDatas
      customSections := newCustoms
    }
    unusedNodes := unusedNodes
  }

end LeanEmscripten.Wasm
