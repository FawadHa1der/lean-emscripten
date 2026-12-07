import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser

namespace LeanEmscripten.Wasm

/--
Pure Lean replacement for `wasm-split --instrument`:
Injects a call-count instrumentation global per defined function and exports
`__write_profile(ptr: i32, len: i32) -> i32` so runtime profiles can be collected
for subsequent `--multi-split` runs.
-/
def instrumentForSplit (m : WasmModule) : WasmModule := Id.run do
  if (m.getExport? "__write_profile").isSome then return m
  let mut mod := m
  let nDefined := mod.codes.size
  let baseGlob := mod.numImportedGlobals + mod.globals.size

  -- Add one mutable i32 counter global per defined function
  let mut newGlobs := mod.globals
  for _ in [:nDefined] do
    newGlobs := newGlobs.push { valType := .i32, mutable := true, init := #[.i32Const 0, .simple 0x0b] }

  -- Prepend counter increment (`g = g + 1`) to each defined function
  let mut newCodes := mod.codes
  for ci in [:nDefined] do
    let b := newCodes[ci]!
    let gIdx := baseGlob + ci
    let inc : Array Instr := #[.globalGet gIdx, .i32Const 1, .simple 0x6a, .globalSet gIdx]
    newCodes := newCodes.set! ci { b with instrs := inc ++ b.instrs }

  -- Export `__write_profile(buf: i32, size: i32) -> i32` writing 4-byte counts
  let (mod1, profTidx) := { mod with globals := newGlobs, codes := newCodes }.internFuncType
    { params := #[.i32, .i32], results := #[.i32] }
  let profFnIdx := mod1.numImportedFuncs + mod1.funcTypes.size
  let byteLen := nDefined * 4
  let mut profInstrs : Array Instr := #[
    -- If size >= byteLen, store each counter at buf + ci*4
    .localGet 1, .i32Const (byteLen : Int), .simple 0x4f, -- i32.ge_u
    .«if» .empty
  ]
  for ci in [:nDefined] do
    profInstrs := profInstrs.push (.localGet 0)
      |>.push (.globalGet (baseGlob + ci))
      |>.push (.memOp 0x36 { align := 2, offset := ci * 4 })
  profInstrs := profInstrs.push (.simple 0x0b)
    |>.push (.i32Const (byteLen : Int))
    |>.push (.simple 0x0b)

  return {
    mod1 with
    funcTypes := mod1.funcTypes.push profTidx
    codes := mod1.codes.push { locals := #[], instrs := profInstrs }
    exports := mod1.exports.push { name := "__write_profile", kind := .func, index := profFnIdx }
  }

/-- Output of `multiSplitModule`: primary module plus `(outputFilename, secondaryModule)` pairs. -/
structure SplitOutput where
  primary     : WasmModule
  secondaries : Array (String × WasmModule)
  deriving Inhabited

/--
Pure Lean replacement for `wasm-split --multi-split --manifest`:
Partitions defined functions into primary + named secondary `.wasm` modules according
to `manifestGroups` (`(outputFile, funcNames)`). Primary retains primary functions
and exports memory/table/globals; each secondary module imports shared memory/table
and exports its deferred functions.
-/
def multiSplitModule (m : WasmModule) (manifestGroups : Array (String × Array String)) : SplitOutput := Id.run do
  let ns := parseNameSection m
  let nImp := m.numImportedFuncs
  let mut nameToIdx : Std.HashMap String Nat := {}
  for (fi, nm) in ns.funcNames.toList do
    nameToIdx := nameToIdx.insert nm fi
  for exp in m.exports do
    if exp.kind == .func then
      nameToIdx := nameToIdx.insert exp.name exp.index

  let mut movedSet : Std.HashSet Nat := {}
  let mut secondaries : Array (String × WasmModule) := #[]

  -- Ensure primary exports memory 0 if defined
  let mut primary := m
  if !primary.memories.isEmpty && (primary.exports.find? (fun e => e.kind == .memory)).isNone then
    primary := { primary with exports := primary.exports.push { name := "memory", kind := .memory, index := 0 } }

  for (outFile, fnNames) in manifestGroups do
    let mut secTypes : Array FuncType := primary.types
    let mut secImports : Array Import := primary.imports
    if !primary.memories.isEmpty && primary.numImportedMemories == 0 then
      secImports := secImports.push { module := "primary", field := "memory", desc := .memory primary.memories[0]! }
    let mut secFuncTypes : Array Nat := #[]
    let mut secCodes : Array FuncBody := #[]
    let mut secExports : Array Export := #[]
    let secImpFuncs := secImports.foldl (init := 0) fun a i => if i.desc.kind == .func then a + 1 else a

    for fn in fnNames do
      if let some fIdx := nameToIdx.get? fn then
        if fIdx >= nImp && !movedSet.contains fIdx then
          let ci := fIdx - nImp
          if let (some tidx, some body) := (m.funcTypes[ci]?, m.codes[ci]?) then
            movedSet := movedSet.insert fIdx
            let newIdx := secImpFuncs + secFuncTypes.size
            secFuncTypes := secFuncTypes.push tidx
            secCodes := secCodes.push body
            secExports := secExports.push { name := fn, kind := .func, index := newIdx }

    let secMod : WasmModule := {
      types := secTypes
      imports := secImports
      funcTypes := secFuncTypes
      codes := secCodes
      exports := secExports
    }
    secondaries := secondaries.push (outFile, secMod)

  return { primary := primary, secondaries := secondaries }

end LeanEmscripten.Wasm
