import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser

namespace LeanEmscripten.Wasm

/-- Embind method/function invoker signature extracted from `em_embind` section. -/
structure EmbindInvoker where
  isMethod : Bool
  returns  : Bool
  isAsync  : Bool
  argCount : Nat
  deriving BEq, Hashable, Repr, Inhabited

/-- Emval invoker signature extracted from `em_embind` section. -/
structure EmvalInvoker where
  kind     : Char
  returns  : Bool
  argCount : Nat
  deriving BEq, Hashable, Repr, Inhabited

/-- Complete metadata extracted from a linked WebAssembly binary (mirrors `tools/extract_metadata.py:Metadata`). -/
structure Metadata where
  imports          : Array String := #[]
  invokeFuncs      : Array String := #[]
  emJsFuncs        : Std.HashMap String String := {}
  emJsFuncTypes    : Std.HashMap String FuncType := {}
  emAsmConsts      : Std.HashMap Nat String := {}
  jsDeps           : Array String := #[]
  embindInvokers   : Std.HashSet EmbindInvoker := {}
  emvalInvokers    : Std.HashSet EmvalInvoker := {}
  features         : Array String := #[]
  mainReadsParams  : Bool := true
  emptyCtors       : Bool := false
  functionExports  : Std.HashMap String FuncType := {}
  otherExports     : Array (Export × Option GlobalDef) := #[]
  allExports       : Array String := #[]
  rodataStart      : Nat := 0
  rodataEnd        : Nat := 0
  deriving Inhabited

/-- Convert signed 32-bit Wasm constant into unsigned linear address (`val & 0xffffffff` if negative). -/
private def toUnsigned32 (val : Int) : Nat :=
  if val < 0 then
    (val + 0x100000000).toNat &&& 0xffffffff
  else
    val.toNat

/-- Evaluate a simple Wasm constant expression (`i32.const` / `i64.const` / `global.get` / `end`). -/
def evalConstExpr (expr : Array Instr) : Option Int := Id.run do
  for ins in expr do
    match ins with
    | .i32Const v => return some v
    | .i64Const v => return some v
    | .globalGet _ => continue
    | .simple 0x0b => return some 0
    | _ => return none
  return none

/-- Resolve exported global address as unsigned linear address. -/
def getAddrFromExport (m : WasmModule) (exp : Export) : Option Nat := do
  if exp.kind != .global then none
  let g ← m.getDefinedGlobal? exp.index
  let v ← evalConstExpr g.init
  return toUnsigned32 v

/--
Scan `__wasm_init_memory` (reached from `start` function) for `memory.init` instructions
to determine linear-memory destination offsets of passive data segments (mirrors `parse_function_for_memory_inits`).
-/
def parseFuncForMemoryInits (m : WasmModule) (funcIdx : Nat)
    (offsetMap : Std.HashMap Nat Nat) (fuel : Nat := 5) : Std.HashMap Nat Nat :=
  match fuel with
  | 0 => offsetMap
  | fuel' + 1 => Id.run do
    let some body := m.getDefinedFuncBody? funcIdx | return offsetMap
    let mut map := offsetMap
    let mut constVals : Array Int := #[]
    let mut callTargets : Array Nat := #[]
    for ins in body.instrs do
      match ins with
      | .i32Const v => constVals := constVals.push v
      | .i64Const v => constVals := constVals.push v
      | .call callee => callTargets := callTargets.push callee
      | .memoryInit segIdx 0 =>
        if constVals.size >= 3 then
          if let some baseVal := constVals[constVals.size - 3]? then
            let destAddr := toUnsigned32 baseVal
            map := map.insert segIdx destAddr
      | _ => pure ()
    for t in callTargets do
      map := parseFuncForMemoryInits m t map fuel'
    return map

/-- Build a map from passive data segment index -> linear memory destination offset. -/
def getPassiveSegmentOffsets (m : WasmModule) : Std.HashMap Nat Nat :=
  match m.start with
  | some startIdx => parseFuncForMemoryInits m startIdx {} 5
  | none => {}

/-- Locate the `(DataSegment, offsetWithinSegment)` containing linear memory `address`. -/
def findSegmentWithAddress (m : WasmModule) (passiveOffsets : Std.HashMap Nat Nat)
    (address : Nat) : Option (DataSegment × Nat) := Id.run do
  -- Search active segments first
  for seg in m.datas do
    if let some offExpr := seg.offsetExpr then
      if let some v := evalConstExpr offExpr then
        let start := toUnsigned32 v
        if address >= start && address < start + seg.data.size then
          return some (seg, address - start)
  -- Search passive segments via `__wasm_init_memory` offsets
  for i in [:m.datas.size] do
    let seg := m.datas[i]!
    if seg.isPassive then
      if let some start := passiveOffsets.get? i then
        if address >= start && address < start + seg.data.size then
          return some (seg, address - start)
  return none

/-- Legacy double-backslash compatibility decoding (`data_to_string` in `extract_metadata.py`). -/
private def dataToString (bs : ByteArray) : String :=
  (String.fromUTF8Lossy bs).replace "\\\\" "\\"

/-- Read a NUL-terminated string starting at linear memory `address`. -/
def getStringAt (m : WasmModule) (passiveOffsets : Std.HashMap Nat Nat) (address : Nat) : Option String := do
  let (seg, off) ← findSegmentWithAddress m passiveOffsets address
  let mut endOff := off
  while endOff < seg.data.size && seg.data[endOff]! != 0 do
    endOff := endOff + 1
  return dataToString (seg.data.extract off endOff)

/-- Read all NUL-terminated strings in `[__start_<sec>, __stop_<sec>)`, keyed by linear address. -/
def getSectionStrings (m : WasmModule) (passiveOffsets : Std.HashMap Nat Nat)
    (sectionName : String) : Array (Nat × String) := Id.run do
  let some startExp := m.getExport? s!"__start_{sectionName}" | return #[]
  let some stopExp := m.getExport? s!"__stop_{sectionName}" | return #[]
  let some startAddr := getAddrFromExport m startExp | return #[]
  let some stopAddr := getAddrFromExport m stopExp | return #[]
  if stopAddr <= startAddr then return #[]
  let totalLen := stopAddr - startAddr
  let some (seg, off) := findSegmentWithAddress m passiveOffsets startAddr | return #[]
  let sliceEnd := min seg.data.size (off + totalLen)
  let mut out : Array (Nat × String) := #[]
  let mut cur := off
  while cur < sliceEnd do
    let mut nul := cur
    while nul < sliceEnd && seg.data[nul]! != 0 do
      nul := nul + 1
    let str := dataToString (seg.data.extract cur nul)
    let linAddr := startAddr + (cur - off)
    out := out.push (linAddr, str)
    cur := nul + 1
  return out

/-- Translate Wasm `target_features` `+` names to Binaryen `--enable-*` feature flag names. -/
def translateTargetFeature (feat : String) : String :=
  match feat with
  | "atomics"              => "--enable-threads"
  | "simd128"              => "--enable-simd"
  | "nontrapping-fptoint"  => "--enable-nontrapping-float-to-int"
  | other                  => "--enable-" ++ other

/--
Check whether `main` / `__main_argc_argv` is a trivial 0-arg wrapper calling `__original_main`
(mirrors `is_orig_main_wrapper` in `extract_metadata.py`).
-/
def isOrigMainWrapper (m : WasmModule) (funcIdx : Nat) : Bool := Id.run do
  let some body := m.getDefinedFuncBody? funcIdx | return false
  if body.instrs.isEmpty then return false
  for ins in body.instrs do
    match ins with
    | .call callee =>
      match m.getFunctionType? callee with
      | some ft => if !ft.params.isEmpty then return false
      | none => return false
    | .localGet _ | .localSet _ => pure ()
    | .simple 0x0b | .simple 0x0f => pure ()  -- end | return
    | _ => return false
  return true

/-- Check whether `__wasm_call_ctors` consists solely of `nop` and `end`. -/
def hasEmptyCtors (m : WasmModule) : Bool := Id.run do
  let some exp := m.getExport? "__wasm_call_ctors" | return false
  if exp.kind != .func then return false
  let some body := m.getDefinedFuncBody? exp.index | return false
  for ins in body.instrs do
    match ins with
    | .simple 0x01 | .simple 0x0b => pure ()  -- nop | end
    | _ => return false
  return true

/-- Populate imports, invokeFuncs, and emJsFuncTypes from a `WasmModule`. -/
private def readModuleImports (m : WasmModule) (emJsFuncs : Std.HashMap String String)
    : Array String × Array String × Std.HashMap String FuncType := Id.run do
  let mut imports : Array String := #[]
  let mut invokeFuncs : Array String := #[]
  let mut emJsFuncTypes : Std.HashMap String FuncType := {}
  for imp in m.imports do
    match imp.desc with
    | .func tidx =>
      if imp.field.startsWith "invoke_" then
        invokeFuncs := invokeFuncs.push imp.field
      else
        imports := imports.push imp.field
      if emJsFuncs.contains imp.field then
        if let some ft := m.types[tidx]? then
          emJsFuncTypes := emJsFuncTypes.insert imp.field ft
    | .global _ _ | .tag _ =>
      imports := imports.push imp.field
    | _ => pure ()
  return (imports, invokeFuncs, emJsFuncTypes)

/-- Populate functionExports, otherExports, and allExports from a `WasmModule`. -/
private def readModuleExports (m : WasmModule)
    : Std.HashMap String FuncType × Array (Export × Option GlobalDef) × Array String := Id.run do
  let mut fnExps : Std.HashMap String FuncType := {}
  let mut otherExps : Array (Export × Option GlobalDef) := #[]
  let mut allExps : Array String := #[]
  for exp in m.exports do
    let cleanName := if exp.name.startsWith "__em_js__" then strDrop exp.name 9 else exp.name
    allExps := allExps.push cleanName
    match exp.kind with
    | .func =>
      if let some ft := m.getFunctionType? exp.index then
        fnExps := fnExps.insert exp.name ft
    | .global =>
      otherExps := otherExps.push (exp, m.getDefinedGlobal? exp.index)
    | _ =>
      otherExps := otherExps.push (exp, none)
  return (fnExps, otherExps, allExps)

/-- Extract full Emscripten `Metadata` directly from a parsed `WasmModule`. -/
def extractMetadata (m : WasmModule) (standaloneWasm : Bool := false) : Metadata := Id.run do
  let passiveOffsets := getPassiveSegmentOffsets m

  -- 1. EM_JS functions from exported globals `__em_js__<name>`
  let mut emJsFuncs : Std.HashMap String String := {}
  for exp in m.exports do
    if exp.kind == .global && exp.name.startsWith "__em_js__" then
      let fnName := strDrop exp.name 9
      if let some addr := getAddrFromExport m exp then
        if let some body := getStringAt m passiveOffsets addr then
          emJsFuncs := emJsFuncs.insert fnName body

  -- 2. EM_ASM strings from `[__start_em_asm, __stop_em_asm)`
  let mut emAsmConsts : Std.HashMap Nat String := {}
  for (addr, s) in getSectionStrings m passiveOffsets "em_asm" do
    if !s.isEmpty then
      emAsmConsts := emAsmConsts.insert addr s

  -- 3. EM_LIB_DEPS from `[__start_em_lib_deps, __stop_em_lib_deps)`
  let mut jsDeps : Array String := #[]
  for (_, s) in getSectionStrings m passiveOffsets "em_lib_deps" do
    if !s.isEmpty then
      jsDeps := jsDeps.push s

  -- 4. Embind / Emval invokers from `em_embind` section
  let mut embindInvokers : Std.HashSet EmbindInvoker := {}
  let mut emvalInvokers : Std.HashSet EmvalInvoker := {}
  for (_, desc) in getSectionStrings m passiveOffsets "em_embind" do
    let cs := desc.toList.toArray
    if cs.size >= 4 then
      if cs[0]! == 'v' then
        let kind := cs[1]!
        let ret := cs[2]! == 't'
        let argCnt := (strDrop desc 3).toNat?.getD 0
        emvalInvokers := emvalInvokers.insert { kind := kind, returns := ret, argCount := argCnt }
      else
        let isMethod := cs[0]! == 't'
        let ret := cs[1]! == 't'
        let isAsync := cs[2]! == 't'
        let argCnt := (strDrop desc 3).toNat?.getD 0
        embindInvokers := embindInvokers.insert {
          isMethod := isMethod, returns := ret, isAsync := isAsync, argCount := argCnt
        }

  -- 5. Target features -> Binaryen `--enable-*`
  let rawFeats := parseTargetFeatures m
  let mut features : Array String := #[]
  for (feat, pref) in rawFeats do
    if pref == .used then
      features := features.push (translateTargetFeature feat)

  -- 6. mainReadsParams
  let mainReadsParams : Bool :=
    if standaloneWasm then true
    else
      match m.getExport? "__main_argc_argv" <|> m.getExport? "main" with
      | some exp =>
        if exp.kind == .func then !isOrigMainWrapper m exp.index else false
      | none => false

  -- 7. rodata bounds
  let rodataStart := (m.getExport? "__rodata_start").bind (getAddrFromExport m) |>.getD 0
  let rodataEnd := (m.getExport? "__rodata_end").bind (getAddrFromExport m) |>.getD 0

  let (imports, invokeFuncs, emJsFuncTypes) := readModuleImports m emJsFuncs
  let (fnExps, otherExps, allExps) := readModuleExports m

  return {
    imports := imports
    invokeFuncs := invokeFuncs
    emJsFuncs := emJsFuncs
    emJsFuncTypes := emJsFuncTypes
    emAsmConsts := emAsmConsts
    jsDeps := jsDeps
    embindInvokers := embindInvokers
    emvalInvokers := emvalInvokers
    features := features
    mainReadsParams := mainReadsParams
    emptyCtors := hasEmptyCtors m
    functionExports := fnExps
    otherExports := otherExps
    allExports := allExps
    rodataStart := rodataStart
    rodataEnd := rodataEnd
  }

/-- Re-read exports and imports after legalization/finalization (`update_metadata`). -/
def updateMetadata (m : WasmModule) (prev : Metadata) : Metadata :=
  let (imports, invokeFuncs, emJsFuncTypes) := readModuleImports m prev.emJsFuncs
  let (fnExps, otherExps, allExps) := readModuleExports m
  {
    prev with
    imports := imports
    invokeFuncs := invokeFuncs
    emJsFuncTypes := emJsFuncTypes
    functionExports := fnExps
    otherExports := otherExps
    allExports := allExps
  }

end LeanEmscripten.Wasm
