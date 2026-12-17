import LeanEmscripten.Encoding.Leb128
import LeanEmscripten.Wasm.Types

namespace LeanEmscripten.Wasm

def pushUleb (ba : ByteArray) (n : Nat) : ByteArray :=
  ba ++ Encoding.encodeUleb n

def pushSleb (ba : ByteArray) (z : Int) : ByteArray :=
  ba ++ Encoding.encodeSleb z

def pushLE32 (ba : ByteArray) (v : UInt32) : ByteArray :=
  ba.push v.toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 24).toUInt8

def pushLE64 (ba : ByteArray) (v : UInt64) : ByteArray :=
  let ba1 := pushLE32 ba v.toUInt32
  pushLE32 ba1 (v >>> 32).toUInt32

def pushString (ba : ByteArray) (s : String) : ByteArray :=
  let utf8 := s.toUTF8
  pushUleb ba utf8.size ++ utf8

def pushLimits (ba : ByteArray) (lim : Limits) : ByteArray :=
  let ba1 := ba.push lim.flags
  let ba2 := pushUleb ba1 lim.initial
  match lim.maximum with
  | some m => if lim.hasMax then pushUleb ba2 m else ba2
  | none => ba2

def pushValType (ba : ByteArray) : ValType → ByteArray
  | .ref true ht  => pushSleb (ba.push 0x63) ht
  | .ref false ht => pushSleb (ba.push 0x64) ht
  | vt            => ba.push vt.toByte

def pushStorageType (ba : ByteArray) : StorageType → ByteArray
  | .i8 => ba.push 0x78
  | .i16 => ba.push 0x77
  | .val vt => pushValType ba vt

def pushFieldType (ba : ByteArray) (ft : FieldType) : ByteArray :=
  (pushStorageType ba ft.storage).push (if ft.mutable then 1 else 0)

def pushCompositeType (ba : ByteArray) : CompositeType → ByteArray
  | .func ft => Id.run do
    let mut p := pushUleb (ba.push 0x60) ft.params.size
    for pt in ft.params do p := pushValType p pt
    p := pushUleb p ft.results.size
    for rt in ft.results do p := pushValType p rt
    return p
  | .«struct» fields => Id.run do
    let mut p := pushUleb (ba.push 0x5f) fields.size
    for fld in fields do p := pushFieldType p fld
    return p
  | .«array» fld => pushFieldType (ba.push 0x5e) fld

def pushSubType (ba : ByteArray) (st : SubType) : ByteArray := Id.run do
  let mut p := ba
  if st.explicitSub || !st.isFinal || !st.supers.isEmpty then
    p := p.push (if st.isFinal then 0x4f else 0x50)
    p := pushUleb p st.supers.size
    for sup in st.supers do p := pushUleb p sup
  return pushCompositeType p st.comp

def pushBlockType (ba : ByteArray) : BlockType → ByteArray
  | .empty => ba.push 0x40
  | .valType vt => pushValType ba vt
  | .typeIdx idx => pushSleb ba (idx : Int)

def pushMemArg (ba : ByteArray) (ma : MemArg) : ByteArray :=
  match ma.memIdx with
  | some midx =>
    let ba1 := pushUleb ba (ma.align ||| 0x40)
    let ba2 := pushUleb ba1 midx
    pushUleb ba2 ma.offset
  | none =>
    let ba1 := pushUleb ba ma.align
    pushUleb ba1 ma.offset

/-- Encode a single `Instr` into WebAssembly bytecode bytes. -/
def encodeInstr (ba : ByteArray) : Instr → ByteArray
  | .simple op => ba.push op
  | .block bt => pushBlockType (ba.push 0x02) bt
  | .loop bt => pushBlockType (ba.push 0x03) bt
  | .«if» bt => pushBlockType (ba.push 0x04) bt
  | .tryLegacy bt => pushBlockType (ba.push 0x06) bt
  | .catchLegacy tagIdx => pushUleb (ba.push 0x07) tagIdx
  | .throw tagIdx => pushUleb (ba.push 0x08) tagIdx
  | .rethrow depth => pushUleb (ba.push 0x09) depth
  | .br idx => pushUleb (ba.push 0x0c) idx
  | .brIf idx => pushUleb (ba.push 0x0d) idx
  | .brTable targets defTgt => Id.run do
    let mut o := pushUleb (ba.push 0x0e) targets.size
    for t in targets do
      o := pushUleb o t
    return pushUleb o defTgt
  | .call idx => pushUleb (ba.push 0x10) idx
  | .callIndirect tidx tbl => pushUleb (pushUleb (ba.push 0x11) tidx) tbl
  | .returnCall idx => pushUleb (ba.push 0x12) idx
  | .returnCallIndirect tidx tbl => pushUleb (pushUleb (ba.push 0x13) tidx) tbl
  | .callRef tidx => pushUleb (ba.push 0x14) tidx
  | .returnCallRef tidx => pushUleb (ba.push 0x15) tidx
  | .delegate depth => pushUleb (ba.push 0x18) depth
  | .tryTable bt catches => Id.run do
    let mut o := pushUleb (pushBlockType (ba.push 0x1f) bt) catches.size
    for c in catches do
      match c with
      | .catch tagIdx lbl => o := pushUleb (pushUleb (o.push 0x00) tagIdx) lbl
      | .catchRef tagIdx lbl => o := pushUleb (pushUleb (o.push 0x01) tagIdx) lbl
      | .catchAll lbl => o := pushUleb (o.push 0x02) lbl
      | .catchAllRef lbl => o := pushUleb (o.push 0x03) lbl
    return o
  | .selectT ts => Id.run do
    let mut o := pushUleb (ba.push 0x1c) ts.size
    for vt in ts do
      o := pushValType o vt
    return o
  | .localGet idx => pushUleb (ba.push 0x20) idx
  | .localSet idx => pushUleb (ba.push 0x21) idx
  | .localTee idx => pushUleb (ba.push 0x22) idx
  | .globalGet idx => pushUleb (ba.push 0x23) idx
  | .globalSet idx => pushUleb (ba.push 0x24) idx
  | .tableGet idx => pushUleb (ba.push 0x25) idx
  | .tableSet idx => pushUleb (ba.push 0x26) idx
  | .memOp op ma => pushMemArg (ba.push op) ma
  | .memorySize idx => pushUleb (ba.push 0x3f) idx
  | .memoryGrow idx => pushUleb (ba.push 0x40) idx
  | .i32Const v => pushSleb (ba.push 0x41) v
  | .i64Const v => pushSleb (ba.push 0x42) v
  | .f32Const bits => pushLE32 (ba.push 0x43) bits
  | .f64Const bits => pushLE64 (ba.push 0x44) bits
  | .refNull ht => pushSleb (ba.push 0xd0) ht
  | .refFunc idx => pushUleb (ba.push 0xd2) idx
  | .brOnNull lbl => pushUleb (ba.push 0xd5) lbl
  | .brOnNonNull lbl => pushUleb (ba.push 0xd6) lbl
  | .gcNoImm sub => pushUleb (ba.push 0xfb) sub
  | .gcTypeImm sub tidx => pushUleb (pushUleb (ba.push 0xfb) sub) tidx
  | .gcTypeFieldImm sub tidx fidx => pushUleb (pushUleb (pushUleb (ba.push 0xfb) sub) tidx) fidx
  | .gcTypeSegImm sub tidx sidx => pushUleb (pushUleb (pushUleb (ba.push 0xfb) sub) tidx) sidx
  | .gcHeapTypeImm sub ht => pushSleb (pushUleb (ba.push 0xfb) sub) ht
  | .gcBrOnCast sub flags lbl ht1 ht2 =>
    pushSleb (pushSleb (pushUleb ((pushUleb (ba.push 0xfb) sub).push flags) lbl) ht1) ht2
  | .fcNoImm sub => pushUleb (ba.push 0xfc) sub
  | .memoryInit dIdx mIdx => pushUleb (pushUleb (pushUleb (ba.push 0xfc) 8) dIdx) mIdx
  | .dataDrop dIdx => pushUleb (pushUleb (ba.push 0xfc) 9) dIdx
  | .memoryCopy dst src => pushUleb (pushUleb (pushUleb (ba.push 0xfc) 10) dst) src
  | .memoryFill mIdx => pushUleb (pushUleb (ba.push 0xfc) 11) mIdx
  | .tableInit eIdx tIdx => pushUleb (pushUleb (pushUleb (ba.push 0xfc) 12) eIdx) tIdx
  | .elemDrop eIdx => pushUleb (pushUleb (ba.push 0xfc) 13) eIdx
  | .tableCopy dst src => pushUleb (pushUleb (pushUleb (ba.push 0xfc) 14) dst) src
  | .tableGrow tIdx => pushUleb (pushUleb (ba.push 0xfc) 15) tIdx
  | .tableSize tIdx => pushUleb (pushUleb (ba.push 0xfc) 16) tIdx
  | .tableFill tIdx => pushUleb (pushUleb (ba.push 0xfc) 17) tIdx
  | .simdNoImm sub => pushUleb (ba.push 0xfd) sub
  | .simdMem sub ma => pushMemArg (pushUleb (ba.push 0xfd) sub) ma
  | .simdMemLane sub ma lane => (pushMemArg (pushUleb (ba.push 0xfd) sub) ma).push lane
  | .simdLane sub lane => (pushUleb (ba.push 0xfd) sub).push lane
  | .simdBytes16 sub bs => (pushUleb (ba.push 0xfd) sub) ++ bs
  | .atomicFence => ba.push 0xfe |>.push 0x03 |>.push 0x00
  | .atomicMem sub ma => pushMemArg (pushUleb (ba.push 0xfe) sub) ma

def encodeInstrs (ba : ByteArray) (instrs : Array Instr) : ByteArray :=
  instrs.foldl encodeInstr ba

/-- Wrap a section payload with `[secId, uleb(payload.size), payload...]`. -/
def encodeSection (secType : SecType) (payload : ByteArray) : ByteArray :=
  (ByteArray.emptyWithCapacity (payload.size + 8))
    |>.push secType.toByte
    |> (fun b => pushUleb b payload.size)
    |> (· ++ payload)

/-- Encode a WebAssembly custom section (`0x00 || uleb(len) || uleb(nameLen) || name || payload`). -/
def encodeCustomSection (name : String) (payload : ByteArray) : ByteArray :=
  let inner := pushString ByteArray.empty name ++ payload
  encodeSection .custom inner

/-- Encode a `sourceMappingURL` custom section. -/
def encodeSourceMappingURLSection (url : String) : ByteArray :=
  encodeCustomSection "sourceMappingURL" (pushString ByteArray.empty url)

/-- Encode an `external_debug_info` custom section (for `-gseparate-dwarf`). -/
def encodeExternalDebugInfoSection (url : String) : ByteArray :=
  encodeCustomSection "external_debug_info" (pushString ByteArray.empty url)

/-- Encode the inner payload bytes of a `name` custom section from a `NameSection` struct. -/
def encodeNameSectionPayload (ns : NameSection) : ByteArray := Id.run do
  let mut payload := ByteArray.empty
  if let some modName := ns.moduleName then
    let sub := pushString ByteArray.empty modName
    payload := payload.push 0
    payload := pushUleb payload sub.size ++ sub
  if !ns.funcNames.isEmpty then
    let sorted := ns.funcNames.toList.toArray.qsort fun a b => a.1 < b.1
    let mut sub := pushUleb ByteArray.empty sorted.size
    for (idx, nm) in sorted do
      sub := pushString (pushUleb sub idx) nm
    payload := payload.push 1
    payload := pushUleb payload sub.size ++ sub
  if !ns.globalNames.isEmpty then
    let sorted := ns.globalNames.toList.toArray.qsort fun a b => a.1 < b.1
    let mut sub := pushUleb ByteArray.empty sorted.size
    for (idx, nm) in sorted do
      sub := pushString (pushUleb sub idx) nm
    payload := payload.push 7
    payload := pushUleb payload sub.size ++ sub
  if !ns.dataNames.isEmpty then
    let sorted := ns.dataNames.toList.toArray.qsort fun a b => a.1 < b.1
    let mut sub := pushUleb ByteArray.empty sorted.size
    for (idx, nm) in sorted do
      sub := pushString (pushUleb sub idx) nm
    payload := payload.push 9
    payload := pushUleb payload sub.size ++ sub
  return payload

/-- Encode a `name` custom section from a `NameSection` struct. -/
def encodeNameSection (ns : NameSection) : ByteArray :=
  encodeCustomSection "name" (encodeNameSectionPayload ns)

/-- Encode a complete `WasmModule` back into a valid WebAssembly binary (standard section order). -/
def encodeModule (m : WasmModule) : ByteArray := Id.run do
  let mut out := wasmMagic ++ wasmVersion

  -- If dylink / dylink.0 custom section exists, Wasm dynamic-linking spec requires it FIRST!
  for cs in m.customSections do
    if cs.name == "dylink" || cs.name == "dylink.0" then
      out := out ++ encodeCustomSection cs.name cs.payload

  -- 1. Type section (supports both MVP `0x60` func types and WasmGC `rec`/`sub`/`struct`/`array`)
  if !m.gcTypeGroups.isEmpty then
    let mut p := pushUleb ByteArray.empty m.gcTypeGroups.size
    for grp in m.gcTypeGroups do
      if grp.explicitRec || grp.subtypes.size != 1 then
        p := pushUleb (p.push 0x4e) grp.subtypes.size
        for st in grp.subtypes do p := pushSubType p st
      else if let some st0 := grp.subtypes[0]? then
        p := pushSubType p st0
    out := out ++ encodeSection .type p
  else if !m.types.isEmpty then
    let mut p := pushUleb ByteArray.empty m.types.size
    for ft in m.types do
      p := pushCompositeType p (.func ft)
    out := out ++ encodeSection .type p

  -- 2. Import section
  if !m.imports.isEmpty then
    let mut p := pushUleb ByteArray.empty m.imports.size
    for imp in m.imports do
      p := pushString p imp.module
      p := pushString p imp.field
      match imp.desc with
      | .func tidx =>
        p := p.push 0
        p := pushUleb p tidx
      | .table tt =>
        p := p.push 1
        p := pushValType p tt.elemType
        p := pushLimits p tt.limits
      | .memory lim =>
        p := p.push 2
        p := pushLimits p lim
      | .global vt mutFlag =>
        p := p.push 3
        p := pushValType p vt
        p := p.push (if mutFlag then 1 else 0)
      | .tag tt =>
        p := p.push 4
        p := p.push tt.attr
        p := pushUleb p tt.typeIdx
    out := out ++ encodeSection .«import» p

  -- 3. Function section
  if !m.funcTypes.isEmpty then
    let mut p := pushUleb ByteArray.empty m.funcTypes.size
    for tidx in m.funcTypes do
      p := pushUleb p tidx
    out := out ++ encodeSection .function p

  -- 4. Table section (including Wasm 3.0 `0x40 0x00` initializer expressions, #36)
  if !m.tables.isEmpty then
    let mut p := pushUleb ByteArray.empty m.tables.size
    for idx in [:m.tables.size] do
      if let some tt := m.tables[idx]? then
        match (m.tableInitExprs[idx]?).join with
        | some initExpr =>
          p := p.push 0x40
          p := p.push 0x00
          p := pushValType p tt.elemType
          p := pushLimits p tt.limits
          p := encodeInstrs p initExpr
        | none =>
          p := pushValType p tt.elemType
          p := pushLimits p tt.limits
    out := out ++ encodeSection .table p

  -- 5. Memory section
  if !m.memories.isEmpty then
    let mut p := pushUleb ByteArray.empty m.memories.size
    for lim in m.memories do
      p := pushLimits p lim
    out := out ++ encodeSection .memory p

  -- 13. Tag section (spec requires Tag section between Memory and Global!)
  if !m.tags.isEmpty then
    let mut p := pushUleb ByteArray.empty m.tags.size
    for tt in m.tags do
      p := p.push tt.attr
      p := pushUleb p tt.typeIdx
    out := out ++ encodeSection .tag p

  -- 6. Global section
  if !m.globals.isEmpty then
    let mut p := pushUleb ByteArray.empty m.globals.size
    for g in m.globals do
      p := pushValType p g.valType
      p := p.push (if g.mutable then 1 else 0)
      p := encodeInstrs p g.init
    out := out ++ encodeSection .global p

  -- 7. Export section
  if !m.exports.isEmpty then
    let mut p := pushUleb ByteArray.empty m.exports.size
    for e in m.exports do
      p := pushString p e.name
      p := p.push e.kind.toByte
      p := pushUleb p e.index
    out := out ++ encodeSection .«export» p

  -- 8. Start section
  if let some startIdx := m.start then
    out := out ++ encodeSection .start (pushUleb ByteArray.empty startIdx)

  -- 9. Element section (ALL 8 structured Wasm 3.0 flags 0..7, #29)
  if !m.elements.isEmpty then
    let mut p := pushUleb ByteArray.empty m.elements.size
    for el in m.elements do
      match el with
      | .activeFuncs offExpr fidxs =>
        p := pushUleb p 0
        p := encodeInstrs p offExpr
        p := pushUleb p fidxs.size
        for fidx in fidxs do p := pushUleb p fidx
      | .passiveFuncs ek fidxs =>
        p := pushUleb p 1
        p := p.push ek
        p := pushUleb p fidxs.size
        for fidx in fidxs do p := pushUleb p fidx
      | .activeTableFuncs tidx offExpr ek fidxs =>
        p := pushUleb p 2
        p := pushUleb p tidx
        p := encodeInstrs p offExpr
        p := p.push ek
        p := pushUleb p fidxs.size
        for fidx in fidxs do p := pushUleb p fidx
      | .declarativeFuncs ek fidxs =>
        p := pushUleb p 3
        p := p.push ek
        p := pushUleb p fidxs.size
        for fidx in fidxs do p := pushUleb p fidx
      | .activeExprs offExpr exprs =>
        p := pushUleb p 4
        p := encodeInstrs p offExpr
        p := pushUleb p exprs.size
        for e in exprs do p := encodeInstrs p e
      | .passiveExprs rt exprs =>
        p := pushUleb p 5
        p := pushValType p rt
        p := pushUleb p exprs.size
        for e in exprs do p := encodeInstrs p e
      | .activeTableExprs tidx offExpr rt exprs =>
        p := pushUleb p 6
        p := pushUleb p tidx
        p := encodeInstrs p offExpr
        p := pushValType p rt
        p := pushUleb p exprs.size
        for e in exprs do p := encodeInstrs p e
      | .declarativeExprs rt exprs =>
        p := pushUleb p 7
        p := pushValType p rt
        p := pushUleb p exprs.size
        for e in exprs do p := encodeInstrs p e
    out := out ++ encodeSection .elem p

  -- 12. DataCount section (spec requires DataCount between Elem and Code whenever present or passive segments exist!)
  let hasPassive := m.datas.any DataSegment.isPassive
  if m.dataCount.isSome || hasPassive then
    out := out ++ encodeSection .dataCount (pushUleb ByteArray.empty m.datas.size)

  -- 10. Code section
  if !m.codes.isEmpty then
    let mut p := pushUleb ByteArray.empty m.codes.size
    for body in m.codes do
      let mut bp := pushUleb ByteArray.empty body.locals.size
      for loc in body.locals do
        bp := pushUleb bp loc.count
        bp := pushValType bp loc.valType
      bp := encodeInstrs bp body.instrs
      p := pushUleb p bp.size
      p := p ++ bp
    out := out ++ encodeSection .code p

  -- 11. Data section
  if !m.datas.isEmpty then
    let mut p := pushUleb ByteArray.empty m.datas.size
    for seg in m.datas do
      p := pushUleb p seg.flags
      if (seg.flags &&& 0x01) == 0 then
        if (seg.flags &&& 0x02) != 0 then
          p := pushUleb p seg.memIdx
        p := encodeInstrs p (seg.offsetExpr.getD #[.i32Const 0, .simple 0x0b])
      p := pushUleb p seg.data.size
      p := p ++ seg.data
    out := out ++ encodeSection .data p

  -- 0. Remaining custom sections (excluding dylink/dylink.0 already emitted first)
  for cs in m.customSections do
    if cs.name != "dylink" && cs.name != "dylink.0" then
      out := out ++ encodeCustomSection cs.name cs.payload

  return out

/-- Pure-byte Wasm custom-section stripper (preserves all non-matching sections without decoding bodies). -/
def stripCustomSectionsRaw (bytes : ByteArray) (shouldStrip : String → Bool) : Except String ByteArray := Id.run do
  if bytes.size < wasmHeaderSize then
    return .error "file too short to be a WebAssembly module"
  let mut out := bytes.extract 0 wasmHeaderSize
  let mut pos := wasmHeaderSize
  while h : pos < bytes.size do
    let secStart := pos
    let secId := bytes[pos]'h
    pos := pos + 1
    match Encoding.decodeUleb bytes pos with
    | none => return .error s!"invalid section size uleb at {pos}"
    | some (secSize, payloadStart) =>
      let secEnd := payloadStart + secSize
      if secEnd > bytes.size then
        return .error s!"section overflows EOF at {payloadStart}"
      let mut dropSec := false
      if secId == 0 then
        match Encoding.decodeUleb bytes payloadStart with
        | some (nameLen, nameStart) =>
          if nameStart + nameLen <= secEnd then
            let name := String.fromUTF8Lossy (bytes.extract nameStart (nameStart + nameLen))
            if shouldStrip name then
              dropSec := true
        | none => pure ()
      if !dropSec then
        out := out ++ bytes.extract secStart secEnd
      pos := secEnd
  return .ok out

/-- Append a custom section (removing any prior custom section with the same name first). -/
def replaceOrAppendCustomSectionRaw (bytes : ByteArray) (name : String) (payload : ByteArray) : Except String ByteArray := do
  let stripped ← stripCustomSectionsRaw bytes (· == name)
  return stripped ++ encodeCustomSection name payload

/-- Strip debug sections (`linking`, `sourceMappingURL`, `.debug_*`, `reloc..debug_*`) — fixes upstream Python `str(bytes)` bug! -/
def stripDebugSectionsRaw (bytes : ByteArray) : Except String ByteArray :=
  stripCustomSectionsRaw bytes fun name =>
    name == "linking" || name == "sourceMappingURL" ||
    name.startsWith ".debug_" || name.startsWith "reloc..debug_"

/-- Rewrite import module names directly on a `WasmModule` (pure Lean replacement for `wasm-dis`/`wasm-as` in `WASM_ESM_INTEGRATION`). -/
def rewriteImportModules (m : WasmModule) (mapping : String → String) : WasmModule :=
  { m with imports := m.imports.map fun imp => { imp with module := mapping imp.module } }

end LeanEmscripten.Wasm
