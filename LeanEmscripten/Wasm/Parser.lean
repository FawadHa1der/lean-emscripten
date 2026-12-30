import LeanEmscripten.Encoding.Leb128
import LeanEmscripten.Wasm.Types

namespace LeanEmscripten.Wasm

/-- Cursor over a `ByteArray` for binary WebAssembly decoding. -/
structure BinReader where
  bytes : ByteArray
  pos   : Nat := 0
  limit : Nat := bytes.size

def BinReader.ofBytes (ba : ByteArray) : BinReader :=
  { bytes := ba, pos := 0, limit := ba.size }

def BinReader.slice (ba : ByteArray) (start stop : Nat) : BinReader :=
  { bytes := ba, pos := start, limit := min stop ba.size }

abbrev DecodeM := StateT BinReader (Except String)

private def getPos : DecodeM Nat := return (← get).pos
private def getLimit : DecodeM Nat := return (← get).limit
private def atEnd : DecodeM Bool := return (← get).pos >= (← get).limit

private def setPos (p : Nat) : DecodeM Unit :=
  modify fun r => { r with pos := p }

def readByte : DecodeM UInt8 := do
  let r ← get
  if h : r.pos < r.limit ∧ r.pos < r.bytes.size then
    set { r with pos := r.pos + 1 }
    return r.bytes[r.pos]
  else
    throw s!"unexpected EOF at offset {r.pos} (limit {r.limit})"

def readBytes (n : Nat) : DecodeM ByteArray := do
  let r ← get
  if r.pos + n <= r.limit && r.pos + n <= r.bytes.size then
    let slice := r.bytes.extract r.pos (r.pos + n)
    set { r with pos := r.pos + n }
    return slice
  else
    throw s!"unexpected EOF reading {n} bytes at offset {r.pos}"

def readUleb : DecodeM Nat := do
  let r ← get
  match Encoding.decodeUleb r.bytes r.pos with
  | some (v, nxt) =>
    if nxt <= r.limit then
      set { r with pos := nxt }
      return v
    else
      throw s!"uleb overflows section boundary at {r.pos}"
  | none => throw s!"invalid uleb128 at offset {r.pos}"

def readSleb : DecodeM Int := do
  let r ← get
  match Encoding.decodeSleb r.bytes r.pos with
  | some (v, nxt) =>
    if nxt <= r.limit then
      set { r with pos := nxt }
      return v
    else
      throw s!"sleb overflows section boundary at {r.pos}"
  | none => throw s!"invalid sleb128 at offset {r.pos}"

def readLE32 : DecodeM UInt32 := do
  let bs ← readBytes 4
  return bs[0]!.toUInt32 ||| (bs[1]!.toUInt32 <<< 8) ||| (bs[2]!.toUInt32 <<< 16) ||| (bs[3]!.toUInt32 <<< 24)

def readLE64 : DecodeM UInt64 := do
  let lo ← readLE32
  let hi ← readLE32
  return lo.toUInt64 ||| (hi.toUInt64 <<< 32)

def readString : DecodeM String := do
  let len ← readUleb
  let bs ← readBytes len
  return String.fromUTF8Lossy bs

def readValType : DecodeM ValType := do
  let b ← readByte
  if b == 0x63 then
    let ht ← readSleb
    return .ref true ht
  else if b == 0x64 then
    let ht ← readSleb
    return .ref false ht
  else
    return ValType.fromByte b

def readStorageType : DecodeM StorageType := do
  let r ← get
  if r.pos >= r.limit then throw s!"EOF reading storagetype at {r.pos}"
  let b := r.bytes[r.pos]!
  if b == 0x78 then
    let _ ← readByte
    return .i8
  else if b == 0x77 then
    let _ ← readByte
    return .i16
  else
    return .val (← readValType)

def readFieldType : DecodeM FieldType := do
  let st ← readStorageType
  let mutB ← readByte
  return { storage := st, mutable := (mutB != 0) }

def readCompositeType (form : UInt8) : DecodeM CompositeType := do
  match form with
  | 0x60 =>
    let nParams ← readUleb
    let mut params : Array ValType := Array.mkEmpty nParams
    for _ in [:nParams] do params := params.push (← readValType)
    let nRes ← readUleb
    let mut results : Array ValType := Array.mkEmpty nRes
    for _ in [:nRes] do results := results.push (← readValType)
    return .func { params := params, results := results }
  | 0x5f =>
    let nFields ← readUleb
    let mut fields : Array FieldType := Array.mkEmpty nFields
    for _ in [:nFields] do fields := fields.push (← readFieldType)
    return .«struct» fields
  | 0x5e =>
    return .«array» (← readFieldType)
  | _ =>
    throw s!"unsupported type form 0x{Nat.toDigits 16 form.toNat |> String.ofList}"

def readSubType : DecodeM SubType := do
  let form ← readByte
  if form == 0x50 || form == 0x4f then
    let nSup ← readUleb
    let mut supers : Array Nat := Array.mkEmpty nSup
    for _ in [:nSup] do supers := supers.push (← readUleb)
    let compForm ← readByte
    let comp ← readCompositeType compForm
    return { isFinal := (form == 0x4f), explicitSub := true, supers := supers, comp := comp }
  else
    let comp ← readCompositeType form
    return { isFinal := true, explicitSub := false, supers := #[], comp := comp }

def readLimits : DecodeM Limits := do
  let flags ← readByte
  let initial ← readUleb
  let maximum ←
    if (flags &&& limitsHasMax) != 0 then
      some <$> readUleb
    else
      pure none
  return { flags := flags, initial := initial, maximum := maximum }

def readBlockType : DecodeM BlockType := do
  let r ← get
  if r.pos >= r.limit then throw s!"EOF reading blocktype at {r.pos}"
  let b := r.bytes[r.pos]!
  if b == 0x40 then
    let _ ← readByte
    return .empty
  else if b == 0x63 || b == 0x64 then
    return .valType (← readValType)
  else if b == 0x7f || b == 0x7e || b == 0x7d || b == 0x7c || b == 0x7b ||
          (b >= 0x69 && b <= 0x74) then
    let _ ← readByte
    return .valType (ValType.fromByte b)
  else
    let idx ← readSleb
    return .typeIdx idx.toNat

def readMemArg : DecodeM MemArg := do
  let alignRaw ← readUleb
  if (alignRaw &&& 0x40) != 0 then
    let memIdx ← readUleb
    let offset ← readUleb
    return { align := alignRaw &&& 0x3f, offset := offset, memIdx := some memIdx }
  else
    let offset ← readUleb
    return { align := alignRaw, offset := offset, memIdx := none }

/-- Decode a single Wasm instruction (handling all prefixes `0xfb`, `0xfc`, `0xfd`, `0xfe`). -/
def readInstr : DecodeM Instr := do
  let op ← readByte
  match op with
  -- Control instructions with immediates
  | 0x02 => return .block (← readBlockType)
  | 0x03 => return .loop (← readBlockType)
  | 0x04 => return .«if» (← readBlockType)
  | 0x06 => return .tryLegacy (← readBlockType)
  | 0x07 => return .catchLegacy (← readUleb)
  | 0x08 => return .throw (← readUleb)
  | 0x09 => return .rethrow (← readUleb)
  | 0x0c => return .br (← readUleb)
  | 0x0d => return .brIf (← readUleb)
  | 0x0e =>
    let cnt ← readUleb
    let mut targets : Array Nat := Array.mkEmpty cnt
    for _ in [:cnt] do
      targets := targets.push (← readUleb)
    let defTgt ← readUleb
    return .brTable targets defTgt
  | 0x10 => return .call (← readUleb)
  | 0x11 =>
    let tidx ← readUleb
    let tbl ← readUleb
    return .callIndirect tidx tbl
  | 0x12 => return .returnCall (← readUleb)
  | 0x13 =>
    let tidx ← readUleb
    let tbl ← readUleb
    return .returnCallIndirect tidx tbl
  | 0x14 => return .callRef (← readUleb)
  | 0x15 => return .returnCallRef (← readUleb)
  | 0x18 => return .delegate (← readUleb)
  | 0x1f =>
    let bt ← readBlockType
    let cnt ← readUleb
    let mut catches : Array TryTableCatch := Array.mkEmpty cnt
    for _ in [:cnt] do
      let kind ← readByte
      match kind with
      | 0x00 => catches := catches.push (.catch (← readUleb) (← readUleb))
      | 0x01 => catches := catches.push (.catchRef (← readUleb) (← readUleb))
      | 0x02 => catches := catches.push (.catchAll (← readUleb))
      | 0x03 => catches := catches.push (.catchAllRef (← readUleb))
      | _ => throw s!"unknown try_table catch kind 0x{Nat.toDigits 16 kind.toNat |> String.ofList}"
    return .tryTable bt catches
  -- Parametric typed select
  | 0x1c =>
    let cnt ← readUleb
    let mut ts : Array ValType := Array.mkEmpty cnt
    for _ in [:cnt] do
      ts := ts.push (← readValType)
    return .selectT ts
  -- Variables & tables
  | 0x20 => return .localGet (← readUleb)
  | 0x21 => return .localSet (← readUleb)
  | 0x22 => return .localTee (← readUleb)
  | 0x23 => return .globalGet (← readUleb)
  | 0x24 => return .globalSet (← readUleb)
  | 0x25 => return .tableGet (← readUleb)
  | 0x26 => return .tableSet (← readUleb)
  -- Memory loads & stores (0x28..0x3e)
  | 0x28 | 0x29 | 0x2a | 0x2b | 0x2c | 0x2d | 0x2e | 0x2f
  | 0x30 | 0x31 | 0x32 | 0x33 | 0x34 | 0x35 | 0x36 | 0x37
  | 0x38 | 0x39 | 0x3a | 0x3b | 0x3c | 0x3d | 0x3e =>
    return .memOp op (← readMemArg)
  | 0x3f => return .memorySize (← readUleb)
  | 0x40 => return .memoryGrow (← readUleb)
  -- Constants
  | 0x41 => return .i32Const (← readSleb)
  | 0x42 => return .i64Const (← readSleb)
  | 0x43 => return .f32Const (← readLE32)
  | 0x44 => return .f64Const (← readLE64)
  -- Reference ops
  | 0xd0 => return .refNull (← readSleb)
  | 0xd2 => return .refFunc (← readUleb)
  | 0xd5 => return .brOnNull (← readUleb)
  | 0xd6 => return .brOnNonNull (← readUleb)
  -- 0xfb WasmGC prefix
  | 0xfb =>
    let sub ← readUleb
    match sub with
    | 0 | 1 | 6 | 7 | 11 | 12 | 13 | 14 | 16 =>
      return .gcTypeImm sub (← readUleb)
    | 2 | 3 | 4 | 5 | 8 | 17 =>
      let t ← readUleb
      let f ← readUleb
      return .gcTypeFieldImm sub t f
    | 9 | 10 | 18 | 19 =>
      let t ← readUleb
      let s ← readUleb
      return .gcTypeSegImm sub t s
    | 15 | 26 | 27 | 28 | 29 | 30 =>
      return .gcNoImm sub
    | 20 | 21 | 22 | 23 =>
      return .gcHeapTypeImm sub (← readSleb)
    | 24 | 25 =>
      let flags ← readByte
      let lbl ← readUleb
      let ht1 ← readSleb
      let ht2 ← readSleb
      return .gcBrOnCast sub flags lbl ht1 ht2
    | _ => throw s!"unknown 0xfb WasmGC subopcode {sub}"
  -- 0xfc misc / saturating trunc / bulk memory / table ops
  | 0xfc =>
    let sub ← readUleb
    match sub with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => return .fcNoImm sub
    | 8  => return .memoryInit (← readUleb) (← readUleb)
    | 9  => return .dataDrop (← readUleb)
    | 10 => return .memoryCopy (← readUleb) (← readUleb)
    | 11 => return .memoryFill (← readUleb)
    | 12 => return .tableInit (← readUleb) (← readUleb)
    | 13 => return .elemDrop (← readUleb)
    | 14 => return .tableCopy (← readUleb) (← readUleb)
    | 15 => return .tableGrow (← readUleb)
    | 16 => return .tableSize (← readUleb)
    | 17 => return .tableFill (← readUleb)
    | _  => throw s!"unknown 0xfc subopcode {sub}"
  -- 0xfd SIMD128 & Relaxed SIMD prefix
  | 0xfd =>
    let sub ← readUleb
    if sub <= 11 || sub == 92 || sub == 93 then
      return .simdMem sub (← readMemArg)
    else if sub == 12 || sub == 13 then
      return .simdBytes16 sub (← readBytes 16)
    else if sub >= 21 && sub <= 34 then
      return .simdLane sub (← readByte)
    else if sub >= 84 && sub <= 91 then
      let ma ← readMemArg
      let lane ← readByte
      return .simdMemLane sub ma lane
    else
      return .simdNoImm sub
  -- 0xfe Threads/Atomics prefix
  | 0xfe =>
    let sub ← readUleb
    if sub == 0x03 then
      let _ ← readByte  -- reserved 0x00 byte
      return .atomicFence
    else
      return .atomicMem sub (← readMemArg)
  -- All other single-byte instructions (0-immediate: unreachable, nop, else, end, return, drop, select, catch_all, throw_ref, numeric 0x45..0xc4, ref.is_null 0xd1, ref.eq 0xd3, ref.as_non_null 0xd4)
  | _ => return .simple op

/-- Read instructions until the closing `0x0b` (`end`) at depth 0 (includes the final `end`). -/
private def readExpr : DecodeM (Array Instr) := do
  let mut instrs : Array Instr := #[]
  let mut depth : Nat := 0
  while !(← atEnd) do
    let ins ← readInstr
    instrs := instrs.push ins
    match ins with
    | .block _ | .loop _ | .«if» _ | .tryLegacy _ | .tryTable _ _ =>
      depth := depth + 1
    | .delegate _ =>
      if depth > 0 then depth := depth - 1
    | .simple 0x0b =>
      if depth == 0 then
        return instrs
      else
        depth := depth - 1
    | _ => pure ()
  return instrs

/-- Read a function body (locals + instructions) bounded to `[bodyStart, bodyEnd)`. -/
private def readFuncBody (bodyStart bodySize : Nat) : DecodeM FuncBody := do
  let saved ← get
  set { saved with pos := bodyStart, limit := bodyStart + bodySize }
  let numLocalDecls ← readUleb
  let mut locals : Array LocalDecl := Array.mkEmpty numLocalDecls
  for _ in [:numLocalDecls] do
    let cnt ← readUleb
    let vt ← readValType
    locals := locals.push { count := cnt, valType := vt }
  let instrs ← readExpr
  set { saved with pos := bodyStart + bodySize }
  return {
    locals := locals
    instrs := instrs
    rawOffset := bodyStart
    rawSize := bodySize
  }

/-- Decode a complete binary `.wasm` module into `WasmModule`. -/
def parseModule (bytes : ByteArray) : Except String WasmModule :=
  let action : DecodeM WasmModule := do
    if bytes.size < wasmHeaderSize then
      throw "file too short to be a WebAssembly module"
    let magic ← readBytes 4
    let ver ← readBytes 4
    if magic != wasmMagic || ver != wasmVersion then
      throw "invalid WebAssembly magic or version header"

    let mut m : WasmModule := {}
    while !(← atEnd) do
      let secIdByte ← readByte
      let secType ← match SecType.fromByte? secIdByte with
        | some st => pure st
        | none => throw s!"unknown Wasm section id {secIdByte.toNat}"
      let secSize ← readUleb
      let secStart ← getPos
      let secEnd := secStart + secSize
      if secEnd > bytes.size then
        throw s!"section {repr secType} overflows EOF (end={secEnd}, size={bytes.size})"

      let savedLimit ← getLimit
      modify fun r => { r with limit := secEnd }

      match secType with
      | .custom =>
        let name ← readString
        let payloadStart ← getPos
        let payload := bytes.extract payloadStart secEnd
        m := {
          m with
          customSections := m.customSections.push {
            name := name
            payload := payload
            rawOffset := secStart
            rawSize := secSize
          }
          sectionIndex := m.sectionIndex.push {
            secType := .custom, offset := secStart, size := secSize, name := name
          }
        }
      | .type =>
        let cnt ← readUleb
        let mut types : Array FuncType := Array.mkEmpty cnt
        let mut gcGroups : Array RecGroup := Array.mkEmpty cnt
        let mut hasGcType := false
        for _ in [:cnt] do
          let r ← get
          if r.pos >= r.limit then throw s!"EOF reading type section at {r.pos}"
          let b := r.bytes[r.pos]!
          if b == 0x4e then
            let _ ← readByte
            hasGcType := true
            let nSub ← readUleb
            let mut subs : Array SubType := Array.mkEmpty nSub
            for _ in [:nSub] do
              let st ← readSubType
              subs := subs.push st
              match st.comp with
              | .func ft => types := types.push ft
              | _ => types := types.push { params := #[], results := #[] }
            gcGroups := gcGroups.push { explicitRec := true, subtypes := subs }
          else
            let st ← readSubType
            if st.explicitSub then hasGcType := true
            match st.comp with
            | .func ft => types := types.push ft
            | _ =>
              hasGcType := true
              types := types.push { params := #[], results := #[] }
            gcGroups := gcGroups.push { explicitRec := false, subtypes := #[st] }
        m := {
          m with
          types := types
          gcTypeGroups := if hasGcType then gcGroups else #[]
          sectionIndex := m.sectionIndex.push { secType := .type, offset := secStart, size := secSize }
        }
      | .«import» =>
        let cnt ← readUleb
        let mut imports : Array Import := Array.mkEmpty cnt
        for _ in [:cnt] do
          let modName ← readString
          let fieldName ← readString
          let kindByte ← readByte
          let desc ← match ExternKind.fromByte? kindByte with
            | some .func => pure (.func (← readUleb))
            | some .table =>
              let et ← readValType
              let lim ← readLimits
              pure (.table { elemType := et, limits := lim })
            | some .memory => pure (.memory (← readLimits))
            | some .global =>
              let vt ← readValType
              let mutB ← readByte
              pure (.global vt (mutB != 0))
            | some .tag =>
              let attr ← readByte
              let tidx ← readUleb
              pure (.tag { attr := attr, typeIdx := tidx })
            | none => throw s!"unknown import kind {kindByte.toNat}"
          imports := imports.push { module := modName, field := fieldName, desc := desc }
        m := {
          m with
          imports := imports
          sectionIndex := m.sectionIndex.push { secType := .«import», offset := secStart, size := secSize }
        }
      | .function =>
        let cnt ← readUleb
        let mut fts : Array Nat := Array.mkEmpty cnt
        for _ in [:cnt] do
          fts := fts.push (← readUleb)
        m := {
          m with
          funcTypes := fts
          sectionIndex := m.sectionIndex.push { secType := .function, offset := secStart, size := secSize }
        }
      | .table =>
        let cnt ← readUleb
        let mut tbls : Array TableType := Array.mkEmpty cnt
        let mut initExprs : Array (Option (Array Instr)) := Array.mkEmpty cnt
        let mut hasInitExpr := false
        for _ in [:cnt] do
          let r ← get
          if r.pos >= r.limit then throw s!"EOF reading table entry at {r.pos}"
          match r.bytes[r.pos]? with
          | some 0x40 =>
            -- Wasm 3.0 table with initializer expression: `0x40 0x00 <reftype> <limits> <expr>` (#36)
            let _ ← readByte
            let zero ← readByte
            if zero != 0x00 then
              throw s!"expected 0x00 after 0x40 table prefix, got 0x{Nat.toDigits 16 zero.toNat |> String.ofList}"
            let et ← readValType
            let lim ← readLimits
            let expr ← readExpr
            tbls := tbls.push { elemType := et, limits := lim }
            initExprs := initExprs.push (some expr)
            hasInitExpr := true
          | some _ =>
            let et ← readValType
            let lim ← readLimits
            tbls := tbls.push { elemType := et, limits := lim }
            initExprs := initExprs.push none
          | none => throw s!"EOF reading table entry at {r.pos}"
        m := {
          m with
          tables := tbls
          tableInitExprs := if hasInitExpr then initExprs else #[]
          sectionIndex := m.sectionIndex.push { secType := .table, offset := secStart, size := secSize }
        }
      | .memory =>
        let cnt ← readUleb
        let mut mems : Array Limits := Array.mkEmpty cnt
        for _ in [:cnt] do
          mems := mems.push (← readLimits)
        m := {
          m with
          memories := mems
          sectionIndex := m.sectionIndex.push { secType := .memory, offset := secStart, size := secSize }
        }
      | .tag =>
        let cnt ← readUleb
        let mut tags : Array TagType := Array.mkEmpty cnt
        for _ in [:cnt] do
          let attr ← readByte
          let tidx ← readUleb
          tags := tags.push { attr := attr, typeIdx := tidx }
        m := {
          m with
          tags := tags
          sectionIndex := m.sectionIndex.push { secType := .tag, offset := secStart, size := secSize }
        }
      | .global =>
        let cnt ← readUleb
        let mut globs : Array GlobalDef := Array.mkEmpty cnt
        for _ in [:cnt] do
          let vt ← readValType
          let mutB ← readByte
          let init ← readExpr
          globs := globs.push { valType := vt, mutable := (mutB != 0), init := init }
        m := {
          m with
          globals := globs
          sectionIndex := m.sectionIndex.push { secType := .global, offset := secStart, size := secSize }
        }
      | .«export» =>
        let cnt ← readUleb
        let mut exps : Array Export := Array.mkEmpty cnt
        for _ in [:cnt] do
          let name ← readString
          let kindByte ← readByte
          let kind ← match ExternKind.fromByte? kindByte with
            | some k => pure k
            | none => throw s!"unknown export kind {kindByte.toNat}"
          let idx ← readUleb
          exps := exps.push { name := name, kind := kind, index := idx }
        m := {
          m with
          exports := exps
          sectionIndex := m.sectionIndex.push { secType := .«export», offset := secStart, size := secSize }
        }
      | .start =>
        let idx ← readUleb
        m := {
          m with
          start := some idx
          sectionIndex := m.sectionIndex.push { secType := .start, offset := secStart, size := secSize }
        }
      | .elem =>
        let cnt ← readUleb
        let mut elems : Array ElemSegment := Array.mkEmpty cnt
        for _ in [:cnt] do
          let flags ← readUleb
          match flags with
          | 0 =>
            let offExpr ← readExpr
            let nFuncs ← readUleb
            let mut fidxs : Array Nat := Array.mkEmpty nFuncs
            for _ in [:nFuncs] do fidxs := fidxs.push (← readUleb)
            elems := elems.push (.activeFuncs offExpr fidxs)
          | 1 =>
            let ek ← readByte
            let nFuncs ← readUleb
            let mut fidxs : Array Nat := Array.mkEmpty nFuncs
            for _ in [:nFuncs] do fidxs := fidxs.push (← readUleb)
            elems := elems.push (.passiveFuncs ek fidxs)
          | 2 =>
            let tidx ← readUleb
            let offExpr ← readExpr
            let ek ← readByte
            let nFuncs ← readUleb
            let mut fidxs : Array Nat := Array.mkEmpty nFuncs
            for _ in [:nFuncs] do fidxs := fidxs.push (← readUleb)
            elems := elems.push (.activeTableFuncs tidx offExpr ek fidxs)
          | 3 =>
            let ek ← readByte
            let nFuncs ← readUleb
            let mut fidxs : Array Nat := Array.mkEmpty nFuncs
            for _ in [:nFuncs] do fidxs := fidxs.push (← readUleb)
            elems := elems.push (.declarativeFuncs ek fidxs)
          | 4 =>
            let offExpr ← readExpr
            let nExprs ← readUleb
            let mut exprs : Array (Array Instr) := Array.mkEmpty nExprs
            for _ in [:nExprs] do exprs := exprs.push (← readExpr)
            elems := elems.push (.activeExprs offExpr exprs)
          | 5 =>
            let rt ← readValType
            let nExprs ← readUleb
            let mut exprs : Array (Array Instr) := Array.mkEmpty nExprs
            for _ in [:nExprs] do exprs := exprs.push (← readExpr)
            elems := elems.push (.passiveExprs rt exprs)
          | 6 =>
            let tidx ← readUleb
            let offExpr ← readExpr
            let rt ← readValType
            let nExprs ← readUleb
            let mut exprs : Array (Array Instr) := Array.mkEmpty nExprs
            for _ in [:nExprs] do exprs := exprs.push (← readExpr)
            elems := elems.push (.activeTableExprs tidx offExpr rt exprs)
          | 7 =>
            let rt ← readValType
            let nExprs ← readUleb
            let mut exprs : Array (Array Instr) := Array.mkEmpty nExprs
            for _ in [:nExprs] do exprs := exprs.push (← readExpr)
            elems := elems.push (.declarativeExprs rt exprs)
          | other =>
            throw s!"unsupported elem segment flags {other}"
        m := {
          m with
          elements := elems
          sectionIndex := m.sectionIndex.push { secType := .elem, offset := secStart, size := secSize }
        }
      | .dataCount =>
        let dc ← readUleb
        m := {
          m with
          dataCount := some dc
          sectionIndex := m.sectionIndex.push { secType := .dataCount, offset := secStart, size := secSize }
        }
      | .code =>
        let cnt ← readUleb
        let mut bodies : Array FuncBody := Array.mkEmpty cnt
        for _ in [:cnt] do
          let bodySize ← readUleb
          let bodyStart ← getPos
          let body ← readFuncBody bodyStart bodySize
          bodies := bodies.push body
        m := {
          m with
          codes := bodies
          sectionIndex := m.sectionIndex.push { secType := .code, offset := secStart, size := secSize }
        }
      | .data =>
        let cnt ← readUleb
        let mut segs : Array DataSegment := Array.mkEmpty cnt
        for _ in [:cnt] do
          let flags ← readUleb
          let (memIdx, offExpr) ←
            if (flags &&& 0x01) != 0 then
              pure (0, none)
            else if (flags &&& 0x02) != 0 then
              let midx ← readUleb
              let expr ← readExpr
              pure (midx, some expr)
            else
              let expr ← readExpr
              pure (0, some expr)
          let dSize ← readUleb
          let dOff ← getPos
          let dBytes ← readBytes dSize
          segs := segs.push {
            flags := flags
            memIdx := memIdx
            offsetExpr := offExpr
            data := dBytes
            rawOffset := dOff
          }
        m := {
          m with
          datas := segs
          sectionIndex := m.sectionIndex.push { secType := .data, offset := secStart, size := secSize }
        }

      modify fun r => { r with pos := secEnd, limit := savedLimit }

    return m
  match action.run (BinReader.ofBytes bytes) with
  | .ok (m, _) => .ok m
  | .error e => .error e

def parseModuleFile (path : System.FilePath) : IO WasmModule := do
  let bytes ← IO.FS.readBinFile path
  match parseModule bytes with
  | .ok m => return m
  | .error e => throw (IO.userError s!"Invalid Wasm module '{path}': {e}")

/-- Parse `dylink` or `dylink.0` custom section from a `WasmModule`. -/
def parseDylinkSection (m : WasmModule) : Except String (Option DylinkInfo) := do
  let some cs := m.customSections[0]? | return none
  if cs.name != "dylink" && cs.name != "dylink.0" then
    return none
  let action : DecodeM DylinkInfo := do
    if cs.name == "dylink" then
      let memSize ← readUleb
      let memAlign ← readUleb
      let tableSize ← readUleb
      let tableAlign ← readUleb
      let mut needed : Array String := #[]
      if !(← atEnd) then
        let cnt ← readUleb
        for _ in [:cnt] do
          needed := needed.push (← readString)
      return {
        memSize := memSize, memAlign := memAlign
        tableSize := tableSize, tableAlign := tableAlign
        needed := needed
      }
    else
      let mut info : DylinkInfo := {}
      while !(← atEnd) do
        let subType ← readUleb
        let subSize ← readUleb
        let subEnd := (← getPos) + subSize
        match subType with
        | 1 => -- MEM_INFO
          info := {
            info with
            memSize := ← readUleb
            memAlign := ← readUleb
            tableSize := ← readUleb
            tableAlign := ← readUleb
          }
        | 2 => -- NEEDED
          let cnt ← readUleb
          let mut needed := info.needed
          for _ in [:cnt] do
            needed := needed.push (← readString)
          info := { info with needed := needed }
        | 3 => -- EXPORT_INFO
          let cnt ← readUleb
          let mut expInfo := info.exportInfo
          for _ in [:cnt] do
            let sym ← readString
            let flags ← readUleb
            expInfo := expInfo.insert sym flags
          info := { info with exportInfo := expInfo }
        | 4 => -- IMPORT_INFO
          let cnt ← readUleb
          let mut impInfo := info.importInfo
          for _ in [:cnt] do
            let modName ← readString
            let field ← readString
            let flags ← readUleb
            let inner := (impInfo.getD modName {}).insert field flags
            impInfo := impInfo.insert modName inner
          info := { info with importInfo := impInfo }
        | 5 => -- RUNTIME_PATH
          let cnt ← readUleb
          let mut rps := info.runtimePaths
          for _ in [:cnt] do
            rps := rps.push (← readString)
          info := { info with runtimePaths := rps }
        | 6 => -- TARGET_ARCH
          info := { info with arch := ← readString }
        | _ => pure ()
        setPos subEnd
      return info
  match action.run (BinReader.ofBytes cs.payload) with
  | .ok (info, _) => .ok (some info)
  | .error e => .error e

/-- Check whether a parsed module is a WebAssembly dynamic library (first section is `dylink`/`dylink.0`). -/
def WasmModule.isDylib (m : WasmModule) : Bool :=
  match m.sectionIndex[0]? with
  | some s => s.secType == .custom && (s.name == "dylink" || s.name == "dylink.0")
  | none => false

/-- Return weak imported symbol names from `dylink.0` import_info. -/
def getWeakImports (m : WasmModule) : Array String :=
  match parseDylinkSection m with
  | .ok (some dy) => Id.run do
    let mut out : Array String := #[]
    for (_, fields) in dy.importInfo.toList do
      for (field, flags) in fields.toList do
        if (flags &&& symbolBindingMask) == symbolBindingWeak then
          out := out.push field
    return out
  | _ => #[]

/-- Parse the `target_features` custom section (`feature -> prefix`). -/
def parseTargetFeatures (m : WasmModule) : Array (String × TargetFeaturePrefix) :=
  match m.getCustomSection? "target_features" with
  | none => #[]
  | some cs =>
    let action : DecodeM (Array (String × TargetFeaturePrefix)) := do
      let cnt ← readUleb
      let mut out : Array (String × TargetFeaturePrefix) := Array.mkEmpty cnt
      for _ in [:cnt] do
        let p ← readByte
        let name ← readString
        let pref := if p == 0x2b then TargetFeaturePrefix.used else TargetFeaturePrefix.disallowed
        out := out.push (name, pref)
      return out
    match action.run (BinReader.ofBytes cs.payload) with
    | .ok (res, _) => res
    | .error _ => #[]

/-- Parse the `sourceMappingURL` custom section string if present. -/
def parseSourceMappingURL (m : WasmModule) : Option String :=
  match m.getCustomSection? "sourceMappingURL" with
  | none => none
  | some cs =>
    match (readString.run (BinReader.ofBytes cs.payload)) with
    | .ok (s, _) => some s
    | .error _ => none

/-- Parse the `name` custom section (module name, function names, global names, data names). -/
def parseNameSection (m : WasmModule) : NameSection :=
  match m.getCustomSection? "name" with
  | none => {}
  | some cs =>
    let action : DecodeM NameSection := do
      let mut ns : NameSection := {}
      while !(← atEnd) do
        let subId ← readByte
        let subSize ← readUleb
        let subEnd := (← getPos) + subSize
        let savedLimit ← getLimit
        modify fun r => { r with limit := subEnd }
        match subId with
        | 0 => -- MODULE
          ns := { ns with moduleName := some (← readString) }
        | 1 => -- FUNCTION
          let cnt ← readUleb
          let mut fnMap := ns.funcNames
          for _ in [:cnt] do
            let idx ← readUleb
            let name ← readString
            fnMap := fnMap.insert idx name
          ns := { ns with funcNames := fnMap }
        | 7 => -- GLOBAL
          let cnt ← readUleb
          let mut gMap := ns.globalNames
          for _ in [:cnt] do
            let idx ← readUleb
            let name ← readString
            gMap := gMap.insert idx name
          ns := { ns with globalNames := gMap }
        | 9 => -- DATASEGMENT
          let cnt ← readUleb
          let mut dMap := ns.dataNames
          for _ in [:cnt] do
            let idx ← readUleb
            let name ← readString
            dMap := dMap.insert idx name
          ns := { ns with dataNames := dMap }
        | _ => pure ()
        modify fun r => { r with pos := subEnd, limit := savedLimit }
      return ns
    match action.run (BinReader.ofBytes cs.payload) with
    | .ok (ns, _) => ns
    | .error _ => {}

end LeanEmscripten.Wasm
