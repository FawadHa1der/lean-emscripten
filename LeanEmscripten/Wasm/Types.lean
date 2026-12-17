import Std.Data.HashMap

namespace LeanEmscripten.Wasm

def wasmMagic : ByteArray := ByteArray.mk #[0x00, 0x61, 0x73, 0x6d]
def wasmVersion : ByteArray := ByteArray.mk #[0x01, 0x00, 0x00, 0x00]
def wasmHeaderSize : Nat := 8
def wasmPageSize : Nat := 65536

def limitsHasMax  : UInt8 := 0x01
def limitsShared  : UInt8 := 0x02
def limitsIs64    : UInt8 := 0x04

def symbolBindingMask   : Nat := 0x3
def symbolBindingGlobal : Nat := 0x0
def symbolBindingWeak   : Nat := 0x1
def symbolBindingLocal  : Nat := 0x2

/-- WebAssembly binary section IDs (0..13). -/
inductive SecType where
  | custom
  | type
  | «import»
  | function
  | table
  | memory
  | global
  | «export»
  | start
  | elem
  | code
  | data
  | dataCount
  | tag
  deriving BEq, Hashable, Repr, Inhabited

def SecType.toByte : SecType → UInt8
  | .custom    => 0
  | .type      => 1
  | .«import»  => 2
  | .function  => 3
  | .table     => 4
  | .memory    => 5
  | .global    => 6
  | .«export»  => 7
  | .start     => 8
  | .elem      => 9
  | .code      => 10
  | .data      => 11
  | .dataCount => 12
  | .tag       => 13

def SecType.fromByte? : UInt8 → Option SecType
  | 0  => some .custom
  | 1  => some .type
  | 2  => some .«import»
  | 3  => some .function
  | 4  => some .table
  | 5  => some .memory
  | 6  => some .global
  | 7  => some .«export»
  | 8  => some .start
  | 9  => some .elem
  | 10 => some .code
  | 11 => some .data
  | 12 => some .dataCount
  | 13 => some .tag
  | _  => none

/-- WebAssembly value types (including reference, SIMD, exception, and concrete GC ref types). -/
inductive ValType where
  | i32
  | i64
  | f32
  | f64
  | v128
  | funcref
  | externref
  | exnref
  | void
  | ref (nullable : Bool) (heapType : Int)
  | raw (byte : UInt8)
  deriving BEq, Hashable, Repr, Inhabited

def ValType.toByte : ValType → UInt8
  | .i32        => 0x7f
  | .i64        => 0x7e
  | .f32        => 0x7d
  | .f64        => 0x7c
  | .v128       => 0x7b
  | .funcref    => 0x70
  | .externref  => 0x6f
  | .exnref     => 0x69
  | .void       => 0x40
  | .ref true _ => 0x63
  | .ref false _ => 0x64
  | .raw b      => b

def ValType.fromByte (b : UInt8) : ValType :=
  match b with
  | 0x7f => .i32
  | 0x7e => .i64
  | 0x7d => .f32
  | 0x7c => .f64
  | 0x7b => .v128
  | 0x70 => .funcref
  | 0x6f => .externref
  | 0x69 => .exnref
  | 0x40 => .void
  | _    => .raw b

/-- Emscripten signature character for a Wasm value type (`i`, `j`, `f`, `d`, `e`, `v`). -/
def ValType.toSigChar : ValType → Char
  | .i32       => 'i'
  | .i64       => 'j'
  | .f32       => 'f'
  | .f64       => 'd'
  | .externref => 'e'
  | .ref _ _   => 'e'
  | .void      => 'v'
  | _          => 'i'

/-- Extern kind for imports & exports. -/
inductive ExternKind where
  | func
  | table
  | memory
  | global
  | tag
  deriving BEq, Hashable, Repr, Inhabited

def ExternKind.toByte : ExternKind → UInt8
  | .func   => 0
  | .table  => 1
  | .memory => 2
  | .global => 3
  | .tag    => 4

def ExternKind.fromByte? : UInt8 → Option ExternKind
  | 0 => some .func
  | 1 => some .table
  | 2 => some .memory
  | 3 => some .global
  | 4 => some .tag
  | _ => none

/-- Function type signature `(params -> results)`. -/
structure FuncType where
  params  : Array ValType
  results : Array ValType
  deriving BEq, Hashable, Repr, Inhabited

/-- Emscripten signature string `<ret><param0><param1>...` (e.g. `vii`, `jij`). -/
def FuncType.toEmscriptenSig (ft : FuncType) : String :=
  let retChar : Char := match ft.results[0]? with
    | some t => t.toSigChar
    | none   => 'v'
  String.ofList (retChar :: ft.params.toList.map ValType.toSigChar)

/-- WasmGC field storage type (`valType`, packed `i8` 0x78, or packed `i16` 0x77). -/
inductive StorageType where
  | val (t : ValType)
  | i8
  | i16
  deriving BEq, Repr, Inhabited

/-- WasmGC struct/array field type `(storage, mutable)`. -/
structure FieldType where
  storage : StorageType
  mutable : Bool
  deriving BEq, Repr, Inhabited

/-- WasmGC composite type (`0x60` func, `0x5f` struct, `0x5e` array). -/
inductive CompositeType where
  | func   (ft : FuncType)
  | «struct» (fields : Array FieldType)
  | «array»  (field : FieldType)
  deriving BEq, Repr, Inhabited

/-- WasmGC subtype entry (`bare`, `0x50` sub, or `0x4f` sub_final). -/
structure SubType where
  isFinal : Bool := true
  explicitSub : Bool := false
  supers  : Array Nat := #[]
  comp    : CompositeType
  deriving BEq, Repr, Inhabited

/-- WasmGC type section entry (`0x4e` rec group or bare single subtype). -/
structure RecGroup where
  explicitRec : Bool := false
  subtypes    : Array SubType
  deriving BEq, Repr, Inhabited

/-- Memory or Table limits (`flags`, `initial`, optional `maximum`). -/
structure Limits where
  flags   : UInt8
  initial : Nat
  maximum : Option Nat := none
  deriving BEq, Repr, Inhabited

def Limits.is64 (l : Limits) : Bool := (l.flags &&& limitsIs64) != 0
def Limits.isShared (l : Limits) : Bool := (l.flags &&& limitsShared) != 0
def Limits.hasMax (l : Limits) : Bool := (l.flags &&& limitsHasMax) != 0

/-- Table descriptor. -/
structure TableType where
  elemType : ValType
  limits   : Limits
  deriving BEq, Repr, Inhabited

/-- Tag descriptor (for Wasm exception handling). -/
structure TagType where
  attr    : UInt8 := 0
  typeIdx : Nat
  deriving BEq, Repr, Inhabited

/-- Import descriptor payload. -/
inductive ImportDesc where
  | func   (typeIdx : Nat)
  | table  (tt : TableType)
  | memory (lim : Limits)
  | global (valType : ValType) (mutable : Bool)
  | tag    (tt : TagType)
  deriving BEq, Repr, Inhabited

def ImportDesc.kind : ImportDesc → ExternKind
  | .func _     => .func
  | .table _    => .table
  | .memory _   => .memory
  | .global _ _ => .global
  | .tag _      => .tag

structure Import where
  module : String
  field  : String
  desc   : ImportDesc
  deriving BEq, Repr, Inhabited

structure Export where
  name  : String
  kind  : ExternKind
  index : Nat
  deriving BEq, Repr, Inhabited

/-- Block type immediate for `block`, `loop`, `if`, `try`, `try_table`. -/
inductive BlockType where
  | empty
  | valType (t : ValType)
  | typeIdx (idx : Nat)
  deriving BEq, Repr, Inhabited

/-- Memory access immediate `(align, offset, optional memIdx for multi-memory)`. -/
structure MemArg where
  align  : Nat
  offset : Nat
  memIdx : Option Nat := none
  deriving BEq, Repr, Inhabited

/-- Catch clause in `try_table` (exnref EH). -/
inductive TryTableCatch where
  | catch       (tagIdx labelIdx : Nat)
  | catchRef    (tagIdx labelIdx : Nat)
  | catchAll    (labelIdx : Nat)
  | catchAllRef (labelIdx : Nat)
  deriving BEq, Repr, Inhabited

/--
Full structured WebAssembly instruction IR covering 100% of MVP, Sign-Ext,
Bulk-Memory, Non-Trapping FP-to-Int, Reference Types, Typed Function Refs, WasmGC (`0xfb`),
Tail Calls, Legacy & Exnref EH, Threads/Atomics (`0xfe`), SIMD128 & Relaxed SIMD (`0xfd`),
Multi-Memory, and Memory64.
-/
inductive Instr where
  -- Control & EH
  | simple         (opcode : UInt8)                                    -- 0-immediate single-byte op
  | block          (bt : BlockType)
  | loop           (bt : BlockType)
  | «if»           (bt : BlockType)
  | tryLegacy      (bt : BlockType)
  | tryTable       (bt : BlockType) (catches : Array TryTableCatch)
  | br             (labelIdx : Nat)
  | brIf           (labelIdx : Nat)
  | brTable        (targets : Array Nat) (defaultTarget : Nat)
  | call           (funcIdx : Nat)
  | callIndirect   (typeIdx : Nat) (tableIdx : Nat)
  | returnCall     (funcIdx : Nat)
  | returnCallIndirect (typeIdx : Nat) (tableIdx : Nat)
  | callRef        (typeIdx : Nat)                                     -- 0x14 typed func ref
  | returnCallRef  (typeIdx : Nat)                                     -- 0x15 typed func ref
  | catchLegacy    (tagIdx : Nat)
  | throw          (tagIdx : Nat)
  | rethrow        (depth : Nat)
  | delegate       (depth : Nat)
  -- Parametric & Variables & Tables
  | selectT        (types : Array ValType)
  | localGet       (idx : Nat)
  | localSet       (idx : Nat)
  | localTee       (idx : Nat)
  | globalGet      (idx : Nat)
  | globalSet      (idx : Nat)
  | tableGet       (tableIdx : Nat)
  | tableSet       (tableIdx : Nat)
  -- Memory loads/stores & size/grow
  | memOp          (opcode : UInt8) (arg : MemArg)                     -- 0x28..0x3e
  | memorySize     (memIdx : Nat)
  | memoryGrow     (memIdx : Nat)
  -- Constants
  | i32Const       (v : Int)
  | i64Const       (v : Int)
  | f32Const       (bits : UInt32)
  | f64Const       (bits : UInt64)
  -- Reference ops
  | refNull        (heapType : Int)
  | refFunc        (funcIdx : Nat)
  | brOnNull       (labelIdx : Nat)                                    -- 0xd5
  | brOnNonNull    (labelIdx : Nat)                                    -- 0xd6
  -- 0xfb WasmGC prefix
  | gcNoImm        (subop : Nat)                                       -- array.len(15), any/extern(26..27), i31(28..30)
  | gcTypeImm      (subop : Nat) (typeIdx : Nat)                       -- struct.new/default(0,1), array.new/default/get/set/fill(6,7,11..14,16)
  | gcTypeFieldImm (subop : Nat) (typeIdx : Nat) (idx2 : Nat)          -- struct.get/set(2..5), array.new_fixed(8), array.copy(17)
  | gcTypeSegImm   (subop : Nat) (typeIdx : Nat) (segIdx : Nat)        -- array.new_data/elem(9,10), array.init_data/elem(18,19)
  | gcHeapTypeImm  (subop : Nat) (heapType : Int)                      -- ref.test/cast(20..23)
  | gcBrOnCast     (subop : Nat) (flags : UInt8) (labelIdx : Nat) (ht1 ht2 : Int) -- br_on_cast/fail(24,25)
  -- 0xfc misc / bulk memory / table prefix
  | fcNoImm        (subop : Nat)                                       -- 0..7 saturating trunc
  | memoryInit     (dataIdx : Nat) (memIdx : Nat)                      -- 0xfc 8
  | dataDrop       (dataIdx : Nat)                                     -- 0xfc 9
  | memoryCopy     (dstMem : Nat) (srcMem : Nat)                       -- 0xfc 10
  | memoryFill     (memIdx : Nat)                                      -- 0xfc 11
  | tableInit      (elemIdx : Nat) (tableIdx : Nat)                    -- 0xfc 12
  | elemDrop       (elemIdx : Nat)                                     -- 0xfc 13
  | tableCopy      (dstTable : Nat) (srcTable : Nat)                   -- 0xfc 14
  | tableGrow      (tableIdx : Nat)                                    -- 0xfc 15
  | tableSize      (tableIdx : Nat)                                    -- 0xfc 16
  | tableFill      (tableIdx : Nat)                                    -- 0xfc 17
  -- 0xfd SIMD128 & Relaxed SIMD prefix
  | simdNoImm      (subop : Nat)
  | simdMem        (subop : Nat) (arg : MemArg)
  | simdMemLane    (subop : Nat) (arg : MemArg) (lane : UInt8)
  | simdLane       (subop : Nat) (lane : UInt8)
  | simdBytes16    (subop : Nat) (bytes : ByteArray)                   -- v128.const / i8x16.shuffle
  -- 0xfe Threads/Atomics prefix
  | atomicFence                                                        -- 0xfe 0x03 0x00
  | atomicMem      (subop : Nat) (arg : MemArg)
  deriving Inhabited

/-- Defined global variable. -/
structure GlobalDef where
  valType : ValType
  mutable : Bool
  init    : Array Instr
  deriving Inhabited

/-- Local variable declaration run `(count, type)`. -/
structure LocalDecl where
  count   : Nat
  valType : ValType
  deriving BEq, Repr, Inhabited

/-- Defined function body with both raw byte slice info (for source-map/offset lookups) and decoded IR. -/
structure FuncBody where
  locals    : Array LocalDecl
  instrs    : Array Instr
  rawOffset : Nat := 0   -- file offset of body start (after body_size uleb) when parsed
  rawSize   : Nat := 0   -- byte size of body when parsed
  deriving Inhabited

/-- Structured Wasm 3.0 element segment covering ALL 8 binary flag forms (`0..7`, #29). -/
inductive ElemSegment where
  /-- `flags = 0`: active segment for table 0, offset expr, function indices. -/
  | activeFuncs (offsetExpr : Array Instr) (funcIndices : Array Nat)
  /-- `flags = 1`: passive segment, elemkind byte (`0x00`), function indices. -/
  | passiveFuncs (elemKind : UInt8) (funcIndices : Array Nat)
  /-- `flags = 2`: active segment for explicit `tableIdx`, offset expr, elemkind (`0x00`), function indices. -/
  | activeTableFuncs (tableIdx : Nat) (offsetExpr : Array Instr) (elemKind : UInt8) (funcIndices : Array Nat)
  /-- `flags = 3`: declarative segment, elemkind (`0x00`), function indices. -/
  | declarativeFuncs (elemKind : UInt8) (funcIndices : Array Nat)
  /-- `flags = 4`: active segment for table 0, offset expr, element init expressions (`funcref`). -/
  | activeExprs (offsetExpr : Array Instr) (exprs : Array (Array Instr))
  /-- `flags = 5`: passive segment, `refType`, element init expressions. -/
  | passiveExprs (refType : ValType) (exprs : Array (Array Instr))
  /-- `flags = 6`: active segment for explicit `tableIdx`, offset expr, `refType`, element init expressions. -/
  | activeTableExprs (tableIdx : Nat) (offsetExpr : Array Instr) (refType : ValType) (exprs : Array (Array Instr))
  /-- `flags = 7`: declarative segment, `refType`, element init expressions. -/
  | declarativeExprs (refType : ValType) (exprs : Array (Array Instr))
  deriving Inhabited

/-- Remap both instructions (offset + element init exprs) and direct function indices across ALL 8 `ElemSegment` forms (#29). -/
def ElemSegment.mapAll (mapInstr : Instr → Instr) (mapFunc : Nat → Nat) : ElemSegment → ElemSegment
  | .activeFuncs off fidxs =>
    .activeFuncs (off.map mapInstr) (fidxs.map mapFunc)
  | .passiveFuncs ek fidxs =>
    .passiveFuncs ek (fidxs.map mapFunc)
  | .activeTableFuncs tidx off ek fidxs =>
    .activeTableFuncs tidx (off.map mapInstr) ek (fidxs.map mapFunc)
  | .declarativeFuncs ek fidxs =>
    .declarativeFuncs ek (fidxs.map mapFunc)
  | .activeExprs off exprs =>
    .activeExprs (off.map mapInstr) (exprs.map (·.map mapInstr))
  | .passiveExprs rt exprs =>
    .passiveExprs rt (exprs.map (·.map mapInstr))
  | .activeTableExprs tidx off rt exprs =>
    .activeTableExprs tidx (off.map mapInstr) rt (exprs.map (·.map mapInstr))
  | .declarativeExprs rt exprs =>
    .declarativeExprs rt (exprs.map (·.map mapInstr))

/-- Remap function references (`funcIndices` AND `.refFunc`/`.call`/`.returnCall` inside exprs) across ALL 8 `ElemSegment` forms. -/
def ElemSegment.mapFuncs (mapFunc : Nat → Nat) (el : ElemSegment) : ElemSegment :=
  let mapRef : Instr → Instr
    | .refFunc f => .refFunc (mapFunc f)
    | .call f => .call (mapFunc f)
    | .returnCall f => .returnCall (mapFunc f)
    | other => other
  el.mapAll mapRef mapFunc

/-- Remap value types (for `refType` and exprs) across ALL 8 `ElemSegment` forms (#31). -/
def ElemSegment.mapTypes (mapValType : ValType → ValType) (mapInstr : Instr → Instr) : ElemSegment → ElemSegment
  | .activeFuncs off fidxs => .activeFuncs (off.map mapInstr) fidxs
  | .passiveFuncs ek fidxs => .passiveFuncs ek fidxs
  | .activeTableFuncs tidx off ek fidxs => .activeTableFuncs tidx (off.map mapInstr) ek fidxs
  | .declarativeFuncs ek fidxs => .declarativeFuncs ek fidxs
  | .activeExprs off exprs => .activeExprs (off.map mapInstr) (exprs.map (·.map mapInstr))
  | .passiveExprs rt exprs => .passiveExprs (mapValType rt) (exprs.map (·.map mapInstr))
  | .activeTableExprs tidx off rt exprs => .activeTableExprs tidx (off.map mapInstr) (mapValType rt) (exprs.map (·.map mapInstr))
  | .declarativeExprs rt exprs => .declarativeExprs (mapValType rt) (exprs.map (·.map mapInstr))

/-- Collect all function indices referenced directly or via `ref.func` across ALL 8 `ElemSegment` forms. -/
def ElemSegment.collectFuncIndices : ElemSegment → Array Nat
  | .activeFuncs _ fidxs => fidxs
  | .passiveFuncs _ fidxs => fidxs
  | .activeTableFuncs _ _ _ fidxs => fidxs
  | .declarativeFuncs _ fidxs => fidxs
  | .activeExprs _ exprs | .passiveExprs _ exprs | .activeTableExprs _ _ _ exprs | .declarativeExprs _ exprs =>
    exprs.foldl (init := #[]) fun acc expr =>
      expr.foldl (init := acc) fun acc2 ins =>
        match ins with
        | .refFunc f => acc2.push f
        | _ => acc2

/-- Collect all instructions (offset expr + init exprs) across ALL 8 `ElemSegment` forms. -/
def ElemSegment.collectAllInstrs : ElemSegment → Array Instr
  | .activeFuncs off _ => off
  | .passiveFuncs _ _ => #[]
  | .activeTableFuncs _ off _ _ => off
  | .declarativeFuncs _ _ => #[]
  | .activeExprs off exprs => exprs.foldl (init := off) fun acc e => acc ++ e
  | .passiveExprs _ exprs => exprs.foldl (init := #[]) fun acc e => acc ++ e
  | .activeTableExprs _ off _ exprs => exprs.foldl (init := off) fun acc e => acc ++ e
  | .declarativeExprs _ exprs => exprs.foldl (init := #[]) fun acc e => acc ++ e

/-- Return optional offset expression for active `ElemSegment`s. -/
def ElemSegment.offsetExpr? : ElemSegment → Option (Array Instr)
  | .activeFuncs off _ | .activeTableFuncs _ off _ _ | .activeExprs off _ | .activeTableExprs _ off _ _ => some off
  | _ => none

/-- Data segment (active or passive). -/
structure DataSegment where
  flags      : Nat
  memIdx     : Nat := 0
  offsetExpr : Option (Array Instr) := none   -- `some` for active, `none` for passive
  data       : ByteArray
  rawOffset  : Nat := 0                       -- file offset of `data` bytes when parsed
  deriving Inhabited

def DataSegment.isPassive (seg : DataSegment) : Bool :=
  (seg.flags &&& 0x1) != 0

/-- Custom section (`name` + raw payload bytes after the name string). -/
structure CustomSection where
  name    : String
  payload : ByteArray
  /-- Byte offset of the full section payload (including `name`) when parsed. -/
  rawOffset : Nat := 0
  rawSize   : Nat := 0
  deriving Inhabited

/-- Parsed `dylink` / `dylink.0` dynamic-linking metadata section. -/
structure DylinkInfo where
  arch         : String := ""
  memSize      : Nat := 0
  memAlign     : Nat := 0
  tableSize    : Nat := 0
  tableAlign   : Nat := 0
  needed       : Array String := #[]
  exportInfo   : Std.HashMap String Nat := {}
  importInfo   : Std.HashMap String (Std.HashMap String Nat) := {}
  runtimePaths : Array String := #[]
  deriving Inhabited

/-- Target feature prefix (`+` used vs `-` disallowed). -/
inductive TargetFeaturePrefix where
  | used
  | disallowed
  deriving BEq, Repr, Inhabited

/-- Parsed `name` custom section (focusing on module, function, global, data names). -/
structure NameSection where
  moduleName : Option String := none
  funcNames  : Std.HashMap Nat String := {}
  globalNames : Std.HashMap Nat String := {}
  dataNames  : Std.HashMap Nat String := {}
  deriving Inhabited

/-- Raw section header index entry (for fast offset queries like `SecType.code.offset`). -/
structure SectionIndex where
  secType : SecType
  offset  : Nat
  size    : Nat
  name    : String := ""
  deriving Repr, Inhabited

/-- Complete in-memory WebAssembly module representation supporting lossless decode -> transform -> encode. -/
structure WasmModule where
  types          : Array FuncType := #[]
  /-- Non-empty when the module uses WasmGC `rec`/`sub`/`struct`/`array` type definitions (index-aligned with `types`). -/
  gcTypeGroups   : Array RecGroup := #[]
  imports        : Array Import := #[]
  funcTypes      : Array Nat := #[]          -- type indices for defined functions
  tables         : Array TableType := #[]
  /-- Optional Wasm 3.0 table initializer expressions (`0x40 0x00`, index-aligned with `tables`, #36). -/
  tableInitExprs : Array (Option (Array Instr)) := #[]
  memories       : Array Limits := #[]
  tags           : Array TagType := #[]
  globals        : Array GlobalDef := #[]
  exports        : Array Export := #[]
  start          : Option Nat := none
  elements       : Array ElemSegment := #[]
  dataCount      : Option Nat := none
  codes          : Array FuncBody := #[]
  datas          : Array DataSegment := #[]
  customSections : Array CustomSection := #[]
  /-- Section order preserved as `(secType, customIdx)` when parsed; used for offsets & custom placement. -/
  sectionIndex   : Array SectionIndex := #[]
  deriving Inhabited

namespace WasmModule

def numImportedFuncs (m : WasmModule) : Nat :=
  m.imports.foldl (init := 0) fun acc imp => if imp.desc.kind == .func then acc + 1 else acc

def numImportedGlobals (m : WasmModule) : Nat :=
  m.imports.foldl (init := 0) fun acc imp => if imp.desc.kind == .global then acc + 1 else acc

def numImportedMemories (m : WasmModule) : Nat :=
  m.imports.foldl (init := 0) fun acc imp => if imp.desc.kind == .memory then acc + 1 else acc

def numImportedTables (m : WasmModule) : Nat :=
  m.imports.foldl (init := 0) fun acc imp => if imp.desc.kind == .table then acc + 1 else acc

def numImportedTags (m : WasmModule) : Nat :=
  m.imports.foldl (init := 0) fun acc imp => if imp.desc.kind == .tag then acc + 1 else acc

/-- Resolve `Limits` for memory index `memIdx` across imported and defined memories (multi-memory safe). -/
def getMemoryLimits? (m : WasmModule) (memIdx : Nat) : Option Limits := Id.run do
  let mut idx := 0
  for imp in m.imports do
    if let .memory lim := imp.desc then
      if idx == memIdx then return some lim
      idx := idx + 1
  return m.memories[memIdx - idx]?

/-- Resolve `TableType` for table index `tableIdx` across imported and defined tables. -/
def getTableType? (m : WasmModule) (tableIdx : Nat) : Option TableType := Id.run do
  let mut idx := 0
  for imp in m.imports do
    if let .table tt := imp.desc then
      if idx == tableIdx then return some tt
      idx := idx + 1
  return m.tables[tableIdx - idx]?

def getFuncImports (m : WasmModule) : Array (Import × Nat) :=
  m.imports.filterMap fun imp =>
    match imp.desc with
    | .func tidx => some (imp, tidx)
    | _ => none

def getFunctionTypeIdx? (m : WasmModule) (funcIdx : Nat) : Option Nat :=
  let funcImps := m.getFuncImports
  match funcImps[funcIdx]? with
  | some (_, tidx) => some tidx
  | none => m.funcTypes[funcIdx - funcImps.size]?

def getFunctionType? (m : WasmModule) (funcIdx : Nat) : Option FuncType :=
  (m.getFunctionTypeIdx? funcIdx).bind fun tidx => m.types[tidx]?

def getDefinedFuncBody? (m : WasmModule) (funcIdx : Nat) : Option FuncBody :=
  let nImp := m.numImportedFuncs
  if funcIdx >= nImp then m.codes[funcIdx - nImp]? else none

def getDefinedGlobal? (m : WasmModule) (globalIdx : Nat) : Option GlobalDef :=
  let nImp := m.numImportedGlobals
  if globalIdx >= nImp then m.globals[globalIdx - nImp]? else none

def getCustomSection? (m : WasmModule) (name : String) : Option CustomSection :=
  m.customSections.find? fun cs => cs.name == name

def getCodeSectionOffset (m : WasmModule) : Nat :=
  match m.sectionIndex.find? fun s => s.secType == .code with
  | some s => s.offset
  | none => 0

def getExport? (m : WasmModule) (name : String) : Option Export :=
  m.exports.find? fun e => e.name == name

/-- Flatten `gcTypeGroups` into index-aligned `SubType` array. -/
def flatSubTypes (m : WasmModule) : Array SubType :=
  m.gcTypeGroups.foldl (init := #[]) fun acc grp => acc ++ grp.subtypes

/--
True iff type index `idx` is a genuine function type (including WasmGC subtyped/non-final
`func` types, but NEVER a WasmGC `struct`/`array` placeholder, #36).
-/
def isFuncTypeAt (m : WasmModule) (idx : Nat) : Bool :=
  if m.gcTypeGroups.isEmpty then
    idx < m.types.size
  else
    match m.flatSubTypes[idx]? with
    | some st =>
      match st.comp with
      | .func _ => true
      | _ => false
    | none => false

/--
True iff type index `idx` is a plain final non-subtyped function type safe for
deduplication/reuse by `internFuncType` (#36).
-/
def isPlainFuncTypeAt (m : WasmModule) (idx : Nat) : Bool :=
  if m.gcTypeGroups.isEmpty then
    idx < m.types.size
  else
    match m.flatSubTypes[idx]? with
    | some st =>
      match st.comp with
      | .func _ => !st.explicitSub && st.supers.isEmpty && st.isFinal
      | _ => false
    | none => false

/--
Find existing identical plain final function `FuncType` index (NEVER aliasing a WasmGC
`struct`/`array` or subtyped GC type, #36), or append a new one (keeping `gcTypeGroups` synced).
-/
def internFuncType (m : WasmModule) (ft : FuncType) : WasmModule × Nat :=
  let rec findIdx (i : Nat) : Option Nat :=
    if h : i < m.types.size then
      if m.types[i] == ft && m.isPlainFuncTypeAt i then some i
      else findIdx (i + 1)
    else none
  termination_by m.types.size - i
  match findIdx 0 with
  | some idx => (m, idx)
  | none =>
    let gc' :=
      if m.gcTypeGroups.isEmpty then m.gcTypeGroups
      else m.gcTypeGroups.push { explicitRec := false, subtypes := #[{ comp := .func ft }] }
    ({ m with types := m.types.push ft, gcTypeGroups := gc' }, m.types.size)

end WasmModule

end LeanEmscripten.Wasm
