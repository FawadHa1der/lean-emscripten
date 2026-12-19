import LeanEmscripten.Wasm.Types

namespace LeanEmscripten.Wasm.Spec

open LeanEmscripten.Wasm

/-!
# Mechanized WebAssembly 3.0 Operational Semantics Core (`Wasm/Spec/Semantics.lean`)

Zero `partial def`, zero `!` panics, zero `IO`.
Provides a single unified runtime value model, linear-memory/table/store representation,
and total fuel-indexed constant-expression / instruction evaluator directly over
production `Wasm.Instr` and `Wasm.WasmModule`.
-/

/-- Exact bit-faithful WebAssembly 3.0 runtime values. -/
inductive WasmVal where
  | i32       (v : UInt32)
  | i64       (v : UInt64)
  | f32       (bits : UInt32)
  | f64       (bits : UInt64)
  | v128      (lo hi : UInt64)
  | refNull   (ht : Int)
  | refFunc   (funcIdx : Nat)
  | refExn    (exnAddr : Nat)
  | refExtern (extId : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Runtime `ValType` of a `WasmVal`. -/
def WasmVal.valType : WasmVal → ValType
  | .i32 _       => .i32
  | .i64 _       => .i64
  | .f32 _       => .f32
  | .f64 _       => .f64
  | .v128 _ _    => .v128
  | .refNull ht  =>
    if ht == -16 then .funcref
    else if ht == -17 then .externref
    else if ht == -23 then .exnref
    else .ref true ht
  | .refFunc _   => .funcref
  | .refExn _    => .exnref
  | .refExtern _ => .externref

/-- Default zero/null value for a WebAssembly `ValType`. -/
def defaultValForType : ValType → Option WasmVal
  | .i32        => some (.i32 0)
  | .i64        => some (.i64 0)
  | .f32        => some (.f32 0)
  | .f64        => some (.f64 0)
  | .v128       => some (.v128 0 0)
  | .funcref    => some (.refNull (-16))
  | .externref  => some (.refNull (-17))
  | .exnref     => some (.refNull (-23))
  | .ref true h => some (.refNull h)
  | _           => none

/-- Convert a `WasmVal` to a constant initialization `Instr` sequence (total, bit-exact, #27). -/
def WasmVal.toConstInstrs : WasmVal → Option (Array Instr)
  | .i32 v      =>
    let signed : Int := if v.toNat < 0x80000000 then (v.toNat : Int) else (v.toNat : Int) - 0x100000000
    some #[.i32Const signed, .simple 0x0b]
  | .i64 v      =>
    let signed : Int := if v.toNat < 0x8000000000000000 then (v.toNat : Int) else (v.toNat : Int) - 0x10000000000000000
    some #[.i64Const signed, .simple 0x0b]
  | .f32 bits   => some #[.f32Const bits, .simple 0x0b]
  | .f64 bits   => some #[.f64Const bits, .simple 0x0b]
  | .v128 lo hi =>
    let bytes : ByteArray := Id.run do
      let mut out := ByteArray.emptyWithCapacity 16
      for i in [:8] do out := out.push (UInt8.ofNat ((lo.toNat >>> (i * 8)) &&& 0xff))
      for i in [:8] do out := out.push (UInt8.ofNat ((hi.toNat >>> (i * 8)) &&& 0xff))
      return out
    some #[.simdBytes16 12 bytes, .simple 0x0b]
  | .refNull ht => some #[.refNull ht, .simple 0x0b]
  | .refFunc fi => some #[.refFunc fi, .simple 0x0b]
  | _           => none

/-- Observable host event trace alphabet for CompCert-style module refinement. -/
inductive HostEvent where
  | hostCall (modName fieldName : String) (args results : List WasmVal)
  | trap (reason : String)
  | uncaughtExn (tagIdx : Nat) (payload : List WasmVal)
  deriving BEq, DecidableEq, Repr

/-- Pointer/index `ValType` for a memory or table (`i64` for 64-bit, `i32` for 32-bit). -/
def limitsIndexValType (lim : Limits) : ValType :=
  if lim.is64 then .i64 else .i32

/-- Return the exact expected `ValType` for a `BlockType` in module `m`. -/
def resolveBlockType (m : WasmModule) : BlockType → Option (Array ValType × Array ValType)
  | .empty      => some (#[], #[])
  | .valType vt => some (#[], #[vt])
  | .typeIdx ti =>
    match m.types[ti]? with
    | some ft => if m.isFuncTypeAt ti then some (ft.params, ft.results) else none
    | none    => none

/-- Check whether `sub` is assignable to `sup` (MVP + nullable typed refs). -/
def valTypeCompat (sub sup : ValType) : Bool :=
  if sub == sup then true
  else match sub, sup with
  | .ref _ h, .funcref => h == -16 || h >= 0
  | .ref _ h, .ref true (-16) => h == -16 || h >= 0
  | .ref false h, .ref false (-16) => h == -16 || h >= 0
  | .ref _ (-17), .externref => true
  | .ref _ (-23), .exnref => true
  | .funcref, .ref true (-16) => true
  | .externref, .ref true (-17) => true
  | .exnref, .ref true (-23) => true
  | .ref false h1, .ref true h2 => h1 == h2
  | _, _ => false

/--
Total pure constant-expression evaluator over `Wasm.Instr` (supports MVP consts,
`global.get`, `ref.null`, `ref.func`, and Wasm 3.0 extended-const `i32/i64` add/sub/mul).
-/
def evalConstExpr (globals : Array WasmVal) (expr : Array Instr) : Option WasmVal :=
  let rec go (i : Nat) (stk : List WasmVal) : Option WasmVal :=
    if h : i < expr.size then
      match expr[i]'h with
      | .simple 0x0b => -- end
        match stk with
        | [v] => some v
        | _ => none
      | .i32Const n => go (i + 1) (.i32 (UInt32.ofInt n) :: stk)
      | .i64Const n => go (i + 1) (.i64 (UInt64.ofInt n) :: stk)
      | .f32Const b => go (i + 1) (.f32 b :: stk)
      | .f64Const b => go (i + 1) (.f64 b :: stk)
      | .refNull ht => go (i + 1) (.refNull ht :: stk)
      | .refFunc fi => go (i + 1) (.refFunc fi :: stk)
      | .globalGet gi =>
        match globals[gi]? with
        | some v => go (i + 1) (v :: stk)
        | none => none
      | .simple 0x6a => -- i32.add
        match stk with
        | .i32 b :: .i32 a :: rest => go (i + 1) (.i32 (a + b) :: rest)
        | _ => none
      | .simple 0x6b => -- i32.sub
        match stk with
        | .i32 b :: .i32 a :: rest => go (i + 1) (.i32 (a - b) :: rest)
        | _ => none
      | .simple 0x6c => -- i32.mul
        match stk with
        | .i32 b :: .i32 a :: rest => go (i + 1) (.i32 (a * b) :: rest)
        | _ => none
      | .simple 0x7c => -- i64.add
        match stk with
        | .i64 b :: .i64 a :: rest => go (i + 1) (.i64 (a + b) :: rest)
        | _ => none
      | .simple 0x7d => -- i64.sub
        match stk with
        | .i64 b :: .i64 a :: rest => go (i + 1) (.i64 (a - b) :: rest)
        | _ => none
      | .simple 0x7e => -- i64.mul
        match stk with
        | .i64 b :: .i64 a :: rest => go (i + 1) (.i64 (a * b) :: rest)
        | _ => none
      | .simdBytes16 12 bytes =>
        if bytes.size == 16 then
          let readU64 (off : Nat) : UInt64 :=
            (List.range 8).foldl (init := 0) fun acc k =>
              match bytes[off + k]? with
              | some b => acc ||| (b.toUInt64 <<< (k * 8).toUInt64)
              | none => acc
          go (i + 1) (.v128 (readU64 0) (readU64 8) :: stk)
        else none
      | _ => none
    else
      match stk with
      | [v] => some v
      | _ => none
  go 0 []

/--
Exact pop/push operand counts `(pop, push)` for SIMD128 & Relaxed SIMD `0xfd` opcodes,
exhaustively verified against the WebAssembly 2.0/3.0 SIMD128 + Relaxed SIMD spec and V8
`WebAssembly.validate` across all 218 valid `simdNoImm` opcodes (`0..275`).
-/
def simdSimpleArity (sub : Nat) : Nat × Nat :=
  if sub == 82 || sub == 261 || sub == 262 || sub == 263 || sub == 264 ||
     sub == 265 || sub == 266 || sub == 267 || sub == 268 || sub == 275 then
    -- Exact 10 ternary (3 -> 1) ops:
    -- 82 (v128.bitselect), 261..264 (f32x4/f64x2.relaxed_madd/nmadd),
    -- 265..268 (relaxed_laneselect), 275 (0x113 i32x4.relaxed_dot_i8x16_i7x16_add_s)
    (3, 1)
  else if sub == 15 || sub == 16 || sub == 17 || sub == 18 || sub == 19 || sub == 20 ||
          sub == 77 || sub == 83 || sub == 94 || sub == 95 ||
          sub == 96 || sub == 97 || sub == 98 || sub == 99 || sub == 100 ||
          sub == 103 || sub == 104 || sub == 105 || sub == 106 ||
          sub == 116 || sub == 117 || sub == 122 ||
          sub == 124 || sub == 125 || sub == 126 || sub == 127 ||
          sub == 128 || sub == 129 || sub == 131 || sub == 132 ||
          sub == 135 || sub == 136 || sub == 137 || sub == 138 ||
          sub == 148 ||
          sub == 160 || sub == 161 || sub == 163 || sub == 164 ||
          sub == 167 || sub == 168 || sub == 169 || sub == 170 ||
          sub == 192 || sub == 193 || sub == 195 || sub == 196 ||
          sub == 199 || sub == 200 || sub == 201 || sub == 202 ||
          sub == 224 || sub == 225 || sub == 227 ||
          sub == 236 || sub == 237 || sub == 239 ||
          sub == 248 || sub == 249 || sub == 250 || sub == 251 ||
          sub == 252 || sub == 253 || sub == 254 || sub == 255 ||
          sub == 257 || sub == 258 || sub == 259 || sub == 260 then
    -- Exact 69 unary (1 -> 1) ops (splats, v128.not, any_true, demote/promote, abs/neg/popcnt/all_true/bitmask,
    -- ceil/floor/trunc/nearest/sqrt, extadd_pairwise, extend_low/high s/u, trunc_sat, convert, relaxed_trunc)
    (1, 1)
  else
    -- Binary (2 -> 1) ops (incl. 14 i8x16.swizzle, 130 i16x8.q15mulr_sat_s, 156..159 extmul,
    -- 228..235 f32x4 arith, 240..247 f64x2 arith, 273 i16x8.relaxed_q15mulr_s, 274 i16x8.relaxed_dot)
    (2, 1)

end LeanEmscripten.Wasm.Spec
