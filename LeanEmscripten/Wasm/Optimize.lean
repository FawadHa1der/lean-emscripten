import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Wasm.Types
import LeanEmscripten.Wasm.Parser
import LeanEmscripten.Wasm.Encoder
import LeanEmscripten.Wasm.Asyncify
import LeanEmscripten.Wasm.SizePasses
import LeanEmscripten.Wasm.LocalColoring
import LeanEmscripten.Wasm.TailCallOpt
import LeanEmscripten.Wasm.ElasticStack

namespace LeanEmscripten.Wasm

/-- Options for pure Lean `wasm-opt` optimization & instrumentation pipeline. -/
structure WasmOptOptions where
  optLevel                : Nat := 0
  shrinkLevel             : Nat := 0
  stripDebug              : Bool := false
  stripDwarf              : Bool := false
  stripProducers          : Bool := false
  stripTargetFeatures     : Bool := false
  zeroFilledMemory        : Bool := false
  lowMemoryUnused         : Bool := false
  safeHeap                : Bool := false
  fpcastEmu               : Bool := false
  asyncify                : Bool := false
  asyncifyImports         : Array String := #[]
  asyncifyAddList         : Array String := #[]
  asyncifyRemoveList      : Array String := #[]
  asyncifyOnlyList        : Array String := #[]
  asyncifyIgnoreIndirect  : Bool := false
  asyncifyExportGlobals   : Bool := false
  memory64Lowering        : Bool := false
  localColoring           : Bool := false
  tailCallOpt             : Bool := false
  tailCallHoistSp         : Bool := false
  elasticStack            : Bool := false
  elasticStackConfig      : ElasticStackConfig := {}
  noInlineFuncs           : Array String := #[]
  minifyImports           : Bool := false
  minifyExports           : Bool := false
  minifyImportedModules   : Bool := false
  deriving Repr, Inhabited

/-- Result of import/export minification mapping old names to minified names. -/
structure MinifyMapping where
  imports : Array (String × String × String) := #[] -- (module, oldField, newField)
  exports : Array (String × String) := #[]          -- (oldName, newName)
  modules : Array (String × String) := #[]          -- (oldMod, newMod)
  deriving Repr, Inhabited

/-- Identifier alphabet used by Binaryen/Wasm import/export minification (54 distinct JS/Wasm ident chars). -/
def wasmIdentAlphabet : Array Char :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ$_".toList.toArray

/-- Emit base-54 identifier characters (least-significant digit first) for `Wasm.shortIdent`. -/
def shortIdentDigits (k : Nat) : List Char :=
  let base := wasmIdentAlphabet.size
  let c := wasmIdentAlphabet[k % base]!
  if _ : k < base then
    [c]
  else
    c :: shortIdentDigits (k / base)
termination_by k
decreasing_by
  have hbase : wasmIdentAlphabet.size = 54 := rfl
  rw [hbase]; omega

/-- Generate short valid JS/Wasm identifier from index `n`: `a..z`, `A..Z`, `aa..` (matches Binaryen). -/
def shortIdent (n : Nat) : String :=
  String.ofList (shortIdentDigits n)

/-- Return the value type stored by a Wasm memory store opcode (`0x36..0x3e`). -/
private def storeValType? (op : UInt8) : Option ValType :=
  match op with
  | 0x36 | 0x3a | 0x3b => some .i32
  | 0x37 | 0x3c | 0x3d | 0x3e => some .i64
  | 0x38 => some .f32
  | 0x39 => some .f64
  | _ => none

/-- Byte width accessed by a Wasm load/store opcode (`0x28..0x3e`). -/
private def memOpAccessBytes (op : UInt8) : Nat :=
  match op with
  | 0x2c | 0x2d | 0x30 | 0x31 | 0x3a | 0x3c => 1
  | 0x2e | 0x2f | 0x32 | 0x33 | 0x3b | 0x3d => 2
  | 0x28 | 0x2a | 0x34 | 0x35 | 0x36 | 0x38 | 0x3e => 4
  | _ => 8

/-- Count total locals (params + declared locals) in a function body. -/
private def totalLocalCount (ft : FuncType) (body : FuncBody) : Nat :=
  body.locals.foldl (init := ft.params.size) fun acc ld => acc + ld.count

/-- Peephole & constant-folding optimizer for a single function's instruction stream. -/
def optimizeInstrs (instrs : Array Instr) (lowMemoryUnused : Bool := false) (isMemory64 : Bool := false) : Array Instr := Id.run do
  let mut out : Array Instr := Array.mkEmpty instrs.size
  let mut i := 0
  let mut deadDepth : Option Nat := none
  let mut depth : Nat := 0

  while i < instrs.size do
    let ins := instrs[i]!
    match deadDepth with
    | some dd =>
      -- Skip unreachable instructions until matching `else`/`catch`/`catch_all`/`end` at depth `dd`
      match ins with
      | .block _ | .loop _ | .«if» _ | .tryLegacy _ | .tryTable _ _ =>
        depth := depth + 1
      | .delegate _ =>
        if depth == dd then
          deadDepth := none
          out := out.push ins
        if depth > 0 then depth := depth - 1
      | .simple 0x05 | .simple 0x19 | .catchLegacy _ => -- else | catch_all | catch
        if depth == dd then
          deadDepth := none
          out := out.push ins
      | .simple 0x0b => -- end
        if depth == dd then
          deadDepth := none
          out := out.push ins
          if depth > 0 then depth := depth - 1
        else if depth > 0 then
          depth := depth - 1
      | _ => pure ()
      i := i + 1
    | none =>
      -- Strip `nop` (0x01)
      if let .simple 0x01 := ins then
        i := i + 1
        continue
      -- Strip empty no-op `block .empty; end`
      if let .block .empty := ins then
        if let some (.simple 0x0b) := instrs[i + 1]? then
          i := i + 2
          continue

      -- Track structured nesting depth
      match ins with
      | .block _ | .loop _ | .«if» _ | .tryLegacy _ | .tryTable _ _ =>
        depth := depth + 1
      | .delegate _ | .simple 0x0b =>
        if depth > 0 then depth := depth - 1
      | _ => pure ()

      -- Peephole 1: `local.set X; local.get X` -> `local.tee X`
      if let .localSet x := ins then
        if let some (.localGet y) := instrs[i + 1]? then
          if x == y then
            out := out.push (.localTee x)
            i := i + 2
            continue

      -- Peephole 1b: `local.get X; local.set X` -> no-op
      if let .localGet x := ins then
        if let some (.localSet y) := instrs[i + 1]? then
          if x == y then
            i := i + 2
            continue

      -- Peephole 1c: `local.tee X; drop` -> `local.set X`
      if let .localTee x := ins then
        if let some (.simple 0x1a) := instrs[i + 1]? then
          out := out.push (.localSet x)
          i := i + 2
          continue

      -- Peephole 2: pure value immediately followed by `drop` (0x1a)
      match ins, instrs[i + 1]? with
      | .i32Const _, some (.simple 0x1a)
      | .i64Const _, some (.simple 0x1a)
      | .f32Const _, some (.simple 0x1a)
      | .f64Const _, some (.simple 0x1a)
      | .localGet _, some (.simple 0x1a)
      | .globalGet _, some (.simple 0x1a) =>
        i := i + 2
        continue
      | _, _ => pure ()

      -- Peephole 2b: constant `br_if` folding (`i32.const 0; br_if d` -> nop; `i32.const nz; br_if d` -> `br d`)
      if let .brIf d := ins then
        if out.size >= 1 then
          if let .i32Const c := out[out.size - 1]! then
            out := out.pop
            if Int32.ofInt c != 0 then
              out := out.push (.br d)
              deadDepth := some depth
            i := i + 1
            continue
        -- Double-negation before `br_if`: `i32.eqz; i32.eqz; br_if d` -> `br_if d`
        if out.size >= 2 then
          match out[out.size - 2]!, out[out.size - 1]! with
          | .simple 0x45, .simple 0x45 =>
            out := out.pop.pop.push (.brIf d)
            i := i + 1
            continue
          | _, _ => pure ()

      -- Peephole 2c: constant-condition `if` CFG folding & double-negation before `if`
      if let .«if» bt := ins then
        -- Constant `if`: `i32.const c; if bt <then> [else <else>] end` -> `block bt <branch> end` (or dropped)
        if out.size >= 1 then
          if let .i32Const c := out[out.size - 1]! then
            -- Scan forward to find matching `else` (if any) and `end` at relative depth 0
            let mut scan := i + 1
            let mut relD : Nat := 0
            let mut elsePos : Option Nat := none
            let mut endPos : Option Nat := none
            while scan < instrs.size && endPos.isNone do
              match instrs[scan]! with
              | .block _ | .loop _ | .«if» _ | .tryLegacy _ | .tryTable _ _ => relD := relD + 1
              | .delegate _ =>
                if relD > 0 then relD := relD - 1
              | .simple 0x05 =>
                if relD == 0 && elsePos.isNone then elsePos := some scan
              | .simple 0x0b =>
                if relD == 0 then endPos := some scan
                else relD := relD - 1
              | _ => pure ()
              scan := scan + 1
            if let some ep := endPos then
              out := out.pop -- drop constant condition
              let takeThen := Int32.ofInt c != 0
              let branchSlice : Array Instr :=
                if takeThen then
                  instrs.extract (i + 1) (elsePos.getD ep)
                else
                  match elsePos with
                  | some elp => instrs.extract (elp + 1) ep
                  | none => #[]
              -- Depth was incremented above for `.«if»`; adjust back since we emit a complete `block..end` or nothing
              if depth > 0 then depth := depth - 1
              if branchSlice.isEmpty && bt == .empty then
                i := ep + 1
                continue
              else
                out := out.push (.block bt)
                for bi in branchSlice do out := out.push bi
                out := out.push (.simple 0x0b)
                i := ep + 1
                continue
        if out.size >= 2 then
          match out[out.size - 2]!, out[out.size - 1]! with
          | .simple 0x45, .simple 0x45 =>
            out := out.pop.pop.push (.«if» bt)
            i := i + 1
            continue
          | _, _ => pure ()

      -- Peephole 2d: same-local algebraic identities (`local.get x; local.get x; op`)
      if out.size >= 2 then
        match out[out.size - 2]!, out[out.size - 1]!, ins with
        | .localGet x, .localGet y, .simple op =>
          if x == y then
            match op with
            | 0x6b | 0x73 | 0x47 => -- i32.sub | i32.xor | i32.ne -> 0
              out := out.pop.pop.push (.i32Const 0); i := i + 1; continue
            | 0x46 => -- i32.eq -> 1
              out := out.pop.pop.push (.i32Const 1); i := i + 1; continue
            | 0x71 | 0x72 => -- i32.and | i32.or -> local.get x
              out := out.pop; i := i + 1; continue
            | 0x7d | 0x85 => -- i64.sub | i64.xor -> 0i64
              out := out.pop.pop.push (.i64Const 0); i := i + 1; continue
            | 0x51 => -- i64.eq -> 1
              out := out.pop.pop.push (.i32Const 1); i := i + 1; continue
            | 0x52 => -- i64.ne -> 0
              out := out.pop.pop.push (.i32Const 0); i := i + 1; continue
            | 0x83 | 0x84 => -- i64.and | i64.or -> local.get x
              out := out.pop; i := i + 1; continue
            | _ => pure ()
        | _, _, _ => pure ()

      -- Peephole 3: constant folding for all pure `i32`, `i64`, and `f64` binary ops on top of `out`
      if out.size >= 2 then
        match out[out.size - 2]!, out[out.size - 1]!, ins with
        | .i32Const a, .i32Const b, .simple op =>
          let a32 : Int32 := Int32.ofInt a
          let b32 : Int32 := Int32.ofInt b
          let au : UInt32 := a32.toUInt32
          let bu : UInt32 := b32.toUInt32
          let sh : UInt32 := bu &&& 31
          let folded : Option Int := match op with
            | 0x46 => some (if a32 == b32 then 1 else 0)
            | 0x47 => some (if a32 != b32 then 1 else 0)
            | 0x48 => some (if a32 < b32 then 1 else 0)
            | 0x49 => some (if au < bu then 1 else 0)
            | 0x4a => some (if a32 > b32 then 1 else 0)
            | 0x4b => some (if au > bu then 1 else 0)
            | 0x4c => some (if a32 <= b32 then 1 else 0)
            | 0x4d => some (if au <= bu then 1 else 0)
            | 0x4e => some (if a32 >= b32 then 1 else 0)
            | 0x4f => some (if au >= bu then 1 else 0)
            | 0x6a => some (a32 + b32).toInt
            | 0x6b => some (a32 - b32).toInt
            | 0x6c => some (a32 * b32).toInt
            | 0x6d => if bu == 0 || (au == 0x80000000 && bu == 0xffffffff) then none else some (a32 / b32).toInt
            | 0x6e => if bu == 0 then none else some (au / bu).toInt32.toInt
            | 0x6f => if bu == 0 then none else some (a32 % b32).toInt
            | 0x70 => if bu == 0 then none else some (au % bu).toInt32.toInt
            | 0x71 => some (au &&& bu).toInt32.toInt
            | 0x72 => some (au ||| bu).toInt32.toInt
            | 0x73 => some (au ^^^ bu).toInt32.toInt
            | 0x74 => some (au <<< sh).toInt32.toInt
            | 0x75 => some (a32 >>> sh.toInt32).toInt
            | 0x76 => some (au >>> sh).toInt32.toInt
            | 0x77 => -- i32.rotl
              let r := if sh == 0 then au else (au <<< sh) ||| (au >>> (32 - sh))
              some r.toInt32.toInt
            | 0x78 => -- i32.rotr
              let r := if sh == 0 then au else (au >>> sh) ||| (au <<< (32 - sh))
              some r.toInt32.toInt
            | _ => none
          if let some res := folded then
            out := out.pop.pop.push (.i32Const res)
            i := i + 1
            continue
        | .i64Const a, .i64Const b, .simple op =>
          let a64 : Int64 := Int64.ofInt a
          let b64 : Int64 := Int64.ofInt b
          let au : UInt64 := a64.toUInt64
          let bu : UInt64 := b64.toUInt64
          let sh : UInt64 := bu &&& 63
          match op with
          | 0x51 => out := out.pop.pop.push (.i32Const (if a64 == b64 then 1 else 0)); i := i + 1; continue
          | 0x52 => out := out.pop.pop.push (.i32Const (if a64 != b64 then 1 else 0)); i := i + 1; continue
          | 0x53 => out := out.pop.pop.push (.i32Const (if a64 < b64 then 1 else 0)); i := i + 1; continue
          | 0x54 => out := out.pop.pop.push (.i32Const (if au < bu then 1 else 0)); i := i + 1; continue
          | 0x55 => out := out.pop.pop.push (.i32Const (if a64 > b64 then 1 else 0)); i := i + 1; continue
          | 0x56 => out := out.pop.pop.push (.i32Const (if au > bu then 1 else 0)); i := i + 1; continue
          | 0x57 => out := out.pop.pop.push (.i32Const (if a64 <= b64 then 1 else 0)); i := i + 1; continue
          | 0x58 => out := out.pop.pop.push (.i32Const (if au <= bu then 1 else 0)); i := i + 1; continue
          | 0x59 => out := out.pop.pop.push (.i32Const (if a64 >= b64 then 1 else 0)); i := i + 1; continue
          | 0x5a => out := out.pop.pop.push (.i32Const (if au >= bu then 1 else 0)); i := i + 1; continue
          | 0x7c => out := out.pop.pop.push (.i64Const (a64 + b64).toInt); i := i + 1; continue
          | 0x7d => out := out.pop.pop.push (.i64Const (a64 - b64).toInt); i := i + 1; continue
          | 0x7e => out := out.pop.pop.push (.i64Const (a64 * b64).toInt); i := i + 1; continue
          | 0x7f =>
            if bu != 0 && !(au == 0x8000000000000000 && bu == 0xffffffffffffffff) then
              out := out.pop.pop.push (.i64Const (a64 / b64).toInt); i := i + 1; continue
          | 0x80 =>
            if bu != 0 then
              out := out.pop.pop.push (.i64Const (au / bu).toInt64.toInt); i := i + 1; continue
          | 0x81 =>
            if bu != 0 then
              out := out.pop.pop.push (.i64Const (a64 % b64).toInt); i := i + 1; continue
          | 0x82 =>
            if bu != 0 then
              out := out.pop.pop.push (.i64Const (au % bu).toInt64.toInt); i := i + 1; continue
          | 0x83 => out := out.pop.pop.push (.i64Const (au &&& bu).toInt64.toInt); i := i + 1; continue
          | 0x84 => out := out.pop.pop.push (.i64Const (au ||| bu).toInt64.toInt); i := i + 1; continue
          | 0x85 => out := out.pop.pop.push (.i64Const (au ^^^ bu).toInt64.toInt); i := i + 1; continue
          | 0x86 => out := out.pop.pop.push (.i64Const (au <<< sh).toInt64.toInt); i := i + 1; continue
          | 0x87 => out := out.pop.pop.push (.i64Const (a64 >>> sh.toInt64).toInt); i := i + 1; continue
          | 0x88 => out := out.pop.pop.push (.i64Const (au >>> sh).toInt64.toInt); i := i + 1; continue
          | _ => pure ()
        | .f64Const abits, .f64Const bbits, .simple op =>
          let fa := Float.ofBits abits
          let fb := Float.ofBits bbits
          if !fa.isNaN && !fb.isNaN then
            match op with
            | 0xa0 => out := out.pop.pop.push (.f64Const (fa + fb).toBits); i := i + 1; continue
            | 0xa1 => out := out.pop.pop.push (.f64Const (fa - fb).toBits); i := i + 1; continue
            | 0xa2 => out := out.pop.pop.push (.f64Const (fa * fb).toBits); i := i + 1; continue
            | 0xa3 => out := out.pop.pop.push (.f64Const (fa / fb).toBits); i := i + 1; continue
            | _ => pure ()
        | _, _, _ => pure ()

      -- Peephole 3b: `select` with pure operands and constant condition
      if out.size >= 3 && (match ins with | .simple 0x1b | .selectT _ => true | _ => false) then
        let isPureLeaf (x : Instr) : Bool :=
          match x with
          | .i32Const _ | .i64Const _ | .f32Const _ | .f64Const _ | .localGet _ => true
          | _ => false
        match out[out.size - 3]!, out[out.size - 2]!, out[out.size - 1]! with
        | a, b, .i32Const c =>
          if isPureLeaf a && isPureLeaf b then
            out := out.pop.pop.pop.push (if Int32.ofInt c != 0 then a else b)
            i := i + 1
            continue
        | _, _, _ => pure ()

      -- Peephole 4: unary constant folds & algebraic identities
      if out.size >= 1 then
        match out[out.size - 1]!, ins with
        | .i32Const a, .simple 0x45 => -- i32.eqz
          out := out.pop.push (.i32Const (if Int32.ofInt a == 0 then 1 else 0))
          i := i + 1; continue
        | .i32Const a, .simple 0xc0 => -- i32.extend8_s
          let b8 : Int8 := Int8.ofInt a
          out := out.pop.push (.i32Const b8.toInt)
          i := i + 1; continue
        | .i32Const a, .simple 0xc1 => -- i32.extend16_s
          let b16 : Int16 := Int16.ofInt a
          out := out.pop.push (.i32Const b16.toInt)
          i := i + 1; continue
        | .i64Const a, .simple 0x50 => -- i64.eqz
          out := out.pop.push (.i32Const (if Int64.ofInt a == 0 then 1 else 0))
          i := i + 1; continue
        | .i64Const a, .simple 0xa7 => -- i32.wrap_i64
          out := out.pop.push (.i32Const (Int64.ofInt a).toUInt64.toUInt32.toInt32.toInt)
          i := i + 1; continue
        | .i64Const a, .simple 0xc2 => -- i64.extend8_s
          let b8 : Int8 := Int8.ofInt a
          out := out.pop.push (.i64Const b8.toInt)
          i := i + 1; continue
        | .i64Const a, .simple 0xc3 => -- i64.extend16_s
          let b16 : Int16 := Int16.ofInt a
          out := out.pop.push (.i64Const b16.toInt)
          i := i + 1; continue
        | .i64Const a, .simple 0xc4 => -- i64.extend32_s
          let b32 : Int32 := Int32.ofInt a
          out := out.pop.push (.i64Const b32.toInt)
          i := i + 1; continue
        | .i32Const a, .simple 0xac => -- i64.extend_i32_s
          out := out.pop.push (.i64Const (Int32.ofInt a).toInt)
          i := i + 1; continue
        | .i32Const a, .simple 0xad => -- i64.extend_i32_u
          out := out.pop.push (.i64Const (Int32.ofInt a).toUInt32.toNat)
          i := i + 1; continue
        | .f64Const bits, .simple 0x99 => -- f64.abs
          out := out.pop.push (.f64Const (bits &&& 0x7fffffffffffffff))
          i := i + 1; continue
        | .f64Const bits, .simple 0x9a => -- f64.neg
          out := out.pop.push (.f64Const (bits ^^^ 0x8000000000000000))
          i := i + 1; continue
        | .i32Const 0, .simple 0x46 => -- x == 0 -> i32.eqz
          out := out.pop.push (.simple 0x45)
          i := i + 1; continue
        | .i64Const 0, .simple 0x51 => -- x == 0i64 -> i64.eqz
          out := out.pop.push (.simple 0x50)
          i := i + 1; continue
        | .i32Const 0, .simple 0x6a   -- x + 0 = x
        | .i32Const 0, .simple 0x6b   -- x - 0 = x
        | .i32Const 0, .simple 0x72   -- x | 0 = x
        | .i32Const 0, .simple 0x73   -- x ^ 0 = x
        | .i32Const 0, .simple 0x74   -- x << 0 = x
        | .i32Const 0, .simple 0x75   -- x >>_s 0 = x
        | .i32Const 0, .simple 0x76   -- x >>_u 0 = x
        | .i32Const 1, .simple 0x6c => -- x * 1 = x
          out := out.pop
          i := i + 1; continue
        | .i64Const 0, .simple 0x7c   -- x + 0i64 = x
        | .i64Const 0, .simple 0x7d   -- x - 0i64 = x
        | .i64Const 0, .simple 0x84   -- x | 0i64 = x
        | .i64Const 0, .simple 0x85   -- x ^ 0i64 = x
        | .i64Const 0, .simple 0x86   -- x << 0i64 = x
        | .i64Const 0, .simple 0x87   -- x >>_s 0i64 = x
        | .i64Const 0, .simple 0x88   -- x >>_u 0i64 = x
        | .i64Const 1, .simple 0x7e => -- x * 1i64 = x
          out := out.pop
          i := i + 1; continue
        | _, _ => pure ()

      -- Peephole 4b: left-zero identity (`0 + leaf -> leaf`, e.g. after folding `__memory_base = 0`!)
      if out.size >= 2 then
        let isPureLeaf (x : Instr) : Bool :=
          match x with
          | .i32Const _ | .i64Const _ | .f32Const _ | .f64Const _ | .localGet _ => true
          | _ => false
        match out[out.size - 2]!, out[out.size - 1]!, ins with
        | .i32Const 0, leaf, .simple 0x6a
        | .i32Const 0, leaf, .simple 0x72
        | .i32Const 0, leaf, .simple 0x73 =>
          if isPureLeaf leaf then
            out := out.pop.pop.push leaf
            i := i + 1; continue
        | .i64Const 0, leaf, .simple 0x7c
        | .i64Const 0, leaf, .simple 0x84
        | .i64Const 0, leaf, .simple 0x85 =>
          if isPureLeaf leaf then
            out := out.pop.pop.push leaf
            i := i + 1; continue
        | _, _, _ => pure ()

      -- Peephole 4c: consecutive constant add reassociation (`x + A + B -> x + (A+B)`)
      if out.size >= 3 then
        match out[out.size - 3]!, out[out.size - 2]!, out[out.size - 1]!, ins with
        | .i64Const a, .simple 0x7c, .i64Const b, .simple 0x7c =>
          let sum := (Int64.ofInt a + Int64.ofInt b).toInt
          out := out.pop.pop.pop
          if sum != 0 then
            out := out.push (.i64Const sum) |>.push (.simple 0x7c)
          i := i + 1; continue
        | .i32Const a, .simple 0x6a, .i32Const b, .simple 0x6a =>
          let sum := (Int32.ofInt a + Int32.ofInt b).toInt
          out := out.pop.pop.pop
          if sum != 0 then
            out := out.push (.i32Const sum) |>.push (.simple 0x6a)
          i := i + 1; continue
        | _, _, _, _ => pure ()

      -- Peephole 4d: `--low-memory-unused` constant offset folding into Wasm memory 0 load/store immediates
      -- Safe whenever `ma.memIdx.getD 0 == 0`, `0 <= c`, and `ma.offset + c < 1024`
      if lowMemoryUnused then
        match ins with
        | .memOp op ma =>
          if ma.memIdx.getD 0 == 0 && 0x28 <= op && op <= 0x35 then -- loads: stack [addr] -> [val]
            if out.size >= 2 then
              let foldedC? : Option Nat :=
                match out[out.size - 2]!, out[out.size - 1]! with
                | .i64Const c, .simple 0x7c =>
                  if isMemory64 && c >= 0 && c < 1024 && ma.offset + c.toNat < 1024 then some c.toNat else none
                | .i32Const c, .simple 0x6a =>
                  if !isMemory64 && c >= 0 && c < 1024 && ma.offset + c.toNat < 1024 then some c.toNat else none
                | _, _ => none
              if let some cNat := foldedC? then
                out := out.pop.pop.push (.memOp op { ma with offset := ma.offset + cNat })
                i := i + 1; continue
          else if ma.memIdx.getD 0 == 0 && 0x36 <= op && op <= 0x3e then -- stores with 1-instr pure value: [addr + c, pureVal]
            if out.size >= 3 then
              let valIns := out[out.size - 1]!
              let isPureVal := match valIns with
                | .localGet _ | .i32Const _ | .i64Const _ | .f32Const _ | .f64Const _ => true
                | _ => false
              if isPureVal then
                let foldedC? : Option Nat :=
                  match out[out.size - 3]!, out[out.size - 2]! with
                  | .i64Const c, .simple 0x7c =>
                    if isMemory64 && c >= 0 && c < 1024 && ma.offset + c.toNat < 1024 then some c.toNat else none
                  | .i32Const c, .simple 0x6a =>
                    if !isMemory64 && c >= 0 && c < 1024 && ma.offset + c.toNat < 1024 then some c.toNat else none
                  | _, _ => none
                if let some cNat := foldedC? then
                  out := out.pop.pop.pop.push valIns |>.push (.memOp op { ma with offset := ma.offset + cNat })
                  i := i + 1; continue
        | .atomicMem sub ma =>
          if ma.memIdx.getD 0 == 0 && 0x10 <= sub && sub <= 0x16 && out.size >= 2 then -- atomic loads
            let foldedC? : Option Nat :=
              match out[out.size - 2]!, out[out.size - 1]! with
              | .i64Const c, .simple 0x7c =>
                if isMemory64 && c >= 0 && c < 1024 && ma.offset + c.toNat < 1024 then some c.toNat else none
              | .i32Const c, .simple 0x6a =>
                if !isMemory64 && c >= 0 && c < 1024 && ma.offset + c.toNat < 1024 then some c.toNat else none
              | _, _ => none
            if let some cNat := foldedC? then
              out := out.pop.pop.push (.atomicMem sub { ma with offset := ma.offset + cNat })
              i := i + 1; continue
        | _ => pure ()

      out := out.push ins
      -- Enter dead-code skipping after unconditional branch/return/unreachable
      match ins with
      | .simple 0x00 | .simple 0x0f | .br _ | .brTable _ _ =>
        deadDepth := some depth
      | _ => pure ()
      i := i + 1

  return out

/--
Binaryen-style `--simplify-locals` + copy-local & constant-local elimination:
1. Converts write-only locals (zero `local.get` reads) from `local.set x` -> `drop` and `local.tee x` -> eliminated.
2. Eliminates single-write/single-read stack-forwarding pairs (`local.set x; local.get x` -> leave value on stack!).
3. Eliminates copy locals of immutable parameters (`local.get p; local.set y` where `p` is never written & `y` is written once -> rewrite `local.get y` to `local.get p`!).
4. Eliminates zero-only non-param locals: since Wasm zero-initializes every non-param local, any non-param
   local `y` whose writes are ALL `i32.const 0; local.set y` or `i64.const 0; local.set y` is provably `0`
   at every program point (even across blocks/loops, e.g. PIC `__memory_base = 0` copied into a local!).
5. Propagates top-level single-write small scalar constants (`const; local.set y` before any control flow).
-/
def simplifyLocalsAndCoalesce (ft : FuncType) (body : FuncBody) : FuncBody := Id.run do
  let nParams := ft.params.size
  let instrs := body.instrs
  let mut reads : Std.HashMap Nat Nat := {}
  let mut writes : Std.HashMap Nat Nat := {}
  let mut zeroWrites : Std.HashMap Nat (Nat × Instr) := {} -- local -> (count of const-0 sets, const-0 instr)
  for k in [:instrs.size] do
    match instrs[k]! with
    | .localGet x => reads := reads.insert x (reads.getD x 0 + 1)
    | .localSet x =>
      writes := writes.insert x (writes.getD x 0 + 1)
      if x >= nParams && k > 0 then
        match instrs[k - 1]! with
        | .i32Const 0 =>
          let (c, _) := zeroWrites.getD x (0, .i32Const 0)
          zeroWrites := zeroWrites.insert x (c + 1, .i32Const 0)
        | .i64Const 0 =>
          let (c, _) := zeroWrites.getD x (0, .i64Const 0)
          zeroWrites := zeroWrites.insert x (c + 1, .i64Const 0)
        | _ => pure ()
    | .localTee x => writes := writes.insert x (writes.getD x 0 + 1)
    | _ => pure ()

  -- Any non-param local `y` whose EVERY write is `const 0; local.set y` is provably `0` everywhere!
  let mut constLocal : Std.HashMap Nat Instr := {}
  for (y, (zc, zins)) in zeroWrites.toList do
    if zc > 0 && zc == writes.getD y 0 then
      constLocal := constLocal.insert y zins

  -- Detect top-level immutable-param copy locals & single-write small constant locals
  -- Only sound when `y` has NOT been read earlier (prevents clobbering default-zero reads!)
  let mut copySrc : Std.HashMap Nat Nat := {}
  let mut seenRead : Std.HashSet Nat := {}
  let mut ctrlDepth : Nat := 0
  let mut seenControl := false
  for k in [:instrs.size] do
    let ins := instrs[k]!
    match ins with
    | .block _ | .loop _ | .«if» _ | .tryLegacy _ | .tryTable _ _ =>
      ctrlDepth := ctrlDepth + 1; seenControl := true
    | .simple 0x0b | .delegate _ =>
      if ctrlDepth > 0 then ctrlDepth := ctrlDepth - 1
    | .localGet p =>
      seenRead := seenRead.insert p
      if !seenControl && ctrlDepth == 0 && p < nParams && writes.getD p 0 == 0 then
        if let some (.localSet y) := instrs[k + 1]? then
          if y >= nParams && writes.getD y 0 == 1 && !constLocal.contains y && !seenRead.contains y then
            copySrc := copySrc.insert y p
    | .i32Const c =>
      if !seenControl && ctrlDepth == 0 then
        if let some (.localSet y) := instrs[k + 1]? then
          if y >= nParams && writes.getD y 0 == 1 && !constLocal.contains y && !seenRead.contains y &&
             (slebByteLen c <= 2 || reads.getD y 0 <= 1) then
            constLocal := constLocal.insert y (.i32Const c)
    | .i64Const c =>
      if !seenControl && ctrlDepth == 0 then
        if let some (.localSet y) := instrs[k + 1]? then
          if y >= nParams && writes.getD y 0 == 1 && !constLocal.contains y && !seenRead.contains y &&
             (slebByteLen c <= 2 || reads.getD y 0 <= 1) then
            constLocal := constLocal.insert y (.i64Const c)
    | _ => pure ()

  let mut out : Array Instr := Array.mkEmpty instrs.size
  let mut i : Nat := 0
  while i < instrs.size do
    let ins := instrs[i]!
    match ins with
    | .i32Const _ | .i64Const _ =>
      if let some (.localSet y) := instrs[i + 1]? then
        if constLocal.contains y then
          i := i + 2; continue
      out := out.push ins; i := i + 1
    | .localGet p =>
      if let some (.localSet y) := instrs[i + 1]? then
        if copySrc.get? y == some p then
          i := i + 2; continue
      if let some cIns := constLocal.get? p then
        out := out.push cIns
      else
        let target := copySrc.getD p p
        out := out.push (.localGet target)
      i := i + 1
    | .localSet x =>
      if reads.getD x 0 == 0 then
        out := out.push (.simple 0x1a) -- drop
        i := i + 1
      else if x >= nParams && writes.getD x 0 == 1 && reads.getD x 0 == 1 then
        if let some (.localGet y) := instrs[i + 1]? then
          if y == x then
            -- Single-use local immediately consumed on stack: drop both set & get!
            i := i + 2; continue
        out := out.push ins; i := i + 1
      else
        out := out.push ins; i := i + 1
    | .localTee x =>
      if reads.getD x 0 == 0 then
        -- Value stays on stack; dead local store eliminated!
        i := i + 1
      else
        out := out.push ins; i := i + 1
    | other =>
      out := out.push other; i := i + 1
  return { body with instrs := out }

/-- Eliminate unreferenced non-parameter locals and compact local indices. -/
def eliminateUnusedLocals (ft : FuncType) (body : FuncBody) : FuncBody := Id.run do
  let nParams := ft.params.size
  let mut flatLocals : Array ValType := #[]
  for ld in body.locals do
    for _ in [:ld.count] do flatLocals := flatLocals.push ld.valType
  if flatLocals.isEmpty then return body

  let mut used : Std.HashSet Nat := {}
  for ins in body.instrs do
    match ins with
    | .localGet idx | .localSet idx | .localTee idx =>
      if idx >= nParams then used := used.insert idx
    | _ => pure ()

  if used.size == flatLocals.size then return body

  let mut remap : Std.HashMap Nat Nat := {}
  let mut keptTypes : Array ValType := #[]
  for li in [:flatLocals.size] do
    let oldIdx := nParams + li
    if used.contains oldIdx then
      let newIdx := nParams + keptTypes.size
      remap := remap.insert oldIdx newIdx
      keptTypes := keptTypes.push flatLocals[li]!

  -- Re-pack consecutive identical ValTypes into LocalDecl runs
  let mut packed : Array LocalDecl := #[]
  for vt in keptTypes do
    if h : packed.size > 0 then
      let last := packed[packed.size - 1]
      if last.valType == vt then
        packed := packed.set! (packed.size - 1) { last with count := last.count + 1 }
      else
        packed := packed.push { count := 1, valType := vt }
    else
      packed := packed.push { count := 1, valType := vt }

  let newInstrs := body.instrs.map fun ins =>
    match ins with
    | .localGet idx => .localGet (if idx < nParams then idx else remap.getD idx idx)
    | .localSet idx => .localSet (if idx < nParams then idx else remap.getD idx idx)
    | .localTee idx => .localTee (if idx < nParams then idx else remap.getD idx idx)
    | other => other

  return { body with locals := packed, instrs := newInstrs }

/-- Pure single-instruction transition for verifying an inlineable callee body `(safe, hasCfg, depth)`. -/
def inlineCalleeCheckStep (fIdx : Nat) (canUseCfg : Bool)
    (st : Bool × Bool × Nat) (ins : Instr) : Bool × Bool × Nat :=
  let (safe, hasCfg, depth) := st
  if !safe then (false, hasCfg, depth)
  else
    match ins with
    | .block _ | .loop _ | .«if» _ =>
      if !canUseCfg then (false, hasCfg, depth)
      else (true, true, depth + 1)
    | .simple 0x05 => -- else
      if !canUseCfg || depth == 0 then (false, hasCfg, depth)
      else (true, true, depth)
    | .simple 0x0b => -- nested end
      if !canUseCfg || depth == 0 then (false, hasCfg, depth)
      else (true, hasCfg, depth - 1)
    | .br l | .brIf l | .brOnNull l | .brOnNonNull l =>
      if !canUseCfg || l > depth then (false, hasCfg, depth)
      else (true, true, depth)
    | .brTable targets defT =>
      if !canUseCfg || defT > depth || targets.any (· > depth) then (false, hasCfg, depth)
      else (true, true, depth)
    | .gcBrOnCast _ _ l _ _ =>
      if !canUseCfg || l > depth then (false, hasCfg, depth)
      else (true, true, depth)
    | .simple 0x0f => -- return -> rewritten to `br depth` inside wrapper block
      if !canUseCfg then (false, hasCfg, depth)
      else (true, true, depth)
    | .tryLegacy _ | .tryTable _ _ | .catchLegacy _
    | .throw _ | .rethrow _ | .delegate _
    | .simple 0x19 | .simple 0x0a -- catch_all, throw_ref
    | .returnCall _ | .returnCallIndirect _ _ | .callRef _ | .returnCallRef _ =>
      (false, hasCfg, depth)
    | .call c =>
      if c == fIdx then (false, hasCfg, depth) else (true, hasCfg, depth)
    | _ => (true, hasCfg, depth)

/-- Pure callee body eligibility verifier returning `(isSafe, hasCfg)`. -/
def checkInlineCalleeBody (fIdx : Nat) (canUseCfg : Bool) (bodyOps : List Instr) : Bool × Bool :=
  let (safe, hasCfg, depth) := bodyOps.foldl (inlineCalleeCheckStep fIdx canUseCfg) (true, false, 0)
  (safe && depth == 0, hasCfg)

/-- Pure single-instruction rewriter for an inlined callee body: shifts locals by `+ base` and
rewrites `return` (`.simple 0x0f`) at nesting depth `d` to `.br d` targeting the wrapper block. -/
def rewriteInlineInstr (base depth : Nat) (ins : Instr) : Instr × Nat :=
  match ins with
  | .block _ | .loop _ | .«if» _ => (ins, depth + 1)
  | .simple 0x0b => (ins, depth - 1)
  | .simple 0x0f => (.br depth, depth)
  | .localGet l => (.localGet (l + base), depth)
  | .localSet l => (.localSet (l + base), depth)
  | .localTee l => (.localTee (l + base), depth)
  | other => (other, depth)

/-- Pure structural rewriter for an inlined callee's instruction list (`bodyOps`, excluding final `end`). -/
def rewriteInlinedBodyOps (base : Nat) : Nat → List Instr → List Instr
  | _, [] => []
  | depth, ins :: rest =>
    let (ins', depth') := rewriteInlineInstr base depth ins
    ins' :: rewriteInlinedBodyOps base depth' rest

/-- Wrap rewritten callee ops in `block wrapperBt ... end` when `hasCfg = true`. -/
def wrapInlinedBodyOps (base : Nat) (hasCfg : Bool) (wrapperBt : BlockType) (bodyOps : List Instr) : List Instr :=
  let inner := rewriteInlinedBodyOps base 0 bodyOps
  if hasCfg then .block wrapperBt :: inner ++ [.simple 0x0b]
  else inner

/-- Prefix used by LLVM `wasm-ld` when generating trap stubs for mismatched function signatures. -/
def signatureMismatchPrefix : String := "signature_mismatch:"

/-- Predicate checking whether a Wasm symbol/function name is a `wasm-ld` signature-mismatch stub. -/
def isSignatureMismatchName (name : String) : Bool :=
  name.startsWith signatureMismatchPrefix

/-- Pure list filter kernel for `signature_mismatch:` stub detection (proved directly in `Proofs/Tier1Generic.lean`). -/
def filterSignatureMismatchNames (names : List String) : List String :=
  names.filter isSignatureMismatchName

/--
Inspect a linked `WasmModule` (`name` custom section, exports, and imports) for any
`wasm-ld` `signature_mismatch:<fn>` trap stubs. Returns unique stub names in deterministic order.
-/
def findSignatureMismatchStubs (m : WasmModule) : Array String := Id.run do
  let ns := parseNameSection m
  let sortedFuncs := ns.funcNames.toList.toArray.qsort (fun a b => a.1 < b.1)
  let mut candidates : Array String := Array.mkEmpty (sortedFuncs.size + m.exports.size + m.imports.size)
  for (_, nm) in sortedFuncs do
    candidates := candidates.push nm
  for ex in m.exports do
    candidates := candidates.push ex.name
  for imp in m.imports do
    candidates := candidates.push imp.field
  let matched := filterSignatureMismatchNames candidates.toList
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  for s in matched do
    if !seen.contains s then
      seen := seen.insert s
      out := out.push s
  return out

/-- Strip a single leading `_` so Emscripten-style `_foo` matches Wasm `name` section `foo`. -/
def stripSingleLeadingUnderscore (s : String) : String :=
  match s.toList with
  | '_' :: rest => String.ofList rest
  | _ => s

/-- Match a user-supplied function name pattern against a Wasm function/export name. -/
def matchesFuncNamePattern (pat name : String) : Bool :=
  let patStripped := stripSingleLeadingUnderscore pat
  !pat.isEmpty && !patStripped.isEmpty &&
    (name == pat || stripSingleLeadingUnderscore name == patStripped)

/-- Built-in Elastic Linear Stack introspection intrinsic symbol names. -/
def elasticStackIntrinsicNames : Array String := #[
  "__lean_emscripten_elastic_stack_bytes",
  "__lean_emscripten_elastic_stack_limit",
  "__lean_emscripten_elastic_stack_depth"
]

/-- Resolve function indices matching any pattern in `pats` via the `name` section and exports. -/
def resolveFuncIndicesByNames (m : WasmModule) (pats : Array String) : Std.HashSet Nat := Id.run do
  if pats.isEmpty then return {}
  let ns := parseNameSection m
  let mut out : Std.HashSet Nat := {}
  for (fIdx, nm) in ns.funcNames.toList do
    if pats.any (fun p => matchesFuncNamePattern p nm) then
      out := out.insert fIdx
  for ex in m.exports do
    if ex.kind == .func && pats.any (fun p => matchesFuncNamePattern p ex.name) then
      out := out.insert ex.index
  return out

/--
Size-aware function inlining (matching Binaryen's `--inlining`):
- Ultra-tiny multi-caller helpers (≤ 4 ops, 0 locals, ≤ 2 params, straight-line)
- Single-caller non-address-taken helpers (≤ `maxSingleCallerInstrs`, ≤ `maxSingleCallerLocals`,
  optionally including structured `block`/`loop`/`if` CFG when `allowSingleCallerCfg` is true)
  (excluding EH instructions and tail calls `return_call*`).
Returns `(updatedModule, modifiedDefinedFuncIndices)`.
-/
def inlineSmallFunctionsTracked (m : WasmModule) (maxSingleCallerInstrs : Nat := 28)
    (allowSingleCallerCfg : Bool := true) (maxSingleCallerLocals : Nat := 24)
    (maxCallerInstrs : Nat := 8000) (maxCallerLocals : Nat := 128)
    (noInlineFuncs : Std.HashSet Nat := {}) : WasmModule × Std.HashSet Nat := Id.run do
  let nImp := m.numImportedFuncs
  let isZeroable : ValType → Bool
    | .i32 | .i64 | .f32 | .f64 => true
    | _ => false
  let zeroInstrFor : ValType → Instr
    | .i32 => .i32Const 0
    | .i64 => .i64Const 0
    | .f32 => .f32Const 0
    | .f64 => .f64Const 0
    | _ => .i32Const 0

  -- Count direct call sites and identify address-taken / exported functions
  let mut callCount : Std.HashMap Nat Nat := {}
  let mut addrTaken : Std.HashSet Nat := {}
  for ex in m.exports do
    if ex.kind == .func then addrTaken := addrTaken.insert ex.index
  if let some s := m.start then addrTaken := addrTaken.insert s
  for el in m.elements do
    if let .activeFuncs _ fidxs := el then
      for f in fidxs do addrTaken := addrTaken.insert f
  for g in m.globals do
    for ins in g.init do
      if let .refFunc f := ins then addrTaken := addrTaken.insert f
  for body in m.codes do
    for ins in body.instrs do
      match ins with
      | .call c | .returnCall c => callCount := callCount.insert c (callCount.getD c 0 + 1)
      | .refFunc f => addrTaken := addrTaken.insert f
      | _ => pure ()

  let mut exportedFuncs : Std.HashSet Nat := {}
  for ex in m.exports do
    if ex.kind == .func then exportedFuncs := exportedFuncs.insert ex.index
  if let some s := m.start then exportedFuncs := exportedFuncs.insert s

  -- Identify safe candidates: `(ft, body, hasCfg, numBodyLocals)`
  let mut inlineable : Std.HashMap Nat (FuncType × FuncBody × Bool × Nat) := {}
  for ci in [:m.codes.size] do
    let fIdx := nImp + ci
    if exportedFuncs.contains fIdx || noInlineFuncs.contains fIdx then continue
    let body := m.codes[ci]!
    if body.instrs.size == 0 then continue
    match body.instrs[body.instrs.size - 1]! with
    | .simple 0x0b => pure ()
    | _ => continue
    let bodyOps := body.instrs.size - 1 -- excluding final `end`
    let isSingleCaller := !addrTaken.contains fIdx && callCount.getD fIdx 0 == 1
    let some ft := m.getFunctionType? fIdx | continue
    let numBodyLocals := body.locals.foldl (fun acc ld => acc + ld.count) 0
    let isUltraTiny := bodyOps <= 4 && body.locals.isEmpty && ft.params.size <= 2
    if !isUltraTiny && !(isSingleCaller && bodyOps <= maxSingleCallerInstrs && numBodyLocals <= maxSingleCallerLocals) then
      continue
    if ft.results.size > 1 then continue
    if !ft.params.all isZeroable || !body.locals.all (fun ld => isZeroable ld.valType) then continue
    let canUseCfg := allowSingleCallerCfg && isSingleCaller
    let (isSafe, hasCfg) := checkInlineCalleeBody fIdx canUseCfg (body.instrs.extract 0 bodyOps).toList
    if isSafe then
      inlineable := inlineable.insert fIdx (ft, body, hasCfg, numBodyLocals)

  if inlineable.isEmpty then return (m, {})

  let mut modified : Std.HashSet Nat := {}
  let mut newCodes : Array FuncBody := Array.mkEmpty m.codes.size
  for ci in [:m.codes.size] do
    let callerIdx := nImp + ci
    let body := m.codes[ci]!
    let hasCandidate := body.instrs.any fun ins =>
      match ins with | .call c => c != callerIdx && inlineable.contains c | _ => false
    if !hasCandidate then
      newCodes := newCodes.push body
    else
      let callerFt := m.getFunctionType? callerIdx |>.getD { params := #[], results := #[] }
      let mut flatLocs : Array ValType := #[]
      for ld in body.locals do
        for _ in [:ld.count] do flatLocs := flatLocs.push ld.valType
      let mut nextLocal := callerFt.params.size + flatLocs.size
      let mut out : Array Instr := Array.mkEmpty body.instrs.size
      let mut inlinedCount : Nat := 0
      -- Track loop nesting in `caller`: outside any `loop`, freshly allocated locals are
      -- guaranteed zero by Wasm function entry and can execute at most once per activation.
      let mut blockIsLoop : Array Bool := #[]
      let mut loopDepth : Nat := 0
      for ins in body.instrs do
        match ins with
        | .loop _ =>
          blockIsLoop := blockIsLoop.push true
          loopDepth := loopDepth + 1
          out := out.push ins
        | .block _ | .«if» _ | .tryLegacy _ | .tryTable _ _ =>
          blockIsLoop := blockIsLoop.push false
          out := out.push ins
        | .simple 0x0b | .delegate _ =>
          if h : blockIsLoop.size > 0 then
            if blockIsLoop[blockIsLoop.size - 1] then loopDepth := loopDepth - 1
            blockIsLoop := blockIsLoop.pop
          out := out.push ins
        | .call callee =>
          if callee != callerIdx && inlinedCount < 64 then
            if let some (cft, cbody, hasCfg, cbodyLocals) := inlineable.get? callee then
              if out.size + cbody.instrs.size <= maxCallerInstrs &&
                 nextLocal + cft.params.size + cbodyLocals <= maxCallerLocals then
                let base := nextLocal
                for pt in cft.params do
                  flatLocs := flatLocs.push pt
                  nextLocal := nextLocal + 1
                let mut nonParamLocals : Array (Nat × ValType) := #[]
                for ld in cbody.locals do
                  for _ in [:ld.count] do
                    flatLocs := flatLocs.push ld.valType
                    nonParamLocals := nonParamLocals.push (nextLocal, ld.valType)
                    nextLocal := nextLocal + 1
                for pi in (List.range cft.params.size).reverse do
                  out := out.push (.localSet (base + pi))
                if loopDepth > 0 then
                  for (lIdx, lVt) in nonParamLocals do
                    out := out.push (zeroInstrFor lVt) |>.push (.localSet lIdx)
                let wrapperBt : BlockType :=
                  match cft.results[0]? with
                  | some vt => .valType vt
                  | none => .empty
                let inlinedOps := wrapInlinedBodyOps base hasCfg wrapperBt (cbody.instrs.extract 0 (cbody.instrs.size - 1)).toList
                for op in inlinedOps do
                  out := out.push op
                inlinedCount := inlinedCount + 1
                continue
          out := out.push ins
        | _ => out := out.push ins
      if inlinedCount > 0 then modified := modified.insert ci
      newCodes := newCodes.push { body with locals := packLocalDecls flatLocs, instrs := out }

  return ({ m with codes := newCodes }, modified)

/-- Safe leaf/structured-CFG small-function inliner (`-O2`/`-O3`/`-Os`/`-Oz`). -/
def inlineSmallFunctions (m : WasmModule) (maxCalleeInstrs : Nat := 28) : WasmModule :=
  (inlineSmallFunctionsTracked m maxCalleeInstrs).1

/-- Remap function indices inside the `name` custom section (if present) so `--emit-symbol-map` stays 1:1 accurate. -/
private def remapNameSection (m : WasmModule) (mapFunc : Nat → Option Nat) : Array CustomSection := Id.run do
  if !m.customSections.any (fun cs => cs.name == "name") then
    return m.customSections
  let ns := parseNameSection m
  let sorted := ns.funcNames.toList.toArray.qsort fun a b => a.1 < b.1
  let mut newFuncNames : Std.HashMap Nat String := {}
  for (oldIdx, nm) in sorted do
    if let some newIdx := mapFunc oldIdx then
      if !newFuncNames.contains newIdx then
        newFuncNames := newFuncNames.insert newIdx nm
  let newPayload := encodeNameSectionPayload { ns with funcNames := newFuncNames }
  return m.customSections.map fun cs =>
    if cs.name == "name" then { cs with payload := newPayload } else cs

/-- Reachable defined-function garbage collector (structured across ALL 8 ElemSegment forms, #29). -/
def gcDeadFunctions (m : WasmModule) : WasmModule := Id.run do
  let nImp := m.numImportedFuncs
  let mut roots : Std.HashSet Nat := {}
  for ex in m.exports do
    if ex.kind == .func then roots := roots.insert ex.index
  if let some s := m.start then roots := roots.insert s
  for el in m.elements do
    for f in el.collectFuncIndices do roots := roots.insert f
  for g in m.globals do
    for ins in g.init do
      if let .refFunc f := ins then roots := roots.insert f
  for tiOpt in m.tableInitExprs do
    if let some expr := tiOpt then
      for ins in expr do
        if let .refFunc f := ins then roots := roots.insert f

  -- BFS/DFS transitive closure over defined functions
  let mut live : Std.HashSet Nat := roots
  let mut work : Array Nat := roots.toList.toArray
  while !work.isEmpty do
    let f := work.back!
    work := work.pop
    if f >= nImp then
      if let some body := m.codes[f - nImp]? then
        for ins in body.instrs do
          let targetOpt : Option Nat := match ins with
            | .call c | .returnCall c | .refFunc c => some c
            | _ => none
          if let some t := targetOpt then
            if !live.contains t then
              live := live.insert t
              work := work.push t

  -- Build compaction map for defined functions
  let mut remap : Std.HashMap Nat Nat := {}
  let mut newFuncTypes : Array Nat := #[]
  let mut newCodes : Array FuncBody := #[]
  for ci in [:m.codes.size] do
    let oldIdx := nImp + ci
    if live.contains oldIdx then
      let newIdx := nImp + newCodes.size
      remap := remap.insert oldIdx newIdx
      newFuncTypes := newFuncTypes.push m.funcTypes[ci]!
      newCodes := newCodes.push m.codes[ci]!

  if newCodes.size == m.codes.size then return m

  let mapF (f : Nat) : Nat := if f < nImp then f else remap.getD f f
  let mapFOpt (f : Nat) : Option Nat := if f < nImp then some f else remap.get? f
  let mapInstr (ins : Instr) : Instr := match ins with
    | .call f => .call (mapF f)
    | .returnCall f => .returnCall (mapF f)
    | .refFunc f => .refFunc (mapF f)
    | other => other

  let finalCodes := newCodes.map fun b => { b with instrs := b.instrs.map mapInstr }
  let newExports := m.exports.map fun ex => if ex.kind == .func then { ex with index := mapF ex.index } else ex
  let newStart := m.start.map mapF
  let newGlobals := m.globals.map fun g => { g with init := g.init.map mapInstr }
  let newTableInitExprs := m.tableInitExprs.map fun exprOpt => exprOpt.map (·.map mapInstr)
  let newElems := m.elements.map fun el => el.mapAll mapInstr mapF
  let newCustom := remapNameSection m mapFOpt

  return {
    m with
    funcTypes := newFuncTypes
    codes := finalCodes
    exports := newExports
    start := newStart
    tableInitExprs := newTableInitExprs
    globals := newGlobals
    elements := newElems
    customSections := newCustom
  }

/--
Single round of Binaryen-style `--merge-functions`: deduplicates non-exported, non-`ref.func`
defined functions with identical type index, local declarations, and encoded instruction stream,
compacting function indices and remapping all references + the `name` custom section.
Note: functions appearing in `elem` (indirect call table) CAN safely merge because C function
pointer identity in Wasm is the distinct table slot index in `elem`, NOT the Wasm function index;
two distinct slots pointing to the same canonical function preserve pointer inequality AND
`call_indirect` type checks. Exported functions, `start`, and direct `ref.func` remain pinned.
-/
private def mergeDuplicateFunctionsOnce (m : WasmModule) (extraPinned : Std.HashSet Nat := {}) : WasmModule × Bool := Id.run do
  let nImp := m.numImportedFuncs

  -- Pin exports, start, direct `ref.func` (funcref equality), and caller-specified pinned functions; `elem` slots preserve C ptr identity!
  let mut pinned : Std.HashSet Nat := extraPinned
  for ex in m.exports do
    if ex.kind == .func then pinned := pinned.insert ex.index
  if let some s := m.start then pinned := pinned.insert s
  for g in m.globals do
    for ins in g.init do
      if let .refFunc f := ins then pinned := pinned.insert f
  for body in m.codes do
    for ins in body.instrs do
      if let .refFunc f := ins then pinned := pinned.insert f

  -- Fast canonical bytes + FNV-1a UInt64 hash per mergeable function (no hex string bloat on large modules)
  let bodyKeyBytes (tidx : Nat) (b : FuncBody) : ByteArray × UInt64 := Id.run do
    let ba := encodeInstrs ByteArray.empty b.instrs
    -- Mix typeIdx and locals into hash
    let mut h : UInt64 := 14695981039346656037
    h := (h ^^^ tidx.toUInt64) * 1099511628211
    h := (h ^^^ b.locals.size.toUInt64) * 1099511628211
    for ld in b.locals do
      h := (h ^^^ ld.count.toUInt64) * 1099511628211
      h := (h ^^^ ld.valType.toByte.toUInt64) * 1099511628211
    h := (h ^^^ ba.size.toUInt64) * 1099511628211
    for bi in [:ba.size] do
      h := (h ^^^ ba[bi]!.toUInt64) * 1099511628211
    return (ba, h)

  let mut buckets : Std.HashMap UInt64 (Array (Nat × Nat × Array LocalDecl × ByteArray)) := {}
  let mut repOf : Std.HashMap Nat Nat := {}  -- oldFuncIdx -> surviving oldFuncIdx
  let mut keepMask : Array Bool := Array.mkEmpty m.codes.size
  let mut anyMerged := false

  for ci in [:m.codes.size] do
    let oldIdx := nImp + ci
    if pinned.contains oldIdx then
      repOf := repOf.insert oldIdx oldIdx
      keepMask := keepMask.push true
    else
      let tidx := m.funcTypes[ci]!
      let body := m.codes[ci]!
      let (rawBytes, h) := bodyKeyBytes tidx body
      let cands := buckets.getD h #[]
      let mut foundRep : Option Nat := none
      for (candIdx, candTidx, candLocals, candBytes) in cands do
        if candTidx == tidx && candLocals == body.locals && candBytes == rawBytes then
          foundRep := some candIdx
          break
      match foundRep with
      | some repIdx =>
        repOf := repOf.insert oldIdx repIdx
        keepMask := keepMask.push false
        anyMerged := true
      | none =>
        buckets := buckets.insert h (cands.push (oldIdx, tidx, body.locals, rawBytes))
        repOf := repOf.insert oldIdx oldIdx
        keepMask := keepMask.push true

  if !anyMerged then return (m, false)

  -- Compact surviving defined functions
  let mut compactMap : Std.HashMap Nat Nat := {}
  let mut newFuncTypes : Array Nat := #[]
  let mut newCodes : Array FuncBody := #[]
  for ci in [:m.codes.size] do
    let oldIdx := nImp + ci
    if keepMask[ci]! then
      let newIdx := nImp + newCodes.size
      compactMap := compactMap.insert oldIdx newIdx
      newFuncTypes := newFuncTypes.push m.funcTypes[ci]!
      newCodes := newCodes.push m.codes[ci]!

  let mapF (f : Nat) : Nat :=
    if f < nImp then f
    else
      let rep := repOf.getD f f
      compactMap.getD rep rep
  let mapFOpt (f : Nat) : Option Nat :=
    if f < nImp then some f
    else compactMap.get? f
  let mapInstr (ins : Instr) : Instr := match ins with
    | .call f => .call (mapF f)
    | .returnCall f => .returnCall (mapF f)
    | .refFunc f => .refFunc (mapF f)
    | other => other

  let finalCodes := newCodes.map fun b => { b with instrs := b.instrs.map mapInstr }
  let newExports := m.exports.map fun ex => if ex.kind == .func then { ex with index := mapF ex.index } else ex
  let newStart := m.start.map mapF
  let newGlobals := m.globals.map fun g => { g with init := g.init.map mapInstr }
  let newTableInitExprs := m.tableInitExprs.map fun exprOpt => exprOpt.map (·.map mapInstr)
  let newElems := m.elements.map fun el => el.mapAll mapInstr mapF
  let newCustom := remapNameSection m mapFOpt

  return ({
    m with
    funcTypes := newFuncTypes
    codes := finalCodes
    exports := newExports
    start := newStart
    tableInitExprs := newTableInitExprs
    globals := newGlobals
    elements := newElems
    customSections := newCustom
  }, true)

/--
Binaryen-style `--merge-functions` pass iterated to a fixed point (up to 3 rounds),
cascading newly-identical callers after their callees are unified.
-/
def mergeDuplicateFunctions (m : WasmModule) (pinnedNames : Array String := #[]) : WasmModule := Id.run do
  let mut cur := m
  for _ in [:3] do
    let extraPinned := resolveFuncIndicesByNames cur pinnedNames
    let (next, changed) := mergeDuplicateFunctionsOnce cur extraPinned
    cur := next
    if !changed then break
  return cur

/-- Pure check: is linear byte address `addr` covered by any earlier active data segment range `[lo, hi)`? (`#42`) -/
def addrCoveredByEarlierRanges (earlierRanges : List (Nat × Nat)) (addr : Nat) : Bool :=
  earlierRanges.any fun (lo, hi) => lo ≤ addr && addr < hi

/-- Pure check: can a zero byte at `addr` safely be trimmed under `--zero-filled-memory` without changing memory? (`#42`) -/
def canTrimActiveZeroByte (earlierRanges : List (Nat × Nat)) (addr : Nat) (byte : UInt8) : Bool :=
  byte == 0 && !addrCoveredByEarlierRanges earlierRanges addr

/-- Trim leading/trailing zero bytes from an active data segment at `baseAddr`, preserving any zero byte
that overlaps an earlier active segment on the same memory (`#42`). -/
def trimActiveSegmentBounds (earlierRanges : List (Nat × Nat)) (baseAddr : Nat) (data : ByteArray) : Nat × Nat := Id.run do
  let mut start := 0
  while start < data.size do
    match data[start]? with
    | some b =>
      if canTrimActiveZeroByte earlierRanges (baseAddr + start) b then
        start := start + 1
      else break
    | none => break
  let mut stop := data.size
  while stop > start do
    match data[stop - 1]? with
    | some b =>
      if canTrimActiveZeroByte earlierRanges (baseAddr + (stop - 1)) b then
        stop := stop - 1
      else break
    | none => break
  return (start, stop)

/-- Trim leading and trailing zero bytes from active data segments (`--zero-filled-memory`),
while preserving any zero byte that overwrites an earlier active data segment on the same memory (`#42`). -/
def trimZeroDataSegments (m : WasmModule) : WasmModule := Id.run do
  let hasPassive := m.datas.any DataSegment.isPassive
  let mut newDatas : Array DataSegment := #[]
  -- Per-memory list of earlier active segment intervals `[lo, hi)` and whether an unknown-offset active segment occurred earlier
  let mut earlierByMem : Std.HashMap Nat (List (Nat × Nat)) := {}
  let mut unknownEarlierByMem : Std.HashSet Nat := {}
  for seg in m.datas do
    if seg.isPassive then
      newDatas := newDatas.push seg
    else
      let memIdx := seg.memIdx
      let hasUnknown := unknownEarlierByMem.contains memIdx
      let earlier := earlierByMem.getD memIdx []
      match seg.offsetExpr with
      | some #[.i32Const baseOff, .simple 0x0b] =>
        let baseNat := if baseOff >= 0 then baseOff.toNat else (Int32.ofInt baseOff).toUInt32.toNat
        if hasUnknown then
          newDatas := newDatas.push seg
        else
          let (start, stop) := trimActiveSegmentBounds earlier baseNat seg.data
          if start < stop then
            let trimmed := seg.data.extract start stop
            newDatas := newDatas.push {
              seg with
              offsetExpr := some #[.i32Const (baseOff + start), .simple 0x0b]
              data := trimmed
            }
          else if hasPassive then
            newDatas := newDatas.push { seg with data := ByteArray.empty }
        earlierByMem := earlierByMem.insert memIdx ((baseNat, baseNat + seg.data.size) :: earlier)
      | some #[.i64Const baseOff, .simple 0x0b] =>
        let baseNat := if baseOff >= 0 then baseOff.toNat else (Int64.ofInt baseOff).toUInt64.toNat
        if hasUnknown then
          newDatas := newDatas.push seg
        else
          let (start, stop) := trimActiveSegmentBounds earlier baseNat seg.data
          if start < stop then
            let trimmed := seg.data.extract start stop
            newDatas := newDatas.push {
              seg with
              offsetExpr := some #[.i64Const (baseOff + start), .simple 0x0b]
              data := trimmed
            }
          else if hasPassive then
            newDatas := newDatas.push { seg with data := ByteArray.empty }
        earlierByMem := earlierByMem.insert memIdx ((baseNat, baseNat + seg.data.size) :: earlier)
      | _ =>
        unknownEarlierByMem := unknownEarlierByMem.insert memIdx
        newDatas := newDatas.push seg
  return { m with datas := newDatas }

/-- Strip custom sections per `WasmOptOptions` (`--strip-debug`, `--strip-dwarf`, `--strip-producers`, `--strip-target-features`). -/
def stripOptSections (m : WasmModule) (opts : WasmOptOptions) : WasmModule :=
  let kept := m.customSections.filter fun cs =>
    if opts.stripDebug && (cs.name == "name" || cs.name.startsWith ".debug_") then false
    else if opts.stripDwarf && cs.name.startsWith ".debug_" then false
    else if opts.stripProducers && cs.name == "producers" then false
    else if opts.stripTargetFeatures && cs.name == "target_features" then false
    else true
  { m with customSections := kept }

/--
Minify Wasm import field names, export names, and optionally import module names
(mirrors `wasm-opt --minify-imports[-and-exports[-and-modules]]`).
-/
def minifyImportsAndExports (m : WasmModule) (minImports minExports minModules : Bool)
    : WasmModule × MinifyMapping := Id.run do
  let mut mapping : MinifyMapping := {}
  let mut modMap : Std.HashMap String String := {}
  let mut modCounter := 0
  let mut impCounter := 0
  let mut newImports : Array Import := Array.mkEmpty m.imports.size

  for imp in m.imports do
    let mut newMod := imp.module
    if minModules then
      match modMap.get? imp.module with
      | some existing => newMod := existing
      | none =>
        let short := shortIdent modCounter
        modCounter := modCounter + 1
        modMap := modMap.insert imp.module short
        mapping := { mapping with modules := mapping.modules.push (imp.module, short) }
        newMod := short
    let mut newField := imp.field
    if minImports then
      newField := shortIdent impCounter
      impCounter := impCounter + 1
      mapping := { mapping with imports := mapping.imports.push (imp.module, imp.field, newField) }
    newImports := newImports.push { imp with module := newMod, field := newField }

  let mut expCounter := 0
  let mut newExports : Array Export := Array.mkEmpty m.exports.size
  for exp in m.exports do
    if minExports then
      let short := shortIdent expCounter
      expCounter := expCounter + 1
      mapping := { mapping with exports := mapping.exports.push (exp.name, short) }
      newExports := newExports.push { exp with name := short }
    else
      newExports := newExports.push exp

  return ({ m with imports := newImports, exports := newExports }, mapping)

/-- Shift all defined function indices `>= threshold` by `+delta` across the entire module. -/
private def shiftFuncIndices (m : WasmModule) (threshold delta : Nat) : WasmModule :=
  let shift (idx : Nat) : Nat := if idx >= threshold then idx + delta else idx
  let shiftInstr (ins : Instr) : Instr :=
    match ins with
    | .call f => .call (shift f)
    | .returnCall f => .returnCall (shift f)
    | .refFunc f => .refFunc (shift f)
    | other => other
  let newExports := m.exports.map fun ex =>
    if ex.kind == .func then { ex with index := shift ex.index } else ex
  let newStart := m.start.map shift
  let newGlobals := m.globals.map fun g => { g with init := g.init.map shiftInstr }
  let newTableInitExprs := m.tableInitExprs.map fun exprOpt => exprOpt.map (·.map shiftInstr)
  let newElements := m.elements.map fun el => el.mapAll shiftInstr shift
  let newCodes := m.codes.map fun body => { body with instrs := body.instrs.map shiftInstr }
  let newCustom := remapNameSection m (fun idx => some (shift idx))
  { m with exports := newExports, start := newStart, tableInitExprs := newTableInitExprs, globals := newGlobals, elements := newElements, codes := newCodes, customSections := newCustom }

/-- Append a function import `(modName, fieldName, ft)` and shift all existing defined function indices by +1. -/
private def appendFuncImport (m : WasmModule) (modName fieldName : String) (ft : FuncType) : WasmModule × Nat :=
  let (m1, tidx) := m.internFuncType ft
  let newImpIdx := m1.numImportedFuncs
  let m2 := shiftFuncIndices m1 newImpIdx 1
  let m3 := { m2 with imports := m2.imports.push { module := modName, field := fieldName, desc := .func tidx } }
  (m3, newImpIdx)

/-- Convert unsigned 32-bit `Nat` to signed `i32` `Int` for valid SLEB32 encoding. -/
private def safeHeapU32ToI32 (n : Nat) : Int :=
  let v := n % 0x100000000
  if v >= 0x80000000 then Int.ofNat v - 0x100000000 else Int.ofNat v

/-- Convert unsigned 64-bit `Nat` to signed `i64` `Int` for valid SLEB64 encoding. -/
private def safeHeapU64ToI64 (n : Nat) : Int :=
  let v := n % 0x10000000000000000
  if v >= 0x8000000000000000 then Int.ofNat v - 0x10000000000000000 else Int.ofNat v

/-- Classify a `0xfe` atomic load/store sub-opcode `(accessBytes, storeValType?)` for `SAFE_HEAP`. -/
def atomicMemSafeHeapInfo? (sub : Nat) : Option (Nat × Option ValType) :=
  match sub with
  | 0x10 => some (4, none)         -- i32.atomic.load
  | 0x11 => some (8, none)         -- i64.atomic.load
  | 0x12 => some (1, none)         -- i32.atomic.load8_u
  | 0x13 => some (2, none)         -- i32.atomic.load16_u
  | 0x14 => some (1, none)         -- i64.atomic.load8_u
  | 0x15 => some (2, none)         -- i64.atomic.load16_u
  | 0x16 => some (4, none)         -- i64.atomic.load32_u
  | 0x17 => some (4, some .i32)    -- i32.atomic.store
  | 0x18 => some (8, some .i64)    -- i64.atomic.store
  | 0x19 => some (1, some .i32)    -- i32.atomic.store8
  | 0x1a => some (2, some .i32)    -- i32.atomic.store16
  | 0x1b => some (1, some .i64)    -- i64.atomic.store8
  | 0x1c => some (2, some .i64)    -- i64.atomic.store16
  | 0x1d => some (4, some .i64)    -- i64.atomic.store32
  | _ => none

/-- Classify a `0xfd` SIMD `simdMem` sub-opcode `(accessBytes, isStore)` for `SAFE_HEAP`. -/
def simdMemSafeHeapInfo? (sub : Nat) : Option (Nat × Bool) :=
  match sub with
  | 0 => some (16, false)          -- v128.load
  | 1 | 2 | 3 | 4 | 5 | 6 => some (8, false) -- v128.load8x8/16x4/32x2
  | 7 => some (1, false)           -- v128.load8_splat
  | 8 => some (2, false)           -- v128.load16_splat
  | 9 | 92 => some (4, false)      -- v128.load32_splat / v128.load32_zero
  | 10 | 93 => some (8, false)     -- v128.load64_splat / v128.load64_zero
  | 11 => some (16, true)          -- v128.store
  | _ => none

/--
Exact mathematical address-safety predicate checked by `applySafeHeapPass`'s `safe_check` helper
for both Wasm32 (`is64 = false`, widened to `i64` so 4GB = 65536 pages never wraps!) and
Memory64 (`is64 = true`, full 64-bit unsigned wraparound + bounds + null + alignment checks).
Returns `(segfaultOk, alignOk)`. Directly proved in `Proofs/WasmPassValidators.lean`.
-/
def safeHeapAddrCheck (is64 : Bool) (ptr offset bytes alignMask memPages : Nat) : Bool × Bool :=
  let modPow := if is64 then 2 ^ 64 else 2 ^ 32
  let p := ptr % modPow
  let o := offset % modPow
  let b := bytes % modPow
  let memBytes := memPages * 65536
  let segfault :=
    if is64 then
      let ea := (p + o) % modPow
      let endAddr := (ea + b) % modPow
      (ea < p) || (ea == 0) || (endAddr > memBytes) || (endAddr < ea)
    else
      let ea := p + o
      (ea == 0) || (ea + b > memBytes)
  let eaForAlign := (p + o) % modPow
  let alignfault := (eaForAlign &&& (alignMask % modPow)) != 0
  (!segfault, !alignfault)

/-- Build `safe_check` helper function body for Wasm32 (`mem0Is64 = false`) or Memory64 (`mem0Is64 = true`). -/
def buildSafeHeapCheckBody (mem0Is64 : Bool) (segfaultIdx alignfaultIdx : Nat) : FuncType × FuncBody :=
  if mem0Is64 then
    let ft : FuncType := { params := #[.i64, .i64, .i64, .i64], results := #[.i64] }
    -- local 4: i64 (ea), local 5: i64 (end = ea + bytes)
    let instrs : Array Instr := #[
      .localGet 0, .localGet 1, .simple 0x7c, .localTee 4, -- ea = ptr + offset
      .localGet 0, .simple 0x54,                           -- i64.lt_u (wraparound)
      .localGet 4, .simple 0x50,                           -- i64.eqz (null)
      .simple 0x72,                                        -- i32.or
      .«if» .empty, .call segfaultIdx, .simple 0x0b,
      .localGet 4, .localGet 2, .simple 0x7c, .localTee 5, -- end = ea + bytes
      .memorySize 0, .i64Const 16, .simple 0x86, .simple 0x56, -- end > (memory.size << 16)
      .localGet 5, .localGet 4, .simple 0x54,              -- end < ea (u64 wraparound)
      .simple 0x72,
      .«if» .empty, .call segfaultIdx, .simple 0x0b,
      .localGet 4, .localGet 3, .simple 0x83, .simple 0x50, .simple 0x45, -- (ea & alignMask) != 0
      .«if» .empty, .call alignfaultIdx, .simple 0x0b,
      .localGet 4, .simple 0x0b
    ]
    (ft, { locals := #[{ count := 2, valType := .i64 }], instrs := instrs })
  else
    let ft : FuncType := { params := #[.i32, .i32, .i32, .i32], results := #[.i32] }
    -- local 4: i64 (ea64 = zext(ptr) + zext(offset)), local 5: i32 (ea32)
    -- Using i64 prevents `memory.size << 16` from overflowing i32 to 0 at 4GB (65536 pages)!
    let instrs : Array Instr := #[
      .localGet 0, .simple 0xad, .localGet 1, .simple 0xad, .simple 0x7c, .localTee 4,
      .simple 0x50,                                        -- ea64 == 0
      .localGet 4, .localGet 2, .simple 0xad, .simple 0x7c,
      .memorySize 0, .simple 0xad, .i64Const 16, .simple 0x86, .simple 0x56, -- ea64 + bytes > memBytes
      .simple 0x72,                                        -- i32.or
      .«if» .empty, .call segfaultIdx, .simple 0x0b,
      .localGet 4, .simple 0xa7, .localTee 5,              -- ea32 = i32.wrap_i64(ea64)
      .localGet 3, .simple 0x71, .simple 0x45, .simple 0x45, -- (ea32 & alignMask) != 0
      .«if» .empty, .call alignfaultIdx, .simple 0x0b,
      .localGet 5, .simple 0x0b
    ]
    (ft, { locals := #[{ count := 1, valType := .i64 }, { count := 1, valType := .i32 }], instrs := instrs })

/--
Pure Lean `--safe-heap` instrumentation pass (supports BOTH Wasm32 and Memory64 `#25127`,
4GB-safe Wasm32 bounds, plus Wasm atomic `0xfe` and SIMD `0xfd` loads/stores `#22279`):
Instruments loads and stores on memory 0 with arbitrary `MemArg.offset`, validating non-null
pointer, upper memory bounds (including wraparound overflow), and alignment via imported
`segfault()` and `alignfault()` callbacks (auto-injected if missing).
-/
def applySafeHeapPass (m : WasmModule) : WasmModule := Id.run do
  let hasMem := !m.memories.isEmpty || m.imports.any fun imp => imp.desc.kind == .memory
  if !hasMem then return m
  let mem0Is64 := (m.getMemoryLimits? 0).map (·.is64) |>.getD false

  let findImport (mod : WasmModule) (name : String) : Option Nat := Id.run do
    let mut fi := 0
    for imp in mod.imports do
      if imp.desc.kind == .func then
        if imp.field == name then return some fi
        fi := fi + 1
    return none

  let mut curMod := m
  let mut segfaultIdx : Nat := 0
  match findImport curMod "segfault" with
  | some idx => segfaultIdx := idx
  | none =>
    let (m', idx) := appendFuncImport curMod "env" "segfault" { params := #[], results := #[] }
    curMod := m'
    segfaultIdx := idx
  let mut alignfaultIdx : Nat := 0
  match findImport curMod "alignfault" with
  | some idx => alignfaultIdx := idx
  | none =>
    let (m', idx) := appendFuncImport curMod "env" "alignfault" { params := #[], results := #[] }
    curMod := m'
    alignfaultIdx := idx

  let (chkFt, chkBody) := buildSafeHeapCheckBody mem0Is64 segfaultIdx alignfaultIdx
  let (mod1, chkTidx) := curMod.internFuncType chkFt
  let chkFnIdx := mod1.numImportedFuncs + mod1.funcTypes.size
  let pushConst (out : Array Instr) (n : Nat) : Array Instr :=
    if mem0Is64 then out.push (.i64Const (safeHeapU64ToI64 n))
    else out.push (.i32Const (safeHeapU32ToI32 n))
  let emitCheckCall (out : Array Instr) (offset bytes align : Nat) : Array Instr :=
    let alignBytes := min bytes (1 <<< (min align 4))
    let alignMask := if alignBytes > 1 then alignBytes - 1 else 0
    pushConst (pushConst (pushConst out offset) bytes) alignMask |>.push (.call chkFnIdx)

  let nImp := mod1.numImportedFuncs
  let mut newCodes : Array FuncBody := Array.mkEmpty mod1.codes.size
  for ci in [:mod1.codes.size] do
    let body := mod1.codes.getD ci default
    let ft := mod1.getFunctionType? (nImp + ci) |>.getD { params := #[], results := #[] }
    let hasScalarStore := body.instrs.any fun ins =>
      match ins with
      | .memOp op ma => ma.memIdx.getD 0 == 0 && op >= 0x36 && op <= 0x3e
      | .atomicMem sub ma => ma.memIdx.getD 0 == 0 && match atomicMemSafeHeapInfo? sub with | some (_, some _) => true | _ => false
      | _ => false
    let hasV128Store := body.instrs.any fun ins =>
      match ins with
      | .simdMem sub ma => ma.memIdx.getD 0 == 0 && sub == 11
      | _ => false

    let baseScr := totalLocalCount ft body
    let scrI32 := baseScr
    let scrI64 := baseScr + 1
    let scrF32 := baseScr + 2
    let scrF64 := baseScr + 3
    let scrV128 := if hasScalarStore then baseScr + 4 else baseScr

    let mut out : Array Instr := Array.mkEmpty body.instrs.size
    for ins in body.instrs do
      match ins with
      | .memOp op ma =>
        if ma.memIdx.getD 0 == 0 && op >= 0x28 && op <= 0x35 then
          out := emitCheckCall out ma.offset (memOpAccessBytes op) ma.align
            |>.push (.memOp op { align := ma.align, offset := 0, memIdx := ma.memIdx })
        else if ma.memIdx.getD 0 == 0 then
          if let some svt := storeValType? op then
            let scr := match svt with | .i32 => scrI32 | .i64 => scrI64 | .f32 => scrF32 | _ => scrF64
            out := emitCheckCall (out.push (.localSet scr)) ma.offset (memOpAccessBytes op) ma.align
              |>.push (.localGet scr)
              |>.push (.memOp op { align := ma.align, offset := 0, memIdx := ma.memIdx })
          else
            out := out.push ins
        else
          out := out.push ins
      | .atomicMem sub ma =>
        if ma.memIdx.getD 0 == 0 then
          match atomicMemSafeHeapInfo? sub with
          | some (bytes, none) =>
            out := emitCheckCall out ma.offset bytes ma.align
              |>.push (.atomicMem sub { align := ma.align, offset := 0, memIdx := ma.memIdx })
          | some (bytes, some svt) =>
            let scr := match svt with | .i32 => scrI32 | _ => scrI64
            out := emitCheckCall (out.push (.localSet scr)) ma.offset bytes ma.align
              |>.push (.localGet scr)
              |>.push (.atomicMem sub { align := ma.align, offset := 0, memIdx := ma.memIdx })
          | none => out := out.push ins
        else
          out := out.push ins
      | .simdMem sub ma =>
        if ma.memIdx.getD 0 == 0 then
          match simdMemSafeHeapInfo? sub with
          | some (bytes, false) =>
            out := emitCheckCall out ma.offset bytes ma.align
              |>.push (.simdMem sub { align := ma.align, offset := 0, memIdx := ma.memIdx })
          | some (bytes, true) =>
            out := emitCheckCall (out.push (.localSet scrV128)) ma.offset bytes ma.align
              |>.push (.localGet scrV128)
              |>.push (.simdMem sub { align := ma.align, offset := 0, memIdx := ma.memIdx })
          | none => out := out.push ins
        else
          out := out.push ins
      | _ => out := out.push ins

    let extraLocals : Array LocalDecl :=
      (if hasScalarStore then #[
        { count := 1, valType := .i32 }, { count := 1, valType := .i64 },
        { count := 1, valType := .f32 }, { count := 1, valType := .f64 }
      ] else #[]) ++
      (if hasV128Store then #[{ count := 1, valType := .v128 }] else #[])
    newCodes := newCodes.push { body with locals := body.locals ++ extraLocals, instrs := out }

  return {
    mod1 with
    funcTypes := mod1.funcTypes.push chkTidx
    codes := newCodes.push chkBody
  }

/--
Pure Lean `--fpcast-emu` (`EMULATE_FUNCTION_POINTER_CASTS`) pass:
Emulates C function-pointer casts with mismatched parameter or return types/arities
(exact algorithm of Binaryen's `FuncCastEmulation`!).
1. Computes a uniform `(i64, ..., i64) -> i64` ABI covering the max arity across all table functions
   and `call_indirect` sites.
2. Wraps every table-referenced numeric function in a thunk that unboxes the uniform `i64` args into
   the target's real parameter types, calls the original function, and boxes its result to `i64`.
3. Rewrites every numeric `call_indirect` site to box its real arguments into `i64` (padding trailing
   missing args with `i64.const 0`), invoke the uniform thunk via `call_indirect`, and unbox (or drop)
   the `i64` return value!
Direct `call` instructions continue calling the original unwrapped functions at zero overhead.
-/
def applyFpCastEmuPass (m : WasmModule) : WasmModule := Id.run do
  let isNumeric (vt : ValType) : Bool :=
    match vt with | .i32 | .i64 | .f32 | .f64 => true | _ => false
  let isNumericFuncType (ft : FuncType) : Bool :=
    ft.results.size <= 1 && ft.params.all isNumeric && ft.results.all isNumeric

  -- Determine max arity across all table-referenced functions and `call_indirect` sites
  let mut maxArity : Nat := 0
  let mut tableFuncs : Std.HashSet Nat := {}
  for el in m.elements do
    for fi in el.collectFuncIndices do
      if let some ft := m.getFunctionType? fi then
        if isNumericFuncType ft then
          tableFuncs := tableFuncs.insert fi
          if ft.params.size > maxArity then maxArity := ft.params.size
  for body in m.codes do
    for ins in body.instrs do
      match ins with
      | .callIndirect tidx _ | .returnCallIndirect tidx _ =>
        if let some ft := m.types[tidx]? then
          if isNumericFuncType ft && ft.params.size > maxArity then
            maxArity := ft.params.size
      | _ => pure ()

  if tableFuncs.isEmpty then return m

  -- Intern uniform `(i64 * maxArity) -> i64` ABI type
  let uniformType : FuncType := {
    params := Array.replicate maxArity ValType.i64
    results := #[ValType.i64]
  }
  let (mod1, uniformTidx) := m.internFuncType uniformType

  -- Emit a uniform thunk for each table-referenced numeric function
  let mut mod := mod1
  let mut thunkMap : Std.HashMap Nat Nat := {}
  for fi in tableFuncs.toList.toArray.qsort (· < ·) do
    if let some ft := mod.getFunctionType? fi then
      let thunkIdx := mod.numImportedFuncs + mod.funcTypes.size
      let mut instrs : Array Instr := #[]
      for pi in [:ft.params.size] do
        instrs := instrs.push (.localGet pi)
        match ft.params[pi]! with
        | .i32 => instrs := instrs.push (.simple 0xa7) -- i32.wrap_i64
        | .i64 => pure ()
        | .f32 => instrs := instrs.push (.simple 0xa7) |>.push (.simple 0xbe) -- i32.wrap_i64; f32.reinterpret_i32
        | .f64 => instrs := instrs.push (.simple 0xbf) -- f64.reinterpret_i64
        | _ => pure ()
      instrs := instrs.push (.call fi)
      match ft.results[0]? with
      | none => instrs := instrs.push (.i64Const 0)
      | some .i32 => instrs := instrs.push (.simple 0xad) -- i64.extend_i32_u
      | some .i64 => pure ()
      | some .f32 => instrs := instrs.push (.simple 0xbc) |>.push (.simple 0xad) -- i32.reinterpret_f32; i64.extend_i32_u
      | some .f64 => instrs := instrs.push (.simple 0xbd) -- i64.reinterpret_f64
      | some _ => instrs := instrs.push (.i64Const 0)
      instrs := instrs.push (.simple 0x0b)
      mod := {
        mod with
        funcTypes := mod.funcTypes.push uniformTidx
        codes := mod.codes.push { locals := #[], instrs := instrs }
      }
      thunkMap := thunkMap.insert fi thunkIdx

  -- Rewrite element segments to point to the uniform thunks (ALL 8 structured forms!)
  let newElems := mod.elements.map fun el => el.mapFuncs (fun f => thunkMap.getD f f)

  -- Rewrite every numeric `call_indirect` site in original functions to call through a typed adapter helper
  let isTbl64Fp (tblIdx : Nat) : Bool := Id.run do
    let mut k := 0
    for imp in mod.imports do
      if let .table tt := imp.desc then
        if k == tblIdx then return tt.limits.is64
        k := k + 1
    if tblIdx >= k then
      if let some tt := mod.tables[tblIdx - k]? then
        return tt.limits.is64
    return false

  let mut adapterMap : Std.HashMap (Nat × Nat) Nat := {} -- (origTypeIdx, tableIdx) -> adapterFnIdx
  let nOrigCodes := m.codes.size
  let mut newCodes := mod.codes
  for ci in [:nOrigCodes] do
    let body := newCodes[ci]!
    let hasCI := body.instrs.any fun ins =>
      match ins with | .callIndirect .. | .returnCallIndirect .. => true | _ => false
    if hasCI then
      let mut out : Array Instr := Array.mkEmpty body.instrs.size
      for ins in body.instrs do
        match ins with
        | .callIndirect tidx tblIdx | .returnCallIndirect tidx tblIdx =>
          let isTail := match ins with | .returnCallIndirect .. => true | _ => false
          if let some ft := mod.types[tidx]? then
            if isNumericFuncType ft then
              let mut adapterIdx : Nat := 0
              match adapterMap.get? (tidx, tblIdx) with
              | some idx => adapterIdx := idx
              | none =>
                -- Create adapter `(ft.params ++ [tblIdxTy]) -> ft.results` respecting table64 (#30)
                let tblIdxTy : ValType := if isTbl64Fp tblIdx then .i64 else .i32
                let adType : FuncType := { params := ft.params.push tblIdxTy, results := ft.results }
                let (mod', adTidx) := mod.internFuncType adType
                let adFnIdx := mod'.numImportedFuncs + mod'.funcTypes.size
                let mut adInstrs : Array Instr := #[]
                for pi in [:ft.params.size] do
                  adInstrs := adInstrs.push (.localGet pi)
                  match ft.params[pi]! with
                  | .i32 => adInstrs := adInstrs.push (.simple 0xad) -- i64.extend_i32_u
                  | .i64 => pure ()
                  | .f32 => adInstrs := adInstrs.push (.simple 0xbc) |>.push (.simple 0xad)
                  | .f64 => adInstrs := adInstrs.push (.simple 0xbd)
                  | _ => pure ()
                for _ in [ft.params.size : maxArity] do
                  adInstrs := adInstrs.push (.i64Const 0)
                adInstrs := adInstrs.push (.localGet ft.params.size)
                  |>.push (.callIndirect uniformTidx tblIdx)
                match ft.results[0]? with
                | none => adInstrs := adInstrs.push (.simple 0x1a) -- drop
                | some .i32 => adInstrs := adInstrs.push (.simple 0xa7) -- i32.wrap_i64
                | some .i64 => pure ()
                | some .f32 => adInstrs := adInstrs.push (.simple 0xa7) |>.push (.simple 0xbe)
                | some .f64 => adInstrs := adInstrs.push (.simple 0xbf)
                | some _ => adInstrs := adInstrs.push (.simple 0x1a)
                adInstrs := adInstrs.push (.simple 0x0b)
                mod := {
                  mod' with
                  funcTypes := mod'.funcTypes.push adTidx
                  codes := mod'.codes.push { locals := #[], instrs := adInstrs }
                }
                newCodes := newCodes.push { locals := #[], instrs := adInstrs }
                adapterMap := adapterMap.insert (tidx, tblIdx) adFnIdx
                adapterIdx := adFnIdx
              out := out.push (if isTail then .returnCall adapterIdx else .call adapterIdx)
            else
              out := out.push ins
          else
            out := out.push ins
        | _ => out := out.push ins
      newCodes := newCodes.set! ci { body with instrs := out }

  return { mod with elements := newElems, codes := newCodes }

/--
Pure Lean `--asyncify` transformation pass (full-CFG ANF + unwind/rewind state machine).
Delegates to `LeanEmscripten.Wasm.applyFullAsyncifyPass`.
-/
def applyAsyncifyPass (m : WasmModule) (opts : WasmOptOptions) : WasmModule :=
  applyFullAsyncifyPass m
    opts.asyncifyImports opts.asyncifyAddList opts.asyncifyRemoveList opts.asyncifyOnlyList
    opts.asyncifyIgnoreIndirect opts.asyncifyExportGlobals

/-- Pure 32-bit memory limits lowering: clears `limitsIs64` and clamps `initial` & `maximum` to `≤ 65536` pages (`#28`). -/
def lowerMemory64Limits (l : Limits) : Limits :=
  { flags := l.flags &&& (~~~limitsIs64)
    initial := min l.initial 65536
    maximum := l.maximum.map (fun mx => min mx 65536) }

/-- Pure 32-bit table limits lowering: clears `limitsIs64` and clamps bounds to `u32` range (`#28`). -/
def lowerTable64Limits (l : Limits) : Limits :=
  { flags := l.flags &&& (~~~limitsIs64)
    initial := min l.initial 0xffffffff
    maximum := l.maximum.map (fun mx => min mx 0xffffffff) }

/--
Full Pure Lean `--memory64-lowering` + `--table64-lowering` pass (`MEMORY64=2`):
Lowers a `wasm64` binary so it executes on any standard 32-bit WebAssembly engine!
1. Clears `limitsIs64` on all imported/defined memories (clamping to `≤ 65536` pages, `#28`) and tables.
2. Converts `i64.const` offsets in active data and ALL 4 active element segment forms (`#28`, `#29`) to `i32.const`.
3. Injects a `>4GB` bounds-checking wrap helper (`addr >>> 32 != 0 -> unreachable`) and lowers:
   - `memory.size`, `memory.grow` (returning `-1` on `>= 65536` pages), all loads/stores (`0x28..0x3e`)
   - Bulk memory (`memory.copy`, `memory.fill`, `memory.init`)
   - ALL SIMD128 (`0xfd` `simdMem`, `simdMemLane`) and Atomic (`0xfe` `atomicMem`: `notify`/`wait`/`load`/`store`/`rmw`/`cmpxchg`) 64-bit memory ops
   - ALL 64-bit table ops (`call_indirect`, `return_call_indirect`, `table.get`, `table.set`, `table.size`, `table.grow`, `table.fill`, `table.copy`, `table.init`) with per-table 64-bit checks, OOB `>= 2^32` traps, and `funcref`/`externref` scratch locals!
-/
def applyMemory64Lowering (m : WasmModule) : WasmModule := Id.run do
  let isMem64 (idx : Nat) : Bool := (m.getMemoryLimits? idx).map (·.is64) |>.getD false
  let mut tblTypes : Array TableType := #[]
  for imp in m.imports do
    if let .table tt := imp.desc then tblTypes := tblTypes.push tt
  for tt in m.tables do tblTypes := tblTypes.push tt
  let isTbl64 (idx : Nat) : Bool := (tblTypes[idx]?.map (·.limits.is64)).getD false
  let tblElemTy (idx : Nat) : ValType := (tblTypes[idx]?.map (·.elemType)).getD .funcref

  let wasMem64 := m.memories.any (·.is64) ||
    m.imports.any fun imp => match imp.desc with | .memory l => l.is64 | _ => false
  let wasTbl64 := tblTypes.any (·.limits.is64)
  if !wasMem64 && !wasTbl64 then return m

  let newImports := m.imports.map fun imp =>
    match imp.desc with
    | .memory lim => { imp with desc := .memory (lowerMemory64Limits lim) }
    | .table tt => { imp with desc := .table { tt with limits := lowerTable64Limits tt.limits } }
    | _ => imp
  let newMems := m.memories.map lowerMemory64Limits
  let newTbls := m.tables.map fun tt => { tt with limits := lowerTable64Limits tt.limits }

  let lowerOffsetExpr (expr : Array Instr) : Array Instr :=
    expr.map fun ins =>
      match ins with
      | .i64Const v => .i32Const v
      | .simple 0x7c => .simple 0x6a -- i64.add -> i32.add
      | .simple 0x7d => .simple 0x6b -- i64.sub -> i32.sub
      | .simple 0x7e => .simple 0x6c -- i64.mul -> i32.mul
      | other => other
  let newDatas := m.datas.map fun seg =>
    if isMem64 seg.memIdx then { seg with offsetExpr := seg.offsetExpr.map lowerOffsetExpr } else seg
  let newElems := m.elements.map fun el =>
    match el with
    | .activeFuncs off fidxs =>
      .activeFuncs (if isTbl64 0 then lowerOffsetExpr off else off) fidxs
    | .activeTableFuncs tidx off ek fidxs =>
      .activeTableFuncs tidx (if isTbl64 tidx then lowerOffsetExpr off else off) ek fidxs
    | .activeExprs off exprs =>
      .activeExprs (if isTbl64 0 then lowerOffsetExpr off else off) exprs
    | .activeTableExprs tidx off et exprs =>
      .activeTableExprs tidx (if isTbl64 tidx then lowerOffsetExpr off else off) et exprs
    | other => other

  -- Inject compact `mem64_wrap(addr : i64) -> i32` helper that traps if upper 32 bits != 0 (`>= 4GB`)!
  let (mod1, wrapTidx) := m.internFuncType { params := #[.i64], results := #[.i32] }
  let wrapFnIdx := mod1.numImportedFuncs + mod1.funcTypes.size
  let wrapBody : FuncBody := {
    locals := #[]
    instrs := #[
      .localGet 0, .i64Const 32, .simple 0x88, .simple 0x50, -- (addr >>> 32) == 0
      .«if» (.valType .i32),
        .localGet 0, .simple 0xa7, -- i32.wrap_i64
      .simple 0x05,
        .simple 0x00, -- unreachable (>4GB OOB trap)
      .simple 0x0b,
      .simple 0x0b
    ]
  }
  let mut usedWrapHelper := false

  let nImp := mod1.numImportedFuncs
  let mut newCodes : Array FuncBody := Array.mkEmpty mod1.codes.size
  for ci in [:mod1.codes.size] do
    let body := mod1.codes[ci]!
    let ft := mod1.getFunctionType? (nImp + ci) |>.getD { params := #[], results := #[] }
    let baseScr := totalLocalCount ft body
    -- Scratch layout: [0..1]=i32, [2..4]=i64, [5]=f32, [6]=f64, optional v128, optional funcref, optional externref
    let scrI32a := baseScr
    let scrI32b := baseScr + 1
    let scrI64a := baseScr + 2
    let scrI64b := baseScr + 3
    let scrI64c := baseScr + 4
    let scrF32a := baseScr + 5
    let scrF64a := baseScr + 6
    let hasSimd := body.instrs.any fun ins => match ins with | .simdMem .. | .simdMemLane .. => true | _ => false
    let hasTblFuncRef := wasTbl64 && body.instrs.any fun ins =>
      match ins with | .tableSet t | .tableFill t => isTbl64 t && tblElemTy t == .funcref | _ => false
    let hasTblExtRef := wasTbl64 && body.instrs.any fun ins =>
      match ins with | .tableSet t | .tableFill t => isTbl64 t && tblElemTy t == .externref | _ => false
    let scrV128 := baseScr + 7
    let scrFuncRef := baseScr + 7 + (if hasSimd then 1 else 0)
    let scrExtRef := scrFuncRef + (if hasTblFuncRef then 1 else 0)
    let scrRefFor (t : Nat) : Nat := if tblElemTy t == .externref then scrExtRef else scrFuncRef
    let mut needsScratch := false
    let mut out : Array Instr := Array.mkEmpty body.instrs.size

    let emitCheckedWrap (acc : Array Instr) : Array Instr :=
      acc.push (.call wrapFnIdx)

    for ins in body.instrs do
      match ins with
      | .memorySize idx =>
        if isMem64 idx then out := out.push (.memorySize idx) |>.push (.simple 0xad) -- i64.extend_i32_u
        else out := out.push ins
      | .memoryGrow idx =>
        if isMem64 idx then
          needsScratch := true
          -- If delta >= 65536 pages (>= 4GB), return -1i64 cleanly instead of wrapping!
          out := out.push (.localTee scrI64a) |>.push (.i64Const 65536) |>.push (.simple 0x5a) -- i64.ge_u
            |>.push (.«if» (.valType .i64))
              |>.push (.i64Const (-1))
            |>.push (.simple 0x05)
              |>.push (.localGet scrI64a) |>.push (.simple 0xa7)
              |>.push (.memoryGrow idx) |>.push (.simple 0xac) -- i64.extend_i32_s
            |>.push (.simple 0x0b)
        else out := out.push ins
      | .memOp op ma =>
        if isMem64 (ma.memIdx.getD 0) then
          if op >= 0x28 && op <= 0x35 then
            usedWrapHelper := true
            out := emitCheckedWrap out |>.push (.memOp op ma)
          else if let some svt := storeValType? op then
            needsScratch := true; usedWrapHelper := true
            let scr := match svt with | .i32 => scrI32a | .i64 => scrI64a | .f32 => scrF32a | _ => scrF64a
            out := out.push (.localSet scr)
            out := emitCheckedWrap out |>.push (.localGet scr) |>.push (.memOp op ma)
          else out := out.push ins
        else out := out.push ins
      | .simdMem sub ma =>
        if isMem64 (ma.memIdx.getD 0) then
          usedWrapHelper := true
          if sub == 11 then -- v128.store: [i64, v128] -> []
            needsScratch := true
            out := out.push (.localSet scrV128)
            out := emitCheckedWrap out |>.push (.localGet scrV128) |>.push (.simdMem sub ma)
          else -- v128.load*: [i64] -> [v128]
            out := emitCheckedWrap out |>.push (.simdMem sub ma)
        else out := out.push ins
      | .simdMemLane sub ma lane =>
        if isMem64 (ma.memIdx.getD 0) then
          needsScratch := true; usedWrapHelper := true
          -- Both load*_lane and store*_lane take [i64, v128]
          out := out.push (.localSet scrV128)
          out := emitCheckedWrap out |>.push (.localGet scrV128) |>.push (.simdMemLane sub ma lane)
        else out := out.push ins
      | .atomicMem sub ma =>
        if isMem64 (ma.memIdx.getD 0) then
          usedWrapHelper := true
          match sub with
          | 0x00 => -- atomic.notify: [i64, i32] -> [i32]
            needsScratch := true
            out := out.push (.localSet scrI32a)
            out := emitCheckedWrap out |>.push (.localGet scrI32a) |>.push (.atomicMem sub ma)
          | 0x01 => -- atomic.wait32: [i64, i32, i64] -> [i32]
            needsScratch := true
            out := out.push (.localSet scrI64a) |>.push (.localSet scrI32a)
            out := emitCheckedWrap out |>.push (.localGet scrI32a) |>.push (.localGet scrI64a) |>.push (.atomicMem sub ma)
          | 0x02 => -- atomic.wait64: [i64, i64, i64] -> [i32]
            needsScratch := true
            out := out.push (.localSet scrI64b) |>.push (.localSet scrI64a)
            out := emitCheckedWrap out |>.push (.localGet scrI64a) |>.push (.localGet scrI64b) |>.push (.atomicMem sub ma)
          | 0x10 | 0x11 | 0x12 | 0x13 | 0x14 | 0x15 | 0x16 => -- atomic.load*
            out := emitCheckedWrap out |>.push (.atomicMem sub ma)
          | 0x17 | 0x19 | 0x1a => -- i32.atomic.store*
            needsScratch := true
            out := out.push (.localSet scrI32a)
            out := emitCheckedWrap out |>.push (.localGet scrI32a) |>.push (.atomicMem sub ma)
          | 0x18 | 0x1b | 0x1c | 0x1d => -- i64.atomic.store*
            needsScratch := true
            out := out.push (.localSet scrI64a)
            out := emitCheckedWrap out |>.push (.localGet scrI64a) |>.push (.atomicMem sub ma)
          | 0x48 | 0x4a | 0x4b => -- i32.atomic.rmw*.cmpxchg: [i64, i32, i32] -> [i32]
            needsScratch := true
            out := out.push (.localSet scrI32b) |>.push (.localSet scrI32a)
            out := emitCheckedWrap out |>.push (.localGet scrI32a) |>.push (.localGet scrI32b) |>.push (.atomicMem sub ma)
          | 0x49 | 0x4c | 0x4d | 0x4e => -- i64.atomic.rmw*.cmpxchg: [i64, i64, i64] -> [i64]
            needsScratch := true
            out := out.push (.localSet scrI64b) |>.push (.localSet scrI64a)
            out := emitCheckedWrap out |>.push (.localGet scrI64a) |>.push (.localGet scrI64b) |>.push (.atomicMem sub ma)
          | _ =>
            if sub >= 0x1e && sub <= 0x47 then
              needsScratch := true
              let off := (sub - 0x1e) % 7
              let scr := if off == 0 || off == 2 || off == 3 then scrI32a else scrI64a
              out := out.push (.localSet scr)
              out := emitCheckedWrap out |>.push (.localGet scr) |>.push (.atomicMem sub ma)
            else out := out.push ins
        else out := out.push ins
      | .memoryCopy d s =>
        let d64 := isMem64 d
        let s64 := isMem64 s
        if d64 && s64 then
          needsScratch := true; usedWrapHelper := true
          out := out.push (.localSet scrI64c) |>.push (.localSet scrI64b) |>.push (.localSet scrI64a)
            |>.push (.localGet scrI64a)
          out := emitCheckedWrap out |>.push (.localGet scrI64b)
          out := emitCheckedWrap out |>.push (.localGet scrI64c)
          out := emitCheckedWrap out |>.push (.memoryCopy d s)
        else if d64 && !s64 then
          -- Stack: [dst:i64, src:i32, len:i32]
          needsScratch := true; usedWrapHelper := true
          out := out.push (.localSet scrI32b) |>.push (.localSet scrI32a)
          out := emitCheckedWrap out |>.push (.localGet scrI32a) |>.push (.localGet scrI32b)
            |>.push (.memoryCopy d s)
        else if !d64 && s64 then
          -- Stack: [dst:i32, src:i64, len:i32]
          needsScratch := true; usedWrapHelper := true
          out := out.push (.localSet scrI32a)
          out := emitCheckedWrap out |>.push (.localGet scrI32a) |>.push (.memoryCopy d s)
        else out := out.push ins
      | .memoryFill idx =>
        if isMem64 idx then
          needsScratch := true; usedWrapHelper := true
          out := out.push (.localSet scrI64b) |>.push (.localSet scrI32a) |>.push (.localSet scrI64a)
            |>.push (.localGet scrI64a)
          out := emitCheckedWrap out |>.push (.localGet scrI32a) |>.push (.localGet scrI64b)
          out := emitCheckedWrap out |>.push (.memoryFill idx)
        else out := out.push ins
      | .memoryInit dIdx mIdx =>
        if isMem64 mIdx then
          needsScratch := true; usedWrapHelper := true
          out := out.push (.localSet scrI32b) |>.push (.localSet scrI32a)
          out := emitCheckedWrap out |>.push (.localGet scrI32a) |>.push (.localGet scrI32b)
            |>.push (.memoryInit dIdx mIdx)
        else out := out.push ins
      | .callIndirect tidx tblIdx =>
        if isTbl64 tblIdx then
          usedWrapHelper := true
          out := emitCheckedWrap out |>.push (.callIndirect tidx tblIdx)
        else out := out.push ins
      | .returnCallIndirect tidx tblIdx =>
        if isTbl64 tblIdx then
          usedWrapHelper := true
          out := emitCheckedWrap out |>.push (.returnCallIndirect tidx tblIdx)
        else out := out.push ins
      | .tableGet tblIdx =>
        if isTbl64 tblIdx then
          usedWrapHelper := true
          out := emitCheckedWrap out |>.push (.tableGet tblIdx)
        else out := out.push ins
      | .tableSet tblIdx =>
        if isTbl64 tblIdx then
          needsScratch := true; usedWrapHelper := true
          let scrRef := scrRefFor tblIdx
          out := out.push (.localSet scrRef)
          out := emitCheckedWrap out |>.push (.localGet scrRef) |>.push (.tableSet tblIdx)
        else out := out.push ins
      | .tableSize tblIdx =>
        if isTbl64 tblIdx then out := out.push (.tableSize tblIdx) |>.push (.simple 0xad)
        else out := out.push ins
      | .tableGrow tblIdx =>
        if isTbl64 tblIdx then
          usedWrapHelper := true
          out := emitCheckedWrap out |>.push (.tableGrow tblIdx) |>.push (.simple 0xac)
        else out := out.push ins
      | .tableFill tblIdx =>
        if isTbl64 tblIdx then
          needsScratch := true; usedWrapHelper := true
          let scrRef := scrRefFor tblIdx
          out := out.push (.localSet scrI64b) |>.push (.localSet scrRef)
          out := emitCheckedWrap out |>.push (.localGet scrRef) |>.push (.localGet scrI64b)
          out := emitCheckedWrap out |>.push (.tableFill tblIdx)
        else out := out.push ins
      | .tableCopy d s =>
        let d64 := isTbl64 d
        let s64 := isTbl64 s
        if d64 && s64 then
          needsScratch := true; usedWrapHelper := true
          out := out.push (.localSet scrI64c) |>.push (.localSet scrI64b) |>.push (.localSet scrI64a)
            |>.push (.localGet scrI64a)
          out := emitCheckedWrap out |>.push (.localGet scrI64b)
          out := emitCheckedWrap out |>.push (.localGet scrI64c)
          out := emitCheckedWrap out |>.push (.tableCopy d s)
        else if d64 && !s64 then
          needsScratch := true; usedWrapHelper := true
          out := out.push (.localSet scrI32b) |>.push (.localSet scrI32a)
          out := emitCheckedWrap out |>.push (.localGet scrI32a) |>.push (.localGet scrI32b)
            |>.push (.tableCopy d s)
        else if !d64 && s64 then
          needsScratch := true; usedWrapHelper := true
          out := out.push (.localSet scrI32a)
          out := emitCheckedWrap out |>.push (.localGet scrI32a) |>.push (.tableCopy d s)
        else out := out.push ins
      | .tableInit eIdx tIdx =>
        if isTbl64 tIdx then
          needsScratch := true; usedWrapHelper := true
          out := out.push (.localSet scrI32b) |>.push (.localSet scrI32a)
          out := emitCheckedWrap out |>.push (.localGet scrI32a) |>.push (.localGet scrI32b)
            |>.push (.tableInit eIdx tIdx)
        else out := out.push ins
      | _ => out := out.push ins
    let mut extraLocals : Array LocalDecl := #[]
    if needsScratch then
      extraLocals := #[
        { count := 2, valType := .i32 }, { count := 3, valType := .i64 },
        { count := 1, valType := .f32 }, { count := 1, valType := .f64 }
      ]
      if hasSimd then extraLocals := extraLocals.push { count := 1, valType := .v128 }
      if hasTblFuncRef then extraLocals := extraLocals.push { count := 1, valType := .funcref }
      if hasTblExtRef then extraLocals := extraLocals.push { count := 1, valType := .externref }
    newCodes := newCodes.push { body with locals := body.locals ++ extraLocals, instrs := out }

  let finalFuncTypes := if usedWrapHelper then mod1.funcTypes.push wrapTidx else mod1.funcTypes
  let finalCodes := if usedWrapHelper then newCodes.push wrapBody else newCodes
  return {
    mod1 with
    imports := newImports
    memories := newMems
    tables := newTbls
    datas := newDatas
    elements := newElems
    funcTypes := finalFuncTypes
    codes := finalCodes
  }

/--
Pure Lean replacement for Binaryen's `wasm-opt`.
Applies requested instrumentation, whole-module and per-function size/speed optimizations
(type deduplication, immutable-global folding & GC, peepholes + low-memory offset folding,
local simplification/zero-local elimination/cross-block stack forwarding/packing, structured
`block`/`br_if` -> `if` conversion, size-aware inlining, dead-function GC, fixed-point duplicate
function merging, and call-frequency function reordering), zero-memory trimming, stripping, and
minification passes.
-/
private def optimizeWasmModuleAux (m : WasmModule) (opts : WasmOptOptions)
    : WasmModule × MinifyMapping × Option String × Option String := Id.run do
  let mut mod := m
  if opts.fpcastEmu then
    mod := applyFpCastEmuPass mod
  if opts.safeHeap then
    mod := applySafeHeapPass mod
  if opts.asyncify then
    match applyFullAsyncifyPassChecked mod
        opts.asyncifyImports opts.asyncifyAddList opts.asyncifyRemoveList opts.asyncifyOnlyList
        opts.asyncifyIgnoreIndirect opts.asyncifyExportGlobals with
    | .ok mAsync => mod := mAsync
    | .error err =>
      return (mod, {}, some err, none)
  if opts.memory64Lowering then
    mod := applyMemory64Lowering mod
  if opts.optLevel >= 1 || opts.shrinkLevel >= 1 then
    let isMem64 := (mod.getMemoryLimits? 0 |>.map (·.is64)).getD false
    -- Never fold low-memory offsets when safeHeap instrumentation is enabled
    let useLowMem := opts.lowMemoryUnused && !opts.safeHeap
    let deepOpt := opts.optLevel >= 2 || opts.shrinkLevel >= 1

    if deepOpt then
      mod := dedupTypes mod false
      -- Two rounds propagate transitive immutable globals (e.g. PIC `__memory_base` -> GOT aliases)
      mod := foldImmutableGlobalsAndGc mod
      mod := foldImmutableGlobalsAndGc mod

    let optOneBody (ar : ModuleArities) (ft : FuncType) (body : FuncBody) : FuncBody :=
      let b1 := { body with instrs := optimizeInstrs body.instrs useLowMem isMem64 }
      if !deepOpt then b1
      else
        let b2 := simplifyLocalsAndCoalesce ft b1
        let b3 := { b2 with instrs := optimizeInstrs b2.instrs useLowMem isMem64 }
        let b4 := stackForwardSingleUseLocals ar ft b3
        let b5 := convertBlocksToIf ar b4
        let b6 := if opts.localColoring then colorFunctionLocals ft b5 else b5
        packAndReorderLocals ft b6

    -- Primary single per-function optimization pass
    let nImp := mod.numImportedFuncs
    let ar1 := buildModuleArities mod
    let mut newCodes : Array FuncBody := Array.mkEmpty mod.codes.size
    for ci in [:mod.codes.size] do
      let ft := mod.getFunctionType? (nImp + ci) |>.getD { params := #[], results := #[] }
      newCodes := newCodes.push (optOneBody ar1 ft mod.codes[ci]!)
    mod := { mod with codes := newCodes }

    let protectedNames : Array String :=
      if opts.elasticStack then opts.noInlineFuncs ++ elasticStackIntrinsicNames
      else opts.noInlineFuncs

    -- Whole-module dead-code GC + fixed-point duplicate merging BEFORE inlining so identical
    -- single-caller helpers unify into a shared callee rather than duplicating into callers
    if deepOpt && !opts.asyncify then
      mod := gcDeadFunctions mod
      mod := mergeDuplicateFunctions mod protectedNames

    -- Size-aware inlining (ultra-tiny multi-caller + single-caller structured-CFG) with targeted
    -- cleanup ONLY on modified callers; multi-round collapses helper chains (`A -> redArg -> lam`).
    if deepOpt then
      let allowCfg := !opts.asyncify
      let maxRounds := if opts.asyncify then 1 else 3
      let maxSingle :=
        if opts.asyncify then 28
        else if opts.shrinkLevel >= 1 then 200
        else 400
      let maxCallerLocs := if opts.elasticStack then 96 else 128
      let mut anyInlined := false
      for _ in [:maxRounds] do
        let noInlineSet := resolveFuncIndicesByNames mod protectedNames
        let (mInl, modifiedSet) := inlineSmallFunctionsTracked mod maxSingle allowCfg 24 8000 maxCallerLocs noInlineSet
        if modifiedSet.isEmpty then break
        anyInlined := true
        mod := mInl
        let ar2 := buildModuleArities mod
        let nImp2 := mod.numImportedFuncs
        let mut cleaned := mod.codes
        for ci in modifiedSet.toList do
          if ci < cleaned.size then
            let ft := mod.getFunctionType? (nImp2 + ci) |>.getD { params := #[], results := #[] }
            cleaned := cleaned.set! ci (optOneBody ar2 ft cleaned[ci]!)
        mod := { mod with codes := cleaned }
        if !opts.asyncify then
          mod := gcDeadFunctions mod
      if anyInlined && !opts.asyncify then
        mod := mergeDuplicateFunctions mod protectedNames

    -- Unused-type GC + call-frequency function reordering for minimal ULEB128 call encoding
    if deepOpt && !opts.asyncify then
      mod := dedupTypes mod true
      mod := reorderFunctionsByFrequency mod

  -- Post-link tail-call promotion (`-sWASM_TAIL_CALL=1`) + optional shadow-SP hoisting (`-sWASM_TAIL_CALL_HOIST_SP=1`)
  if (opts.tailCallOpt || opts.tailCallHoistSp) && !opts.asyncify then
    mod := applyTailCallOptPass mod opts.tailCallHoistSp

  -- Pure-Wasm Pthread-Safe Elastic Linear Stack (runs AFTER optional local coloring so spill frames are minimal,
  -- and BEFORE `stripOptSections` so `name` section is available for `ELASTIC_STACK_ONLY`/`EXCLUDE`!)
  let mut elasticErr? : Option String := none
  let mut elasticStats? : Option String := none
  if opts.elasticStack then
    if opts.asyncify then
      elasticErr? := some "ELASTIC_STACK=1 cannot be combined with ASYNCIFY"
    else
      let esRes := applyElasticStackPass mod opts.elasticStackConfig
      if let some err := esRes.error? then
        elasticErr? := some err
      else if opts.elasticStackConfig.validate && !esRes.validated then
        elasticErr? := some "ELASTIC_STACK=1 translation validation failed"
      else
        mod := esRes.wasmModule
        elasticStats? := some s!"elastic-stack: instrumented {esRes.instrumentedCount}/{esRes.totalFuncs} functions (spillMemIdx={esRes.spillMemIdx}, depthIsoDirect={esRes.depthIsoDirectCount}, depthIsoIndirect={esRes.depthIsoIndirectCount}, validated={esRes.validated})"

  if opts.zeroFilledMemory then
    mod := trimZeroDataSegments mod
  mod := stripOptSections mod opts
  let (modFinal, mapping) :=
    if opts.minifyImports || opts.minifyExports || opts.minifyImportedModules then
      minifyImportsAndExports mod opts.minifyImports opts.minifyExports opts.minifyImportedModules
    else
      (mod, {})
  return (modFinal, mapping, elasticErr?, elasticStats?)

/--
Checked entry point used by `Link.lean`: fails closed (`.error msg`) on any Elastic Stack
compatibility or translation-validation failure and returns optional `-sELASTIC_STACK_STATS` summary.
-/
def optimizeWasmModuleChecked (m : WasmModule) (opts : WasmOptOptions)
    : Except String (WasmModule × MinifyMapping × Option String) :=
  let (modFinal, mapping, err?, stats?) := optimizeWasmModuleAux m opts
  match err? with
  | some e => .error e
  | none => .ok (modFinal, mapping, stats?)

/-- Backwards-compatible wrapper returning `(modFinal, mapping)`. -/
def optimizeWasmModule (m : WasmModule) (opts : WasmOptOptions) : WasmModule × MinifyMapping :=
  let (modFinal, mapping, _, _) := optimizeWasmModuleAux m opts
  (modFinal, mapping)

end LeanEmscripten.Wasm
