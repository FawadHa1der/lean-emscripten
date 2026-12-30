import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Settings
import LeanEmscripten.Js.Eval
import LeanEmscripten.Js.Preprocessor

namespace LeanEmscripten.Js

/-- Mutable state collected during JS library compilation (static hooks, warnings, aliases). -/
structure CompileTimeState where
  srcDir          : System.FilePath
  settings        : SettingsManager
  atModules       : IO.Ref (Array String)
  atPreRuns       : IO.Ref (Array String)
  atInits         : IO.Ref (Array String)
  atPostCtors     : IO.Ref (Array String)
  atMains         : IO.Ref (Array String)
  atPostRuns      : IO.Ref (Array String)
  atExits         : IO.Ref (Array String)
  warningsRef     : IO.Ref Bool
  nativeAliases   : IO.Ref (Std.HashMap String String)
  extraLibFuncs   : IO.Ref (Array String)
  emitWarnings    : Bool := true
  emittedWarnings : IO.Ref (Std.HashSet String)

def CompileTimeState.init (srcDir : System.FilePath) (s : SettingsManager)
    (emitWarnings : Bool := true) : IO CompileTimeState := do
  return {
    srcDir := srcDir
    settings := s
    atModules := ← IO.mkRef #[]
    atPreRuns := ← IO.mkRef #[]
    atInits := ← IO.mkRef #[]
    atPostCtors := ← IO.mkRef #[]
    atMains := ← IO.mkRef #[]
    atPostRuns := ← IO.mkRef #[]
    atExits := ← IO.mkRef #[]
    warningsRef := ← IO.mkRef false
    nativeAliases := ← IO.mkRef {}
    extraLibFuncs := ← IO.mkRef #[]
    emitWarnings := emitWarnings
    emittedWarnings := ← IO.mkRef {}
  }

/-- Settings that `compiler.mjs` exposes as JavaScript `Set` objects (instead of Arrays). -/
def setTypedSettings : Std.HashSet String :=
  Std.HashSet.ofList [
    "EXPORTED_FUNCTIONS", "WASM_EXPORTS", "SIDE_MODULE_EXPORTS",
    "INCOMING_MODULE_JS_API", "ALL_INCOMING_MODULE_JS_API",
    "EXTRA_INCOMING_JS_API", "EXPORTED_RUNTIME_METHODS", "WEAK_IMPORTS"
  ]

/-- Hydrate all Emscripten settings into a `JsScope` (matching `src/utility.mjs:applySettings`). -/
def hydrateSettingsIntoEnv (env : JsScope) (s : SettingsManager) : IO Unit := do
  for (k, v) in s.attrs.toList do
    if setTypedSettings.contains k then
      let items := v.asList.map JsVal.str
      env.define k (← env.mkSet items)
    else
      let jv : JsVal ← match v with
        | .bool b => pure (.bool b)
        | .int i => pure (.num (Float.ofInt i))
        | .float f => pure (.num f)
        | .str sv => pure (.str sv)
        | .list arr => env.mkArr (arr.map JsVal.str)
      env.define k jv
  -- Ensure ALL_INCOMING_MODULE_JS_API is populated
  let allIn := dedupPreserveOrder (s.getList "INCOMING_MODULE_JS_API" ++ s.getList "EXTRA_INCOMING_JS_API")
  env.define "ALL_INCOMING_MODULE_JS_API" (← env.mkSet (allIn.map JsVal.str))
  -- Also expose `ENVIRONMENT_MAY_BE_*` booleans & `POINTER_SIZE` / `POINTER_TYPE` / `SIZE_TYPE` / `LONG_TYPE`
  let mem64 := s.getBool "MEMORY64"
  let ptrSize : Float := if mem64 then 8.0 else 4.0
  let ptrBitsNat : Nat := if mem64 then 64 else 32
  env.define "POINTER_SIZE" (.num ptrSize)
  env.define "POINTER_TYPE" (.str s!"u{ptrBitsNat}")
  env.define "SIZE_TYPE" (.str s!"u{ptrBitsNat}")
  env.define "LONG_TYPE" (.str s!"i{ptrBitsNat}")
  env.define "FOUR_GB" (.num (4.0 * 1024.0 * 1024.0 * 1024.0))
  env.define "WASM_PAGE_SIZE" (.num 65536.0)
  env.define "TARGET_NOT_SUPPORTED" (.num 2147483647.0)
  env.define "FLOAT_TYPES" (← env.mkSet #[.str "float", .str "double"])
  if !s.getBool "STRICT" then
    let ptrBits : Float := ptrSize * 8.0
    env.define "STACK_ALIGN" (.num 16.0)
    env.define "POINTER_BITS" (.num ptrBits)
    env.define "POINTER_HEAP" (.str (if mem64 then "HEAP64" else "HEAP32"))
    env.define "POINTER_JS_TYPE" (.str (if mem64 then "'bigint'" else "'number'"))
    env.define "POINTER_MAX" (.str (if mem64 then "Number.MAX_SAFE_INTEGER" else "0xFFFFFFFF"))
    env.define "POINTER_SHIFT" (.str (if mem64 then "3" else "2"))
    env.define "POINTER_WASM_TYPE" (.str (if mem64 then "i64" else "i32"))
    let rtObj ← env.mkObj #[("POINTER_SIZE", .num ptrSize), ("QUANTUM_SIZE", .num ptrSize)]
    env.define "Runtime" rtObj

/-- Load `struct_info_generated[_wasm64].json` into `cDefs` (`C_STRUCTS`, `C_DEFINES`). -/
def loadStructInfoIntoEnv (env : JsScope) (srcDir : System.FilePath) (memory64 : Bool) : IO Unit := do
  let fname := if memory64 then "struct_info_generated_wasm64.json" else "struct_info_generated.json"
  let path := srcDir / fname
  let cDefsObj ← env.mkObj #[]
  if ← isRegularFile path then
    let text ← IO.FS.readFile path
    match Lean.Json.parse text with
    | .ok j =>
      if let .ok structs := j.getObjVal? "structs" then
        let sVal ← env.jsonToJsVal structs
        env.define "C_STRUCTS" sVal
        if let .obj sid := sVal then
          for (k, v) in (← env.getObjPairs sid) do env.objSet cDefsObj k v
      if let .ok defs := j.getObjVal? "defines" then
        let dVal ← env.jsonToJsVal defs
        env.define "C_DEFINES" dVal
        if let .obj did := dVal then
          for (k, v) in (← env.getObjPairs did) do env.objSet cDefsObj k v
    | .error _ => pure ()
  else
    env.define "C_STRUCTS" (← env.mkObj #[])
    env.define "C_DEFINES" (← env.mkObj #[])
  env.define "cDefs" cDefsObj

def isPointerTypeStr (ty : String) : Bool :=
  ty.toList.getLast? == some '*' || ty == "void*"

private def getNativeTypeSizePure (ty : String) (memory64 : Bool) : Nat :=
  if isPointerTypeStr ty || ty == "i8*" || ty == "*" then
    if memory64 then 8 else 4
  else
    match ty with
    | "i1" | "i8" | "u8" => 1
    | "i16" | "u16" => 2
    | "i32" | "u32" | "float" => 4
    | "i64" | "u64" | "double" | "i53" | "u53" => 8
    | "i53*" | "u53*" => if memory64 then 8 else 4
    | _ => 4

def getHeapForTypePure (ty : String) (memory64 wasmBigInt : Bool) : String :=
  let effTy := if isPointerTypeStr ty || ty == "*" then (if memory64 then "u64" else "u32") else ty
  match effTy with
  | "i1" | "i8" => "HEAP8"
  | "u8" => "HEAPU8"
  | "i16" => "HEAP16"
  | "u16" => "HEAPU16"
  | "i32" => "HEAP32"
  | "u32" => "HEAPU32"
  | "i64" | "i53" => if wasmBigInt then "HEAP64" else "HEAP32"
  | "u64" | "u53" => if wasmBigInt then "HEAPU64" else "HEAPU32"
  | "float" => "HEAPF32"
  | "double" => "HEAPF64"
  | _ => "HEAP32"

/-- Byte width of one element in a typed Emscripten heap view (always matches `getHeapForTypePure`, #49). -/
def getHeapElemSize (heap : String) : Nat :=
  match heap with
  | "HEAP8" | "HEAPU8" => 1
  | "HEAP16" | "HEAPU16" => 2
  | "HEAP32" | "HEAPU32" | "HEAPF32" => 4
  | "HEAP64" | "HEAPU64" | "HEAPF64" => 8
  | _ => 4

/-- Bit shift corresponding to element byte width (`1 → 0`, `2 → 1`, `4 → 2`, `8 → 3`). -/
def getHeapShiftForSize : Nat → Nat
  | 1 => 0
  | 2 => 1
  | 4 => 2
  | 8 => 3
  | _ => 2

def getHeapOffsetExpr (offset ty : String) (memory64Int : Int) (canAddress2GB : Bool)
    (wasmBigInt : Bool := true) : String :=
  let mem64 := memory64Int != 0
  let heap := getHeapForTypePure ty mem64 wasmBigInt
  let sz := getHeapElemSize heap
  if sz == 1 then offset
  else if memory64Int == 1 then
    match parseIntAuto offset with
    | some iv => toString (iv / sz)
    | none =>
      if offset.startsWith "(" && offset.endsWith ")" then
        s!"({offset}/{sz})"
      else
        s!"(({offset})/{sz})"
  else
    let sh := getHeapShiftForSize sz
    let op := if canAddress2GB then ">>>" else ">>"
    match parseIntAuto offset with
    | some iv => toString (iv / sz)
    | none =>
      if offset.startsWith "(" && offset.endsWith ")" then
        s!"({offset}{op}{sh})"
      else
        s!"(({offset}){op}{sh})"

def getFastValueExpr (a op b : String) : String :=
  if b == "0" && (op == "+" || op == "-") then a
  else if a == "0" && op == "+" then b
  else
    match parseIntAuto a, parseIntAuto b with
    | some ia, some ib =>
      match op with
      | "+" => toString (ia + ib)
      | "-" => toString (ia - ib)
      | "*" => toString (ia * ib)
      | _ => s!"(({a}){op}({b}))"
    | _, _ => s!"(({a}){op}({b}))"

private def castToBigIntExpr (val : String) : String :=
  match parseIntAuto (strTrim val) with
  | some iv =>
    if iv.natAbs < 9007199254740991 then s!"{strTrim val}n"
    else s!"BigInt({val})"
  | none => s!"BigInt({val})"

def makeGetValuePure (ptr pos ty : String) (unsigned : Bool)
    (memory64Int : Int) (canAddress2GB wasmBigInt : Bool) : String :=
  let mem64 := memory64Int != 0
  let effPtr := getFastValueExpr ptr "+" pos
  if ty == "i53" then
    s!"readI53FromI64({effPtr})"
  else if ty == "u53" then
    s!"readI53FromU64({effPtr})"
  else if isPointerTypeStr ty || ty == "*" then
    let heap := getHeapForTypePure ty mem64 wasmBigInt
    let raw := s!"{heap}[{getHeapOffsetExpr effPtr ty memory64Int canAddress2GB wasmBigInt}]"
    if mem64 then s!"Number({raw})" else raw
  else
    let effTy :=
      if unsigned then
        match ty with
        | "i8" => "u8" | "i16" => "u16" | "i32" => "u32" | "i64" => "u64" | other => other
      else ty
    let heap := getHeapForTypePure effTy mem64 wasmBigInt
    let idx := getHeapOffsetExpr effPtr effTy memory64Int canAddress2GB wasmBigInt
    s!"{heap}[{idx}]"

def makeSetValuePure (ptr pos value ty : String)
    (memory64Int : Int) (canAddress2GB wasmBigInt : Bool) : String :=
  let mem64 := memory64Int != 0
  let effPtr := getFastValueExpr ptr "+" pos
  if ty == "i53" || ty == "u53" then
    s!"writeI53ToI64({effPtr}, {value})"
  else if (ty == "i64" || ty == "u64") && !wasmBigInt then
    let lo := s!"({value}) >>> 0"
    let hi := s!"Math.floor(({value}) / 4294967296.0) >>> 0"
    let p0 := getHeapOffsetExpr effPtr "i32" memory64Int canAddress2GB false
    let p1 := getHeapOffsetExpr (getFastValueExpr effPtr "+" "4") "i32" memory64Int canAddress2GB false
    s!"(tempI64 = [{lo}, {hi}], HEAP32[{p0}] = tempI64[0], HEAP32[{p1}] = tempI64[1])"
  else
    let heap := getHeapForTypePure ty mem64 wasmBigInt
    let idx := getHeapOffsetExpr effPtr ty memory64Int canAddress2GB wasmBigInt
    if heap == "HEAP64" || heap == "HEAPU64" then
      s!"{heap}[{idx}] = {castToBigIntExpr value}"
    else
      s!"{heap}[{idx}] = {value}"

/--
Install ALL Emscripten `parseTools.mjs` compile-time helper functions into `env`!
Every helper from `src/parseTools.mjs` lines 1213-1275 is registered natively in Pure Lean 4.
-/
def installParseTools (env : JsScope) (cts : CompileTimeState) : IO Unit := do
  let s := cts.settings
  let mem64Int := s.getInt "MEMORY64"
  let mem64 := mem64Int != 0
  let canAddress2GB := s.getBool "CAN_ADDRESS_2GB"
  let wasmBigInt := s.getBool "WASM_BIGINT"
  let assertions := s.getBool "ASSERTIONS"
  let pthreads := s.getBool "PTHREADS"
  let wasmWorkers := s.getBool "WASM_WORKERS"
  let exportEs6 := s.getBool "EXPORT_ES6"

  -- Static hook arrays & addAt* helpers (expose real JS globals ATPRERUNS, ATINITS, etc. so postsets can .push/.unshift!)
  let regHook (arrName fnName : String) (ref : IO.Ref (Array String)) : IO Unit := do
    let arrVal ← env.mkArr #[]
    env.define arrName arrVal
    let _ ← env.defineNative fnName fun sc _ args => do
      let code ← sc.toJsString (args.getD 0 (.str ""))
      if !code.isEmpty then
        ref.modify (·.push code)
        if let .arr aid := arrVal then
          sc.setArr aid ((← sc.getArr aid).push (.str code))
      return .str ""

  regHook "ATMODULES" "addAtModule" cts.atModules
  regHook "ATPRERUNS" "addAtPreRun" cts.atPreRuns
  regHook "ATINITS" "addAtInit" cts.atInits
  regHook "ATPOSTCTORS" "addAtPostCtor" cts.atPostCtors
  regHook "ATMAINS" "addAtPreMain" cts.atMains
  regHook "ATPOSTRUNS" "addAtPostRun" cts.atPostRuns
  regHook "ATEXITS" "addAtExit" cts.atExits

  -- Diagnostics inside JS compiler
  let _ ← env.defineNative "assert" fun sc _ args => do
    if !(args.getD 0 .undef).isTruthy then
      let msg ← match args[1]? with
        | some v => sc.toJsString v
        | none => pure "assertion failed"
      throw (IO.userError s!"JS compiler assert failed: {msg}")
    return .undef
  let _ ← env.defineNative "warn" fun sc _ args => do
    cts.warningsRef.set true
    if cts.emitWarnings then
      let msg ← sc.toJsString (args.getD 0 (.str ""))
      IO.eprintln s!"warning: {msg}"
    return .undef
  let _ ← env.defineNative "warnOnce" fun sc _ args => do
    cts.warningsRef.set true
    if cts.emitWarnings then
      let msg ← sc.toJsString (args.getD 0 (.str ""))
      let seen ← cts.emittedWarnings.get
      if !seen.contains msg then
        cts.emittedWarnings.set (seen.insert msg)
        IO.eprintln s!"warning: {msg}"
    return .undef
  let _ ← env.defineNative "error" fun sc _ args => do
    let msg ← sc.toJsString (args.getD 0 (.str ""))
    throw (IO.userError s!"JS compiler error: {msg}")
  let _ ← env.defineNative "debugLog" fun _ _ _ => return .undef

  -- File reading helpers (`read`, `include`)
  let _ ← env.defineNative "read" fun sc _ args => do
    let fname ← sc.toJsString (args.getD 0 (.str ""))
    match ← findIncludeFile fname cts.srcDir cts.srcDir with
    | some p => return .str (← IO.FS.readFile p)
    | none =>
      if ← isRegularFile fname then return .str (← IO.FS.readFile fname)
      else return .str ""
  let _ ← env.defineNative "include" fun sc _ args => do
    let fname ← sc.toJsString (args.getD 0 (.str ""))
    match ← findIncludeFile fname cts.srcDir cts.srcDir with
    | some p =>
      let raw ← preprocessFile sc cts.srcDir p (emitWarnings := cts.emitWarnings)
      let mac ← processMacros sc s raw p.toString
      return .str mac
    | none => return .str ""

  -- Utility helpers from src/utility.mjs
  let _ ← env.defineNative "isJsOnlySymbol" fun sc _ args => do
    let nm ← sc.toJsString (args.getD 0 (.str ""))
    return .bool (nm.startsWith "$")
  let _ ← env.defineNative "isDecorator" fun sc _ args => do
    let nm ← sc.toJsString (args.getD 0 (.str ""))
    return .bool (strContainsSubstr nm "__" && !nm.startsWith "__")
  let _ ← env.defineNative "splitDecorator" fun sc _ args => do
    let nm ← sc.toJsString (args.getD 0 (.str ""))
    let decs := #["deps", "sig", "postset", "proxy", "async", "internal", "export", "const", "force", "docs", "i53abi", "nothrow", "noleakcheck", "user", "asm"]
    match decs.find? (fun d => nm.endsWith ("__" ++ d)) with
    | some d => sc.mkArr #[.str (strDropEnd nm (d.length + 2)), .str ("__" ++ d)]
    | none => return .null
  let _ ← env.defineNative "cDefine" fun sc _ args => do
    let nm ← sc.toJsString (args.getD 0 (.str ""))
    match ← sc.lookup? "C_DEFINES" with
    | some defs => sc.objGet defs nm
    | none => return .undef
  let _ ← env.defineNative "defineConsts" fun sc _ args => do
    let out ← sc.mkObj #[]
    if let .obj oid := args.getD 0 .undef then
      for (k, v) in (← sc.getObjPairs oid) do
        sc.objSet out k v
        sc.objSet out (k ++ "__const") (.bool true)
    return out
  let _ ← env.defineNative "defineInternalConsts" fun sc _ args => do
    let out ← sc.mkObj #[]
    if let .obj oid := args.getD 0 .undef then
      for (k, v) in (← sc.getObjPairs oid) do
        sc.objSet out k v
        sc.objSet out (k ++ "__const") (.bool true)
        sc.objSet out (k ++ "__internal") (.bool true)
    return out
  let _ ← env.defineNative "range" fun sc _ args => do
    let n := (max 0 (args.getD 0 (.num 0)).toIntVal).toNat
    let mut xs : Array JsVal := Array.mkEmpty n
    for i in [:n] do xs := xs.push (.num (Float.ofNat i))
    sc.mkArr xs

  -- Type & heap helpers
  let _ ← env.defineNative "isPointerType" fun sc _ args => do
    let ty ← sc.toJsString (args.getD 0 (.str ""))
    return .bool (isPointerTypeStr ty)
  let _ ← env.defineNative "isNiceIdent" fun sc _ args => do
    let nm ← sc.toJsString (args.getD 0 (.str ""))
    return .bool (isJsIdentifier nm)
  -- Real JS function so `{{{ getNativeTypeSize }}}` in liblegacy.js stringifies to valid JS!
  let _ ← evalJsProgramStr env
    "function getNativeTypeSize(type) { switch (type) { case 'i1': case 'i8': case 'u8': return 1; case 'i16': case 'u16': return 2; case 'i32': case 'u32': case 'float': return 4; case 'i64': case 'u64': case 'double': case 'i53': case 'u53': return 8; default: if (type[type.length - 1] === '*') return POINTER_SIZE; if (type[0] === 'i') { var bits = Number(type.slice(1)); return bits / 8; } return 0; } }"
    "<parseTools:getNativeTypeSize>"
  let _ ← env.defineNative "getBitWidth" fun sc _ args => do
    let ty ← sc.toJsString (args.getD 0 (.str "i32"))
    if ty == "i53" || ty == "u53" then return .num 53.0
    return .num (Float.ofNat (getNativeTypeSizePure ty mem64 * 8))
  let _ ← env.defineNative "getHeapForType" fun sc _ args => do
    let ty ← sc.toJsString (args.getD 0 (.str "i32"))
    return .str (getHeapForTypePure ty mem64 wasmBigInt)
  let _ ← env.defineNative "getHeapOffset" fun sc _ args => do
    let off ← sc.toJsString (args.getD 0 (.str "0"))
    let ty ← sc.toJsString (args.getD 1 (.str "i32"))
    return .str (getHeapOffsetExpr off ty mem64Int canAddress2GB wasmBigInt)
  let _ ← env.defineNative "getFastValue" fun sc _ args => do
    let a ← sc.toJsString (args.getD 0 (.str "0"))
    let op ← sc.toJsString (args.getD 1 (.str "+"))
    let b ← sc.toJsString (args.getD 2 (.str "0"))
    return .str (getFastValueExpr a op b)
  let _ ← env.defineNative "calcFastOffset" fun sc _ args => do
    let ptr ← sc.toJsString (args.getD 0 (.str "0"))
    let pos ← sc.toJsString (args.getD 1 (.str "0"))
    return .str (getFastValueExpr ptr "+" pos)
  let _ ← env.defineNative "makeGetValue" fun sc _ args => do
    let ptr ← sc.toJsString (args.getD 0 (.str "0"))
    let pos ← sc.toJsString (args.getD 1 (.str "0"))
    let ty ← sc.toJsString (args.getD 2 (.str "i32"))
    let unsigned := (args.getD 4 (.bool false)).isTruthy
    return .str (makeGetValuePure ptr pos ty unsigned mem64Int canAddress2GB wasmBigInt)
  let _ ← env.defineNative "makeSetValue" fun sc _ args => do
    let ptr ← sc.toJsString (args.getD 0 (.str "0"))
    let pos ← sc.toJsString (args.getD 1 (.str "0"))
    let val ← sc.toJsString (args.getD 2 (.str "0"))
    let ty ← sc.toJsString (args.getD 3 (.str "i32"))
    return .str (makeSetValuePure ptr pos val ty mem64Int canAddress2GB wasmBigInt)
  let _ ← env.defineNative "makeHEAPView" fun sc _ args => do
    let which ← sc.toJsString (args.getD 0 (.str "U8"))
    let start ← sc.toJsString (args.getD 1 (.str "0"))
    let stop ← sc.toJsString (args.getD 2 (.str "0"))
    let ty := match which with
      | "8" => "i8" | "U8" => "u8" | "16" => "i16" | "U16" => "u16"
      | "32" => "i32" | "U32" => "u32" | "64" => "i64" | "U64" => "u64"
      | "F32" => "float" | "F64" => "double" | _ => "u8"
    let heap := getHeapForTypePure ty mem64 wasmBigInt
    let sExpr := getHeapOffsetExpr start ty mem64Int canAddress2GB wasmBigInt
    let eExpr := getHeapOffsetExpr stop ty mem64Int canAddress2GB wasmBigInt
    return .str s!"{heap}.subarray(({sExpr}), {eExpr})"
  let _ ← env.defineNative "getHeapViewOrCopy" fun sc _ args => do
    let heap ← sc.toJsString (args.getD 0 (.str "HEAPU8"))
    let start ← sc.toJsString (args.getD 1 (.str "0"))
    let stop ← sc.toJsString (args.getD 2 (.str "0"))
    let fn := if s.getBool "SHARED_MEMORY" then "slice" else "subarray"
    return .str s!"{heap}.{fn}({start}, {stop})"

  -- 64-bit pointer & i64 helpers
  let _ ← env.defineNative "from64" fun sc _ args => do
    let x ← sc.toJsString (args.getD 0 (.str ""))
    return .str (if mem64 then s!"{x} = Number({x});" else "")
  let _ ← env.defineNative "from64Expr" fun sc _ args => do
    let x ← sc.toJsString (args.getD 0 (.str ""))
    return .str (if mem64 then s!"Number({x})" else x)
  let _ ← env.defineNative "to64" fun sc _ args => do
    let x ← sc.toJsString (args.getD 0 (.str ""))
    return .str (if mem64 then s!"BigInt({x})" else x)
  let _ ← env.defineNative "toIndexType" fun sc _ args => do
    let x ← sc.toJsString (args.getD 0 (.str ""))
    return .str (if mem64 then s!"BigInt({x})" else x)
  let _ ← env.defineNative "splitI64" fun sc _ args => do
    let x ← sc.toJsString (args.getD 0 (.str ""))
    return .str (if wasmBigInt then castToBigIntExpr x else s!"{x} >>> 0, ({x} / 4294967296) >>> 0")
  let _ ← env.defineNative "defineI64Param" fun sc _ args => do
    let nm ← sc.toJsString (args.getD 0 (.str "x"))
    return .str (if wasmBigInt then nm else s!"{nm}_low, {nm}_high")
  let _ ← env.defineNative "receiveI64ParamAsI53" fun sc _ args => do
    let nm ← sc.toJsString (args.getD 0 (.str "x"))
    let onErr ← sc.toJsString (args.getD 1 (.str ""))
    let unsigned := (args.getD 2 (.bool false)).isTruthy
    let conv := if wasmBigInt then
        s!"{nm} = bigintToI53Checked({nm});"
      else if unsigned then
        s!"{nm} = convertI32PairToI53Checked({nm}_low, {nm}_high);"
      else
        s!"{nm} = convertI32PairToI53Checked({nm}_low, {nm}_high);"
    if onErr.isEmpty then return .str conv
    else return .str s!"{conv}\n  if (isNaN({nm})) return {onErr};"
  let _ ← env.defineNative "receiveI64ParamAsI53Unchecked" fun sc _ args => do
    let nm ← sc.toJsString (args.getD 0 (.str "x"))
    let unsigned := (args.getD 1 (.bool false)).isTruthy
    if wasmBigInt then return .str s!"{nm} = Number({nm});"
    else if unsigned then return .str s!"{nm} = ({nm}_low >>> 0) + {nm}_high * 4294967296;"
    else return .str s!"{nm} = ({nm}_low >>> 0) + ({nm}_high | 0) * 4294967296;"
  let _ ← env.defineNative "makeReturn64" fun sc _ args => do
    let val ← sc.toJsString (args.getD 0 (.str "0"))
    if wasmBigInt then return .str s!"BigInt({val})"
    else return .str s!"(tempDouble = {val}, setTempRet0((tempDouble / 4294967296) | 0), tempDouble >>> 0)"

  -- Control flow, dynCall, eval, throw, charCode, indentify
  let _ ← env.defineNative "charCode" fun sc _ args => do
    let str ← sc.toJsString (args.getD 0 (.str ""))
    match str.toList.head? with
    | some c => return .num (Float.ofNat c.toNat)
    | none => return .num 0.0
  let _ ← env.defineNative "indentify" fun sc _ args => do
    let txt ← sc.toJsString (args.getD 0 (.str ""))
    let n := (args.getD 1 (.num 2)).toIntVal.toNat
    let pad := String.ofList (List.replicate n ' ')
    return .str ("\n".intercalate ((txt.splitOn "\n").map (pad ++ ·)))
  let _ ← env.defineNative "makeDynCall" fun sc _ args => do
    let origSig ← sc.toJsString (args.getD 0 (.str "v"))
    let ptrArg := args.getD 1 .undef
    let ptr ← match ptrArg with | .undef => pure "" | v => sc.toJsString v
    let promising := (args.getD 2 (.bool false)).isTruthy
    let mem64 := s.getBool "MEMORY64"
    let sigChars := origSig.toList
    let retCh := sigChars.headD 'v'
    let paramChs := sigChars.tailD []
    let argList := ", ".intercalate ((List.range paramChs.length).map fun i => s!"a{i + 1}")
    let needRtnConv := mem64 && retCh == 'p'
    let needArgConv := mem64 && sigChars.contains 'p'
    let callArgList :=
      if needArgConv then
        ", ".intercalate ((List.range paramChs.length).map fun i =>
          if paramChs[i]! == 'p' then s!"BigInt(a{i + 1})" else s!"a{i + 1}")
      else argList
    let normSig := String.ofList (sigChars.map fun c => if c == 'p' then (if mem64 then 'j' else 'i') else c)
    if ptr.isEmpty then
      if s.getBool "DYNCALLS" then
        return .str s!"((cb{if argList.isEmpty then "" else ", " ++ argList}) => getDynCaller('{normSig}', cb)({callArgList}))"
      else
        return .str s!"((cb{if argList.isEmpty then "" else ", " ++ argList}) => getWasmTableEntry(cb)({callArgList}))"
    if s.getBool "DYNCALLS" then
      let dc := s!"dynCall_{normSig}"
      if paramChs.isEmpty then
        return .str s!"(() => {dc}({ptr}))"
      else
        return .str s!"(({argList}) => {dc}({ptr}, {callArgList}))"
    let entry :=
      if promising then s!"Asyncify.makeAsyncFunction(getWasmTableEntry({ptr}))"
      else s!"getWasmTableEntry({ptr})"
    if needArgConv then
      if needRtnConv then
        if promising then
          return .str s!"(({argList}) => {entry}({callArgList}).then(Number))"
        else
          return .str s!"(({argList}) => Number({entry}({callArgList})))"
      else
        return .str s!"(({argList}) => {entry}({callArgList}))"
    return .str entry
  let _ ← env.defineNative "makeThrow" fun sc _ args => do
    let what ← sc.toJsString (args.getD 0 (.str ""))
    return .str s!"throw {what};"
  let _ ← env.defineNative "makeEval" fun sc _ args => do
    let code ← sc.toJsString (args.getD 0 (.str ""))
    return .str code
  let _ ← env.defineNative "modifyJSFunction" fun sc _ args => do
    let fnStr ← sc.toJsString (args.getD 0 (.str ""))
    let cb := args.getD 1 .undef
    let trimmed := strTrim fnStr
    let (asyncPrefix, withoutAsync) :=
      if trimmed.startsWith "async " then ("async ", strTrim (strDrop trimmed 6))
      else ("", trimmed)
    let lpParts := withoutAsync.splitOn "("
    let (argStr, afterParen) := match lpParts with
      | _ :: rest =>
        let afterL := "(".intercalate rest
        let rpParts := afterL.splitOn ")"
        match rpParts with
        | a :: tail => (a, strTrim (")".intercalate tail))
        | [] => ("", "")
      | [] => ("", "")
    let afterArrow :=
      if afterParen.startsWith "=>" then strTrim (strDrop afterParen 2)
      else afterParen
    let oneliner := !afterArrow.startsWith "{"
    let body :=
      if oneliner then afterArrow
      else
        let inner := strDrop afterArrow 1
        let trimmedEnd := strTrim inner
        if trimmedEnd.endsWith "}" then strDropEnd trimmedEnd 1 else trimmedEnd
    let res ← callJsVal sc cb .undef #[.str argStr, .str body, .str asyncPrefix, .bool oneliner]
    return .str (← sc.toJsString res)

  -- Module receiving & symbol checks
  let incomingSet := Std.HashSet.ofList (s.getList "INCOMING_MODULE_JS_API").toList
  let allExported := Std.HashSet.ofList ((s.getList "EXPORTED_FUNCTIONS") ++ (s.getList "EXPORTED_RUNTIME_METHODS")).toList
  let wasmExportsSet := Std.HashSet.ofList (s.getList "WASM_EXPORTS").toList

  let _ ← env.defineNative "expectToReceiveOnModule" fun sc _ args => do
    let nm ← sc.toJsString (args.getD 0 (.str ""))
    return .bool (incomingSet.contains nm)
  let _ ← env.defineNative "makeModuleReceive" fun sc _ args => do
    let loc ← sc.toJsString (args.getD 0 (.str ""))
    let modNm ← match args[1]? with
      | some v => if v.isTruthy then sc.toJsString v else pure loc
      | none => pure loc
    if incomingSet.contains modNm then
      return .str s!"if (Module['{modNm}']) {loc} = Module['{modNm}'];"
    else return .str ""
  let _ ← env.defineNative "makeModuleReceiveExpr" fun sc _ args => do
    let nm ← sc.toJsString (args.getD 0 (.str ""))
    let defVal ← sc.toJsString (args.getD 1 (.str "undefined"))
    if incomingSet.contains nm then return .str s!"Module['{nm}'] || {defVal}"
    else return .str defVal
  let _ ← env.defineNative "makeModuleReceiveWithVar" fun sc _ args => do
    let loc ← sc.toJsString (args.getD 0 (.str ""))
    let modNm ← match args[1]? with
      | some v => if v.isTruthy then sc.toJsString v else pure loc
      | none => pure loc
    let defVal ← match args[2]? with
      | some v => if v.isTruthy then sc.toJsString v else pure ""
      | none => pure ""
    let decl := if defVal.isEmpty then s!"var {loc};" else s!"var {loc} = {defVal};"
    if incomingSet.contains modNm then
      cts.atModules.modify (·.push s!"if (Module['{modNm}']) {loc} = Module['{modNm}'];")
    return .str decl
  let _ ← env.defineNative "makeRemovedFSAssert" fun sc _ args => do
    let fsName ← sc.toJsString (args.getD 0 (.str ""))
    let low := fsName.toLower
    let jsLibs := s.getList "JS_LIBRARIES"
    if jsLibs.any (fun p => p.endsWith s!"lib{low}.js") then return .str ""
    return .str s!"var {fsName} = '{fsName} is no longer included by default; build with -l{low}.js';"
  let _ ← env.defineNative "hasExportedSymbol" fun sc _ args => do
    let nm ← sc.toJsString (args.getD 0 (.str ""))
    return .bool (allExported.contains nm || allExported.contains ("_" ++ nm) || wasmExportsSet.contains nm)
  let _ ← env.defineNative "isSymbolNeeded" fun sc _ args => do
    let nm ← sc.toJsString (args.getD 0 (.str ""))
    let defInc := s.getList "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE"
    return .bool (allExported.contains nm || defInc.contains nm || s.getBool "INCLUDE_FULL_LIBRARY")
  let _ ← env.defineNative "makeRetainedCompilerSettings" fun _ _ _ => do
    let retained := s.getList "RETAIN_COMPILER_SETTINGS"
    let mut pairs : Array String := #[]
    for k in retained do
      pairs := pairs.push s!"'{k}': {(s.get k).toJson.compress}"
    return .str ("{" ++ ", ".intercalate pairs.toList ++ "}")

  -- Async / keepalive / thread / environment helpers
  let _ ← env.defineNative "asyncIf" fun _ _ args =>
    return .str (if (args.getD 0 .undef).isTruthy then "async " else "")
  let _ ← env.defineNative "awaitIf" fun _ _ args =>
    return .str (if (args.getD 0 .undef).isTruthy then "await " else "")
  let useKeepalive := !s.getBool "MINIMAL_RUNTIME" && (s.getBool "EXIT_RUNTIME" || s.getBool "PTHREADS")
  let _ ← env.defineNative "useRuntimeKeepaliveStack" fun _ _ _ =>
    return .bool useKeepalive
  let _ ← env.defineNative "runtimeKeepalivePush" fun _ _ _ =>
    return .str (if useKeepalive then "runtimeKeepalivePush();" else "")
  let _ ← env.defineNative "runtimeKeepalivePop" fun _ _ _ =>
    return .str (if useKeepalive then "runtimeKeepalivePop();" else "")

  let envWorkerExpr : String :=
    let parts := (if pthreads then ["ENVIRONMENT_IS_PTHREAD"] else []) ++
                 (if wasmWorkers then ["ENVIRONMENT_IS_WASM_WORKER"] else [])
    if parts.isEmpty then "false" else "(" ++ "||".intercalate parts ++ ")"
  let envMainExpr : String := s!"(!{envWorkerExpr})"

  let _ ← env.defineNative "ENVIRONMENT_IS_WORKER_THREAD" fun _ _ _ => return .str envWorkerExpr
  let _ ← env.defineNative "ENVIRONMENT_IS_MAIN_THREAD" fun _ _ _ => return .str envMainExpr
  let _ ← env.defineNative "runIfMainThread" fun sc _ args => do
    let code ← sc.toJsString (args.getD 0 (.str ""))
    if pthreads || wasmWorkers then return .str s!"if ({envMainExpr}) \{\n{code}\n}"
    else return .str code
  let _ ← env.defineNative "runIfWorkerThread" fun sc _ args => do
    let code ← sc.toJsString (args.getD 0 (.str ""))
    if pthreads || wasmWorkers then return .str s!"if ({envWorkerExpr}) \{\n{code}\n}"
    else return .str ""

  let _ ← env.defineNative "getEntryFunction" fun _ _ _ => do
    let entry :=
      if s.getBool "STANDALONE_WASM" then
        if s.getBool "EXPECT_MAIN" then "_start" else "_initialize"
      else if s.getBool "PROXY_TO_PTHREAD" then "_emscripten_proxy_main"
      else "main"
    if s.getBool "MAIN_MODULE" then return .str s!"resolveGlobalSymbol('{entry}').sym;"
    else return .str s!"_{entry}"

  let _ ← env.defineNative "nodeDetectionCode" fun _ _ _ => do
    if s.getStr "ENVIRONMENT" == "node" && !assertions then return .str "true"
    else return .str "globalThis.process?.versions?.node && globalThis.process?.type != 'renderer'"
  let _ ← env.defineNative "nodePthreadDetection" fun _ _ _ =>
    return .str (if exportEs6 then "(await import('node:worker_threads')).workerData === 'em-pthread'"
                 else "require('node:worker_threads').workerData === 'em-pthread'")
  let _ ← env.defineNative "nodeWWDetection" fun _ _ _ =>
    return .str (if exportEs6 then "(await import('node:worker_threads')).workerData === 'em-ww'"
                 else "require('node:worker_threads').workerData === 'em-ww'")
  let _ ← env.defineNative "wasmWorkerDetection" fun _ _ _ =>
    return .str (if assertions then "globalThis.name?.startsWith('em-ww')" else "globalThis.name == 'em-ww'")
  let _ ← env.defineNative "pthreadDetection" fun _ _ _ =>
    return .str (if assertions then "globalThis.name?.startsWith('em-pthread')" else "globalThis.name == 'em-pthread'")

  let _ ← env.defineNative "makeExportAliases" fun _ _ _ => do
    let aliases ← cts.nativeAliases.get
    let mut res := ""
    for (aliasName, target) in aliases.toList do
      if assertions then
        res := res ++ s!"  assert(wasmExports['{target}'], 'alias target \"{target}\" not found in wasmExports');\n"
      res := res ++ s!"  globalThis['{aliasName}'] = wasmExports['{target}'];\n"
    return .str res

  -- Remaining parseTools.mjs & parseTools_legacy.mjs helpers
  let isNumberStr (x : String) : Bool :=
    let t := strTrim x
    if t.isEmpty then false
    else if t == "NaN" || t == "Infinity" || t == "-Infinity" then true
    else
      let s' := if t.startsWith "-" || t.startsWith "+" then strDrop t 1 else t
      !s'.isEmpty && s'.all fun c => c.isDigit || c == '.' || c == 'e' || c == 'E' || c == '+' || c == '-'

  let ensureDotStr (v : String) : String :=
    if v.contains '.' || v.contains 'I' || v.contains 'N' then v
    else
      match v.splitOn "e" with
      | [a, b] => s!"{a}.0e{b}"
      | _ => v ++ ".0"

  let asmEnsureFloatStr (v ty : String) : String :=
    if !isNumberStr v then v
    else if ty == "float" then
      if v == "0" then "Math.fround(0)" else s!"Math.fround({ensureDotStr v})"
    else if ty == "double" then ensureDotStr v
    else v

  let _ ← env.defineNative "makeInlineCalculation" fun sc _ args => do
    let expr ← sc.toJsString (args.getD 0 (.str ""))
    let value ← sc.toJsString (args.getD 1 (.str ""))
    let tempVar ← sc.toJsString (args.getD 2 (.str "tempDouble"))
    if !isJsIdentifier value then
      let expr' := s!"{tempVar} = {value},{expr}"
      return .str s!"({expr'.replace "VALUE" tempVar})"
    else
      return .str s!"({expr.replace "VALUE" value})"

  let _ ← env.defineNative "castToBigInt" fun sc _ args => do
    let x ← sc.toJsString (args.getD 0 (.str "0"))
    match parseIntAuto (strTrim x) with
    | some iv =>
      if iv > -9007199254740991 && iv < 9007199254740991 then
        return .str s!"{strTrim x}n"
      else
        return .str s!"BigInt({x})"
    | none => return .str s!"BigInt({x})"

  let _ ← env.defineNative "ensureDot" fun sc _ args => do
    return .str (ensureDotStr (← sc.toJsString (args.getD 0 (.str "0"))))

  let _ ← env.defineNative "isNumber" fun sc _ args => do
    match args.getD 0 .undef with
    | .num _ => return .bool true
    | v => return .bool (isNumberStr (← sc.toJsString v))

  let _ ← env.defineNative "asmEnsureFloat" fun sc _ args => do
    let v ← sc.toJsString (args.getD 0 (.str "0"))
    let ty ← sc.toJsString (args.getD 1 (.str "double"))
    return .str (asmEnsureFloatStr v ty)

  let _ ← env.defineNative "asmCoercion" fun sc _ args => do
    let v ← sc.toJsString (args.getD 0 (.str "0"))
    let ty ← sc.toJsString (args.getD 1 (.str "i32"))
    if ty == "void" then return .str v
    else if ty == "float" || ty == "double" then
      if isNumberStr v then return .str (asmEnsureFloatStr v ty)
      else if ty == "float" then return .str s!"Math.fround({v})"
      else return .str s!"(+({v}))"
    else
      return .str s!"(({v})|0)"

  let _ ← env.defineNative "asmFloatToInt" fun sc _ args => do
    let x ← sc.toJsString (args.getD 0 (.str "0"))
    return .str s!"(~~({x}))"

  let _ ← env.defineNative "checkReceiving" fun sc _ args => do
    let nm ← sc.toJsString (args.getD 0 (.str ""))
    if assertions && !incomingSet.contains nm then
      return .str s!"assert(!Module['{nm}'], 'Module.{nm} was not in INCOMING_MODULE_JS_API');"
    else
      return .str ""

  let _ ← env.defineNative "buildStringArray" fun sc _ args => do
    match args.getD 0 .undef with
    | .arr aid =>
      let xs ← sc.getArr aid
      if xs.isEmpty then return .str "[]"
      else
        let mut ss : Array String := #[]
        for x in xs do ss := ss.push (← sc.toJsString x)
        return .str ("['" ++ "','".intercalate ss.toList ++ "']")
    | _ => return .str "[]"

  let _ ← env.defineNative "receiveI64ParamAsDouble" fun sc _ args => do
    let nm ← sc.toJsString (args.getD 0 (.str "x"))
    if wasmBigInt then return .str s!"{nm} = Number({nm});"
    else return .str s!"var {nm} = {nm}_high * 0x100000000 + ({nm}_low >>> 0);"

  let _ ← env.defineNative "receiveI64ParamAsI32s" fun sc _ args => do
    let nm ← sc.toJsString (args.getD 0 (.str "x"))
    if wasmBigInt then
      return .str s!"var {nm}_low = Number({nm} & 0xffffffffn) | 0, {nm}_high = Number({nm} >> 32n) | 0;"
    else
      return .str ""

  let _ ← env.defineNative "makeMalloc" fun sc _ args => do
    let param ← sc.toJsString (args.getD 1 (.str "0"))
    return .str s!"_malloc({param})"

  let _ ← env.defineNative "runOnMainThread" fun sc _ args => do
    let code ← sc.toJsString (args.getD 0 (.str ""))
    if pthreads || wasmWorkers then return .str s!"if ({envMainExpr}) \{\n{code}\n}"
    else return .str code

end LeanEmscripten.Js
