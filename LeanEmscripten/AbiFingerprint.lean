import LeanEmscripten.Settings
import LeanEmscripten.Cmdline

namespace LeanEmscripten

/-!
# Canonical ABI Fingerprint (`LeanEmscripten.AbiFingerprint`)

Single source of truth for every ABI-significant compiler/linker configuration dimension
shared across `Cache.lean`, `SystemLibs.lean`, and `Ports.lean`.

Design invariant (proved in `LeanEmscripten/Proofs/DriverAndAbi.lean`):
- `AbiFingerprint.toCacheKey` is **injective** (`a.toCacheKey = b.toCacheKey → a = b`).
- `AbiFingerprint.toClangFlags` is a pure function of `AbiFingerprint`, so any two
  configurations producing different ABI clang flags necessarily produce distinct
  cache keys (`a.toClangFlags ≠ b.toClangFlags → a.toCacheKey ≠ b.toCacheKey`).
- `PortAbiKey.toCachePath` is **injective** on `(libDirRelative, portSuffix)`, closing
  cross-ABI port archive cache poisoning (`#50`, `#51`).

Total module: `0 partial`, `0 !`.
-/

/-- Threading / shared-memory ABI mode. -/
inductive ThreadMode where
  | single
  | wasmWorkers
  | pthreads
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Exception handling ABI mode. -/
inductive EhMode where
  | none
  | emscripten
  | wasmLegacy
  | wasmExnref
  deriving BEq, DecidableEq, Repr, Inhabited

/-- `setjmp`/`longjmp` ABI mode. -/
inductive LongjmpMode where
  | none
  | emscripten
  | wasmLegacy
  | wasmExnref
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Link-time optimization ABI mode. -/
inductive LtoMode where
  | none
  | thin
  | full
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Allocator ABI variant. -/
inductive MallocVariant where
  | none
  | dlmalloc
  | emmalloc
  | emmallocDebug
  | emmallocMemvalidate
  | emmallocVerbose
  | emmallocMemvalidateVerbose
  | mimalloc
  | mimallocNewThrows
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Canonical ABI fingerprint governing cache directories, system libraries, and ports. -/
structure AbiFingerprint where
  memory64       : Bool := false
  threadMode     : ThreadMode := .single
  ehMode         : EhMode := .none
  longjmpMode    : LongjmpMode := .none
  lto            : LtoMode := .none
  pic            : Bool := false
  rtti           : Bool := true
  standaloneWasm : Bool := false
  assertions     : Bool := false
  asan           : Bool := false
  tracing        : Bool := false
  mallocVariant  : MallocVariant := .dlmalloc
  deriving BEq, DecidableEq, Repr, Inhabited

def ThreadMode.tag : ThreadMode → String
  | .single      => "st"
  | .wasmWorkers => "ww"
  | .pthreads    => "mt"

def EhMode.tag : EhMode → String
  | .none       => "noeh"
  | .emscripten => "emeh"
  | .wasmLegacy => "legeh"
  | .wasmExnref => "exneh"

def LongjmpMode.tag : LongjmpMode → String
  | .none       => "nosj"
  | .emscripten => "emsj"
  | .wasmLegacy => "legsj"
  | .wasmExnref => "exnsj"

def LtoMode.tag : LtoMode → String
  | .none => "nolto"
  | .thin => "thinlto"
  | .full => "lto"

def MallocVariant.tag : MallocVariant → String
  | .none                       => "mnone"
  | .dlmalloc                   => "dl"
  | .emmalloc                   => "em"
  | .emmallocDebug              => "emdbg"
  | .emmallocMemvalidate        => "emmv"
  | .emmallocVerbose            => "emv"
  | .emmallocMemvalidateVerbose => "emmvv"
  | .mimalloc                   => "mi"
  | .mimallocNewThrows          => "mint"

def boolTag (b : Bool) : String :=
  if b then "1" else "0"

/-- Ordered 12-component list of `/`-free ABI tags encoding every field of `AbiFingerprint`. -/
def AbiFingerprint.toCacheKeyFields (fp : AbiFingerprint) : List String :=
  [ boolTag fp.memory64, fp.threadMode.tag, fp.ehMode.tag, fp.longjmpMode.tag,
    fp.lto.tag, boolTag fp.pic, boolTag fp.rtti, boolTag fp.standaloneWasm,
    boolTag fp.assertions, boolTag fp.asan, boolTag fp.tracing, fp.mallocVariant.tag ]

/--
Bijective canonical cache key string encoding EVERY field of `AbiFingerprint`
with fixed positional `/` separators (no field tag contains `/`).
-/
def AbiFingerprint.toCacheKey (fp : AbiFingerprint) : String :=
  "/".intercalate fp.toCacheKeyFields

/-- Upstream-compatible sysroot library subdirectory (`sysroot/lib/wasm{32,64}-emscripten[/lto][-pic]`). -/
def AbiFingerprint.toLibDirRelative (fp : AbiFingerprint) : String :=
  let arch := if fp.memory64 then "wasm64-emscripten" else "wasm32-emscripten"
  let ltoParts : List String :=
    match fp.lto with
    | .none => []
    | .thin => ["thinlto"]
    | .full => ["lto"]
  let picParts : List String := if fp.pic then ["pic"] else []
  let subParts := ltoParts ++ picParts
  if subParts.isEmpty then
    s!"sysroot/lib/{arch}"
  else
    s!"sysroot/lib/{arch}/{"-".intercalate subParts}"

/--
Port-specific ABI key covering every ABI dimension that influences port compilation
(`memory64`, `lto`, `pic`, `threadMode`, `ehMode`, `longjmpMode`, `rtti`).
-/
structure PortAbiKey where
  memory64    : Bool := false
  lto         : LtoMode := .none
  pic         : Bool := false
  threadMode  : ThreadMode := .single
  ehMode      : EhMode := .none
  longjmpMode : LongjmpMode := .none
  rtti        : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Extract the `PortAbiKey` projection from an `AbiFingerprint`. -/
def AbiFingerprint.toPortAbiKey (fp : AbiFingerprint) : PortAbiKey := {
  memory64 := fp.memory64
  lto := fp.lto
  pic := fp.pic
  threadMode := fp.threadMode
  ehMode := fp.ehMode
  longjmpMode := fp.longjmpMode
  rtti := fp.rtti
}

/-- Ordered 7-component list of `/`-free ABI tags encoding every field of `PortAbiKey`. -/
def PortAbiKey.toCanonicalFields (k : PortAbiKey) : List String :=
  [ boolTag k.memory64, k.lto.tag, boolTag k.pic, k.threadMode.tag,
    k.ehMode.tag, k.longjmpMode.tag, boolTag k.rtti ]

/-- Canonical `/`-separated tag uniquely identifying all 7 fields of `PortAbiKey`. -/
def PortAbiKey.toCanonicalTag (k : PortAbiKey) : String :=
  "/".intercalate k.toCanonicalFields

/-- Upstream-compatible sysroot library subdirectory determined by `PortAbiKey`. -/
def PortAbiKey.toLibDirRelative (k : PortAbiKey) : String :=
  let arch := if k.memory64 then "wasm64-emscripten" else "wasm32-emscripten"
  let ltoParts : List String :=
    match k.lto with
    | .none => []
    | .thin => ["thinlto"]
    | .full => ["lto"]
  let picParts : List String := if k.pic then ["pic"] else []
  let subParts := ltoParts ++ picParts
  if subParts.isEmpty then
    s!"sysroot/lib/{arch}"
  else
    s!"sysroot/lib/{arch}/{"-".intercalate subParts}"

/--
Unambiguous, provably injective filename suffix appended to port `.a` archives for all ABI dimensions
not already separated by `toLibDirRelative` (`threadMode`, `ehMode`, `longjmpMode`, `rtti`).
Defaults (`single`, `noeh`, `emscripten` SjLj, `rtti=true` matching `USE_RTTI=1` in `settings.js`) produce `""`
so upstream default filenames (e.g. `libz.a`, `libSDL2_image-jpg-png-mt.a`) remain unchanged while any ABI
change gets a distinct archive (`#50`, `#51`).
-/
def PortAbiKey.toArchiveSuffix (k : PortAbiKey) : String :=
  let parts : List String :=
    (match k.threadMode with | .single => [] | .wasmWorkers => ["ww"] | .pthreads => ["mt"]) ++
    (match k.ehMode with | .none => [] | .emscripten => ["emeh"] | .wasmLegacy => ["legeh"] | .wasmExnref => ["exneh"]) ++
    (match k.longjmpMode with | .emscripten => [] | .none => ["nosjlj"] | .wasmLegacy => ["legacysjlj"] | .wasmExnref => ["wasmsjlj"]) ++
    (if k.rtti then [] else ["nortti"])
  if parts.isEmpty then "" else "-" ++ ("-".intercalate parts)

/-- Target triple determined solely by `memory64`. -/
def AbiFingerprint.targetTriple (fp : AbiFingerprint) : String :=
  if fp.memory64 then "wasm64-unknown-emscripten" else "wasm32-unknown-emscripten"

/-- Canonical Clang ABI flags derived purely from `AbiFingerprint`. -/
def AbiFingerprint.toClangFlags (fp : AbiFingerprint) : Array String :=
  Array.flatten #[
    #["-target", fp.targetTriple],
    match fp.threadMode with
    | .pthreads    => #["-pthread", "-D__EMSCRIPTEN_SHARED_MEMORY__=1"]
    | .wasmWorkers => #["-matomics", "-mbulk-memory", "-D__EMSCRIPTEN_SHARED_MEMORY__=1", "-D__EMSCRIPTEN_WASM_WORKERS__=1"]
    | .single      => #["-mthread-model", "single", "-fno-threadsafe-statics"],
    match fp.ehMode with
    | .none       => #["-fno-exceptions"]
    | .emscripten => #["-femscripten-exceptions"]
    | .wasmLegacy => #["-fwasm-exceptions", "-mllvm", "-wasm-use-legacy-eh"]
    | .wasmExnref => #["-fwasm-exceptions", "-mllvm", "-wasm-use-legacy-eh=0"],
    match fp.longjmpMode with
    | .none       => #[]
    | .emscripten => #["-mllvm", "-enable-emscripten-sjlj"]
    | .wasmLegacy => #["-mllvm", "-wasm-enable-sjlj", "-mllvm", "-wasm-use-legacy-eh", "-D__WASM_SJLJ__"]
    | .wasmExnref => #["-mllvm", "-wasm-enable-sjlj", "-mllvm", "-wasm-use-legacy-eh=0", "-D__WASM_SJLJ__"],
    match fp.lto with
    | .none => #[]
    | .thin => #["-flto=thin"]
    | .full => #["-flto=full"],
    if fp.pic then #["-fPIC", "-fvisibility=default"] else #[],
    if fp.rtti then #["-frtti"] else #["-fno-rtti"],
    if fp.asan then #["-fsanitize=address"] else #[],
    if fp.tracing then #["-D__EMSCRIPTEN_TRACING__=1"] else #[]
  ]

/-- Parse `MallocVariant` from `MALLOC` and `MIMALLOC_NEW_THROWS` settings. -/
def MallocVariant.fromSettings (s : SettingsManager) : MallocVariant :=
  match s.getStr "MALLOC" with
  | "none"                         => .none
  | "emmalloc"                     => .emmalloc
  | "emmalloc-debug"               => .emmallocDebug
  | "emmalloc-memvalidate"         => .emmallocMemvalidate
  | "emmalloc-verbose"             => .emmallocVerbose
  | "emmalloc-memvalidate-verbose" => .emmallocMemvalidateVerbose
  | "mimalloc"                     => if s.getBool "MIMALLOC_NEW_THROWS" then .mimallocNewThrows else .mimalloc
  | _                              => .dlmalloc

/-- Construct the canonical `AbiFingerprint` from active `SettingsManager` and `EmccOptions`. -/
def AbiFingerprint.fromSettings (s : SettingsManager) (opts : EmccOptions) : AbiFingerprint :=
  let threadMode : ThreadMode :=
    if s.getBool "PTHREADS" then .pthreads
    else if s.getBool "SHARED_MEMORY" then .wasmWorkers
    else .single
  let ehMode : EhMode :=
    if s.getBool "WASM_EXCEPTIONS" then
      if s.getBool "WASM_LEGACY_EXCEPTIONS" then .wasmLegacy else .wasmExnref
    else if s.getInt "DISABLE_EXCEPTION_CATCHING" == 1 then
      .none
    else
      .emscripten
  let longjmpMode : LongjmpMode :=
    match s.getStr "SUPPORT_LONGJMP" with
    | "wasm" => if s.getBool "WASM_LEGACY_EXCEPTIONS" then .wasmLegacy else .wasmExnref
    | "emscripten" => .emscripten
    | "1" | "true" =>
      if s.getBool "WASM_EXCEPTIONS" then
        if s.getBool "WASM_LEGACY_EXCEPTIONS" then .wasmLegacy else .wasmExnref
      else .emscripten
    | _ => .none
  let lto : LtoMode :=
    match opts.lto with
    | some "thin" => .thin
    | some _      => .full
    | none        => .none
  let pic : Bool :=
    s.getBool "MAIN_MODULE" || s.getBool "SIDE_MODULE" || s.getBool "RELOCATABLE" || s.getBool "PIC"
  {
    memory64       := s.getBool "MEMORY64"
    threadMode     := threadMode
    ehMode         := ehMode
    longjmpMode    := longjmpMode
    lto            := lto
    pic            := pic
    rtti           := s.getBool "USE_RTTI"
    standaloneWasm := s.getBool "STANDALONE_WASM"
    assertions     := s.getBool "ASSERTIONS"
    asan           := s.getBool "USE_ASAN"
    tracing        := s.getBool "EMSCRIPTEN_TRACING"
    mallocVariant  := MallocVariant.fromSettings s
  }

end LeanEmscripten
