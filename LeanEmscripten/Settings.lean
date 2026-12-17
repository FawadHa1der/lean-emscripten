import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Version
import LeanEmscripten.Diagnostics

namespace LeanEmscripten

/-- Dynamically typed Emscripten setting value (matching Python/JS types in `src/settings.js`). -/
inductive SettingValue where
  | bool  (v : Bool)
  | int   (v : Int)
  | float (v : Float)
  | str   (v : String)
  | list  (v : Array String)
  deriving BEq, Inhabited

namespace SettingValue

def typeTag : SettingValue → String
  | .bool _  => "bool"
  | .int _   => "int"
  | .float _ => "float"
  | .str _   => "str"
  | .list _  => "list"

def isTruthy : SettingValue → Bool
  | .bool b  => b
  | .int i   => i != 0
  | .float f => f != 0.0
  | .str s   => !s.isEmpty
  | .list a  => !a.isEmpty

def asBool : SettingValue → Bool := isTruthy

def asInt : SettingValue → Int
  | .int i   => i
  | .bool b  => if b then 1 else 0
  | .float f => f.toInt64.toInt
  | .str s   => (parseIntAuto s).getD 0
  | .list _  => 0

def asNat (v : SettingValue) : Nat :=
  let i := v.asInt
  if i < 0 then 0 else i.toNat

def asFloat : SettingValue → Float
  | .float f => f
  | .int i   => Float.ofInt i
  | .bool b  => if b then 1.0 else 0.0
  | .str s   => (parseFloat? s).getD 0.0
  | .list _  => 0.0

def asString : SettingValue → String
  | .str s   => s
  | .bool b  => if b then "true" else "false"
  | .int i   => toString i
  | .float f => toString f
  | .list a  => ",".intercalate a.toList

def asList : SettingValue → Array String
  | .list a => a
  | .str s  => if s.isEmpty then #[] else #[s]
  | _       => #[]

def toJson : SettingValue → Lean.Json
  | .bool b  => .bool b
  | .int i   => Lean.toJson i
  | .float f => match Lean.JsonNumber.fromFloat? f with
                | .inr n => .num n
                | .inl _ => .num 0
  | .str s   => .str s
  | .list a  => .arr (a.map .str)

def toDisplay : SettingValue → String
  | .bool b  => if b then "true" else "false"
  | .int i   => toString i
  | .float f => toString f
  | .str s   => s!"'{s}'"
  | .list a  => "[" ++ ", ".intercalate (a.toList.map fun x => s!"'{x}'") ++ "]"

instance : ToString SettingValue := ⟨toDisplay⟩

end SettingValue

/-- Legacy setting rule: either renamed alias (`oldName -> newName`) or fixed/removed values. -/
inductive LegacyRule where
  | renamed (oldName newName : String)
  | fixed   (name : String) (allowed : Array SettingValue) (reason : String)
  deriving Inhabited

/-- Subset of settings that take byte-size suffixes (e.g. `16MB`, `64kb`). -/
def memSizeSettings : Std.HashSet String :=
  Std.HashSet.ofList [
    "GLOBAL_BASE", "STACK_SIZE", "TOTAL_STACK", "INITIAL_HEAP", "INITIAL_MEMORY",
    "MEMORY_GROWTH_LINEAR_STEP", "MEMORY_GROWTH_GEOMETRIC_CAP",
    "GL_MAX_TEMP_BUFFER_SIZE", "MAXIMUM_MEMORY", "DEFAULT_PTHREAD_STACK_SIZE",
    "ASYNCIFY_STACK_SIZE",
    "ELASTIC_STACK_SLAB_BYTES", "ELASTIC_STACK_MAX_BYTES"
  ]

/-- Port-related settings valid at compile time. -/
def portsSettings : Std.HashSet String :=
  Std.HashSet.ofList [
    "USE_SDL", "USE_LIBPNG", "USE_BULLET", "USE_ZLIB", "USE_BZIP2",
    "USE_VORBIS", "USE_COCOS2D", "USE_ICU", "USE_MODPLUG", "USE_SDL_MIXER",
    "USE_SDL_IMAGE", "USE_SDL_TTF", "USE_SDL_NET", "USE_SDL_GFX", "USE_LIBJPEG",
    "USE_OGG", "USE_REGAL", "USE_BOOST_HEADERS", "USE_HARFBUZZ", "USE_MPG123",
    "USE_GIFLIB", "USE_FREETYPE", "SDL2_MIXER_FORMATS", "SDL2_IMAGE_FORMATS",
    "USE_SQLITE3"
  ]

/-- Settings that apply only when generating JS. -/
def jsOnlySettings : Std.HashSet String :=
  Std.HashSet.ofList [
    "DEFAULT_LIBRARY_FUNCS_TO_INCLUDE", "INCLUDE_FULL_LIBRARY", "BUILD_AS_WORKER",
    "STRICT_JS", "SMALL_XHR_CHUNKS", "MODULARIZE", "EXPORT_ES6", "EXPORT_NAME",
    "DYNAMIC_EXECUTION", "PTHREAD_POOL_SIZE", "PTHREAD_POOL_SIZE_STRICT",
    "PTHREAD_POOL_DELAY_LOAD", "DEFAULT_PTHREAD_STACK_SIZE"
  ]

/-- Settings allowed during compilation phase (`COMPILE_TIME_SETTINGS`). -/
def compileTimeSettings : Std.HashSet String :=
  let core : List String := [
    "MEMORY64", "INLINING_LIMIT", "DISABLE_EXCEPTION_CATCHING", "DISABLE_EXCEPTION_THROWING",
    "WASM_LEGACY_EXCEPTIONS", "MAIN_MODULE", "SIDE_MODULE", "LINKABLE", "STRICT",
    "EMSCRIPTEN_TRACING", "PTHREADS", "USE_PTHREADS", "SHARED_MEMORY", "SUPPORT_LONGJMP",
    "WASM_OBJECT_FILES", "WASM_WORKERS", "EXCEPTION_CATCHING_ALLOWED", "WASM_EXCEPTIONS",
    "OPT_LEVEL", "DEBUG_LEVEL", "WASM_TAIL_CALL"
  ]
  Std.HashSet.ofList (core ++ portsSettings.toList)

/-- Compile-only settings (not used at link time). -/
def compileOnlySettings : Std.HashSet String :=
  Std.HashSet.ofList ["INLINING_LIMIT"]

/-- Internal settings excluded from JS compiler external JSON. -/
def internalExcludedSettings : Std.HashSet String :=
  Std.HashSet.ofList [
    "SIDE_MODULE_IMPORTS",
    "ELASTIC_STACK", "ELASTIC_STACK_SEGMENT_DEPTH", "ELASTIC_STACK_SLAB_BYTES",
    "ELASTIC_STACK_MAX_BYTES", "ELASTIC_STACK_ONLY", "ELASTIC_STACK_EXCLUDE",
    "ELASTIC_STACK_IGNORE_INDIRECT", "ELASTIC_STACK_MAX_TARGETS", "ELASTIC_STACK_VALIDATE",
    "ELASTIC_STACK_STATS", "ELASTIC_STACK_INTRINSICS",
    "WASM_LOCAL_COLORING", "WASM_TAIL_CALL", "WASM_TAIL_CALL_HOIST_SP",
    "ERROR_ON_SIGNATURE_MISMATCH", "WASM_NO_INLINE_FUNCS", "MIMALLOC_NEW_THROWS"
  ]

/-- Variable-type settings exempt from strict single-type checks. -/
def variableTypeSettings : Std.HashSet String :=
  Std.HashSet.ofList [
    "EXECUTABLE", "SUPPORT_LONGJMP", "PTHREAD_POOL_SIZE",
    "SEPARATE_DWARF", "LTO", "MODULARIZE"
  ]

/-- Deprecated settings with explanatory messages. -/
def deprecatedSettings : Std.HashMap String String :=
  Std.HashMap.ofList [
    ("RUNTIME_LINKED_LIBS", "you can simply list the libraries directly on the commandline now"),
    ("CLOSURE_WARNINGS", "use -Wclosure/-Wno-closure instead"),
    ("WASM_BIGINT", "no longer needed. Should only ever be implicitly disabled by -sWASM=0"),
    ("ASYNCIFY_EXPORTS", "please use JSPI_EXPORTS instead"),
    ("LINKABLE", "under consideration for removal"),
    ("EXPORT_EXCEPTION_HANDLING_HELPERS", "getExceptionMessage is exported anyway when ASSERTIONS or EXCEPTION_STACK_TRACES is set"),
    ("DETERMINISTIC", "under consideration for removal"),
    ("USE_PTHREADS", "prefer the standard -pthread flag"),
    ("MEMORY64", "prefer the standard -m64 or --target=wasm64 flags"),
    ("SOCKET_WEBRTC", "under consideration for removal"),
    ("WASM=0", "under consideration for removal"),
    ("WASM=2", "under consideration for removal"),
    ("MEMORY64=2", "under consideration for removal")
  ]

/-- Experimental settings emitting `-Wexperimental`. -/
def experimentalSettings : Std.HashMap String String :=
  Std.HashMap.ofList [
    ("SPLIT_MODULE", "-sSPLIT_MODULE is experimental and subject to change"),
    ("SOURCE_PHASE_IMPORTS", "-sSOURCE_PHASE_IMPORTS is experimental and not yet supported in browsers"),
    ("JS_BASE64_API", "-sJS_BASE64_API is experimental and not yet supported in browsers"),
    ("CROSS_ORIGIN_STORAGE", "-sCROSS_ORIGIN_STORAGE is experimental; the underlying browser API is not yet shipped in any browser"),
    ("SUPPORT_BIG_ENDIAN", "-sSUPPORT_BIG_ENDIAN is experimental, not all features are fully supported."),
    ("WASM_ESM_INTEGRATION", "-sWASM_ESM_INTEGRATION is still experimental and not yet supported in browsers"),
    ("WASM_BINDGEN", "-sWASM_BINDGEN is experimental and subject to change"),
    ("PURE_WASI", "-sPURE_WASI is experimental and subject to change or removal")
  ]

/-- All 36 upstream incompatible setting pairs `(A, B, optionalReason)`. `NO_` prefix negates `B`. -/
def incompatibleSettings : Array (String × String × Option String) := #[
  ("MINIMAL_RUNTIME", "MAIN_MODULE", none),
  ("WASM_WORKERS", "MAIN_MODULE", some "dynamic linking is not supported with -sWASM_WORKERS"),
  ("WASM2JS", "MAIN_MODULE", some "wasm2js does not support dynamic linking"),
  ("WASM2JS", "SIDE_MODULE", some "wasm2js does not support dynamic linking"),
  ("WASM2JS", "GROWABLE_ARRAYBUFFERS", none),
  ("WASM2JS", "SUPPORT_BIG_ENDIAN", none),
  ("WASM2JS", "MEMORY64", none),
  ("MAIN_MODULE", "NO_WASM_ASYNC_COMPILATION", some "dynamic linking requires async wasm compilation"),
  ("MODULARIZE", "NO_DECLARE_ASM_MODULE_EXPORTS", none),
  ("EVAL_CTORS", "WASM2JS", none),
  ("EVAL_CTORS", "ASYNCIFY", none),
  ("PTHREADS_PROFILING", "NO_ASSERTIONS", some "only works with ASSERTIONS enabled"),
  ("SOURCE_PHASE_IMPORTS", "NO_EXPORT_ES6", none),
  ("STANDALONE_WASM", "MINIMAL_RUNTIME", none),
  ("STRICT_JS", "EXPORT_ES6", none),
  ("MINIMAL_RUNTIME_STREAMING_WASM_COMPILATION", "MINIMAL_RUNTIME_STREAMING_WASM_INSTANTIATION", some "they are mutually exclusive"),
  ("MINIMAL_RUNTIME_STREAMING_WASM_COMPILATION", "SINGLE_FILE", none),
  ("MINIMAL_RUNTIME_STREAMING_WASM_INSTANTIATION", "SINGLE_FILE", none),
  ("SEPARATE_DWARF", "WASM2JS", some "as there is no wasm file"),
  ("GL_SUPPORT_AUTOMATIC_ENABLE_EXTENSIONS", "NO_GL_SUPPORT_SIMPLE_ENABLE_EXTENSIONS", none),
  ("LEGACY_VM_SUPPORT", "MEMORY64", none),
  ("CROSS_ORIGIN", "NO_DYNAMIC_EXECUTION", none),
  ("CROSS_ORIGIN", "NO_PTHREADS", none),
  ("CROSS_ORIGIN_STORAGE", "SINGLE_FILE", some "the .wasm binary is inlined directly into the JS output and has no fetchable URL to key the hash on"),
  ("CROSS_ORIGIN_STORAGE", "NO_WASM_ASYNC_COMPILATION", some "synchronous instantiation does not use the COS fetch path"),
  ("CROSS_ORIGIN_STORAGE", "SIDE_MODULE", some "no JS glue is emitted to carry the hash or perform the COS lookup"),
  ("NODERAWSOCKETS", "WASMFS", some "the node:net backend is not wired into WASMFS sockets"),
  ("NODERAWSOCKETS", "PROXY_POSIX_SOCKETS", some "they are alternative socket backends"),
  ("WASM_ESM_INTEGRATION", "MAIN_MODULE", some "dynamic linking is not supported"),
  ("WASM_ESM_INTEGRATION", "SIDE_MODULE", some "dynamic linking is not supported"),
  ("WASM_ESM_INTEGRATION", "ASYNCIFY", none),
  ("WASM_ESM_INTEGRATION", "WASM_WORKERS", none),
  ("WASM_ESM_INTEGRATION", "NO_WASM_ASYNC_COMPILATION", none),
  ("WASM_ESM_INTEGRATION", "WASM2JS", none),
  ("WASM_ESM_INTEGRATION", "ABORT_ON_WASM_EXCEPTIONS", none),
  ("FORCE_FILESYSTEM", "NO_FILESYSTEM", none)
]

/-- All 85 upstream legacy setting rules (12 renamed aliases + 73 fixed/removed settings). -/
def legacyRules : Array LegacyRule := #[
  .renamed "BINARYEN" "WASM",
  .renamed "TOTAL_STACK" "STACK_SIZE",
  .renamed "BINARYEN_ASYNC_COMPILATION" "WASM_ASYNC_COMPILATION",
  .fixed "UNALIGNED_MEMORY" #[.int 0] "forced unaligned memory not supported in fastcomp",
  .fixed "FORCE_ALIGNED_MEMORY" #[.int 0] "forced aligned memory is not supported in fastcomp",
  .fixed "PGO" #[.int 0] "pgo no longer supported",
  .fixed "QUANTUM_SIZE" #[.int 4] "altering the QUANTUM_SIZE is not supported",
  .fixed "FUNCTION_POINTER_ALIGNMENT" #[.int 2] "no longer available",
  .renamed "RESERVED_FUNCTION_POINTERS" "ALLOW_TABLE_GROWTH",
  .fixed "BUILD_AS_SHARED_LIB" #[.int 0] "no longer available",
  .fixed "SAFE_SPLIT_MEMORY" #[.int 0] "SAFE_SPLIT_MEMORY codegen is no longer available",
  .fixed "SPLIT_MEMORY" #[.int 0] "SPLIT_MEMORY codegen is no longer available",
  .fixed "BINARYEN_METHOD" #[.str "native-wasm"] "Emscripten now always builds either to Wasm (-sWASM) or JS (-sWASM=0)",
  .fixed "BINARYEN_TRAP_MODE" #[.int (-1)] "The wasm backend does not support a trap mode",
  .fixed "PRECISE_I64_MATH" #[.int 1, .int 2] "PRECISE_I64_MATH is always enabled",
  .fixed "MEMFS_APPEND_TO_TYPED_ARRAYS" #[.int 1] "MEMFS_APPEND_TO_TYPED_ARRAYS=0 is no longer supported",
  .fixed "ERROR_ON_MISSING_LIBRARIES" #[.int 1] "missing libraries are always an error now",
  .fixed "EMITTING_JS" #[.int 1] "The new STANDALONE_WASM flag replaces this",
  .fixed "SKIP_STACK_IN_SMALL" #[.int 0, .int 1] "SKIP_STACK_IN_SMALL is no longer needed",
  .fixed "SAFE_STACK" #[.int 0] "Replace SAFE_STACK=1 with STACK_OVERFLOW_CHECK=2",
  .renamed "MEMORY_GROWTH_STEP" "MEMORY_GROWTH_LINEAR_STEP",
  .fixed "ELIMINATE_DUPLICATE_FUNCTIONS" #[.int 0, .int 1] "handled automatically",
  .fixed "ELIMINATE_DUPLICATE_FUNCTIONS_DUMP_EQUIVALENT_FUNCTIONS" #[.int 0] "handled automatically",
  .fixed "ELIMINATE_DUPLICATE_FUNCTIONS_PASSES" #[.int 5] "handled automatically",
  .fixed "WASM_OBJECT_FILES" #[.int 1] "For LTO, use -flto or -flto=thin instead",
  .renamed "TOTAL_MEMORY" "INITIAL_MEMORY",
  .renamed "WASM_MEM_MAX" "MAXIMUM_MEMORY",
  .renamed "BINARYEN_MEM_MAX" "MAXIMUM_MEMORY",
  .fixed "BINARYEN_PASSES" #[.str ""] "Use BINARYEN_EXTRA_PASSES to add additional passes",
  .fixed "SWAPPABLE_ASM_MODULE" #[.int 0] "Fully swappable asm modules are no longer supported",
  .fixed "ASM_JS" #[.int 1] "asm.js output is not supported anymore",
  .fixed "FINALIZE_ASM_JS" #[.int 0, .int 1] "asm.js output is not supported anymore",
  .renamed "ASYNCIFY_WHITELIST" "ASYNCIFY_ONLY",
  .renamed "ASYNCIFY_BLACKLIST" "ASYNCIFY_REMOVE",
  .renamed "EXCEPTION_CATCHING_WHITELIST" "EXCEPTION_CATCHING_ALLOWED",
  .fixed "SEPARATE_ASM" #[.int 0] "Separate asm.js only made sense for fastcomp",
  .fixed "SEPARATE_ASM_MODULE_NAME" #[.str ""] "Separate asm.js only made sense for fastcomp",
  .fixed "FAST_UNROLLED_MEMCPY_AND_MEMSET" #[.int 0, .int 1] "The wasm backend implements memcpy/memset in C",
  .fixed "DOUBLE_MODE" #[.int 0, .int 1] "The wasm backend always implements doubles normally",
  .fixed "PRECISE_F32" #[.int 0, .int 1, .int 2] "The wasm backend always implements floats normally",
  .fixed "ALIASING_FUNCTION_POINTERS" #[.int 0, .int 1] "The wasm backend uses a single Table",
  .fixed "AGGRESSIVE_VARIABLE_ELIMINATION" #[.int 0, .int 1] "Wasm ignores asm.js-specific optimization flags",
  .fixed "SIMPLIFY_IFS" #[.int 1] "Wasm ignores asm.js-specific optimization flags",
  .fixed "DEAD_FUNCTIONS" #[.list #[]] "The wasm backend does not support dead function removal",
  .fixed "WASM_BACKEND" #[.int (-1)] "Only the wasm backend is now supported",
  .fixed "EXPORT_BINDINGS" #[.int 0, .int 1] "No longer needed",
  .fixed "RUNNING_JS_OPTS" #[.int 0] "No longer needed",
  .fixed "EXPORT_FUNCTION_TABLES" #[.int 0] "No longer needed",
  .fixed "BINARYEN_SCRIPTS" #[.str ""] "No longer needed",
  .fixed "WARN_UNALIGNED" #[.int 0, .int 1] "No longer needed",
  .fixed "ASM_PRIMITIVE_VARS" #[.list #[]] "No longer needed",
  .fixed "WORKAROUND_IOS_9_RIGHT_SHIFT_BUG" #[.int 0] "No longer supported",
  .fixed "RUNTIME_FUNCS_TO_IMPORT" #[.list #[]] "No longer needed",
  .fixed "LIBRARY_DEPS_TO_AUTOEXPORT" #[.list #[]] "No longer needed",
  .fixed "EMIT_EMSCRIPTEN_METADATA" #[.int 0] "No longer supported",
  .fixed "SHELL_FILE" #[.str ""] "No longer supported",
  .fixed "LLD_REPORT_UNDEFINED" #[.int 1] "Disabling is no longer supported",
  .fixed "MEM_INIT_METHOD" #[.int 0] "No longer supported",
  .fixed "USE_PTHREADS" #[.int 0, .int 1] "No longer needed. Use -pthread instead",
  .fixed "USES_DYNAMIC_ALLOC" #[.int 1] "No longer supported. Use -sMALLOC=none",
  .fixed "REVERSE_DEPS" #[.str "auto", .str "all", .str "none"] "No longer needed",
  .renamed "RUNTIME_LOGGING" "RUNTIME_DEBUG",
  .fixed "MIN_EDGE_VERSION" #[.int 0x7FFFFFFF] "No longer supported",
  .fixed "MIN_IE_VERSION" #[.int 0x7FFFFFFF] "No longer supported",
  .fixed "WORKAROUND_OLD_WEBGL_UNIFORM_UPLOAD_IGNORED_OFFSET_BUG" #[.int 0] "No longer supported",
  .fixed "AUTO_ARCHIVE_INDEXES" #[.int 0, .int 1] "No longer needed",
  .fixed "USE_ES6_IMPORT_META" #[.int 1] "Disabling is no longer supported",
  .fixed "EXTRA_EXPORTED_RUNTIME_METHODS" #[.list #[]] "No longer supported, use EXPORTED_RUNTIME_METHODS",
  .fixed "SUPPORT_ERRNO" #[.int 0] "No longer supported",
  .fixed "DEMANGLE_SUPPORT" #[.int 0] "No longer supported",
  .fixed "MAYBE_WASM2JS" #[.int 0] "No longer supported (use -sWASM=2)",
  .fixed "HEADLESS" #[.int 0] "No longer supported",
  .fixed "USE_OFFSET_COVERTER" #[.int 0] "No longer supported",
  .fixed "ASYNCIFY_LAZY_LOAD_CODE" #[.int 0] "No longer supported",
  .fixed "USE_WEBGPU" #[.int 0] "No longer supported; replaced by --use-port=emdawnwebgpu",
  .fixed "PROXY_TO_WORKER" #[.int 0] "No longer supported",
  .fixed "NODEJS_CATCH_EXIT" #[.int 0] "No longer supported",
  .fixed "NODEJS_CATCH_REJECTION" #[.int 0] "No longer supported",
  .fixed "POLYFILL_OLD_MATH_FUNCTIONS" #[.int 0] "No longer supported",
  .fixed "RELOCATABLE" #[.int 0] "No longer supported",
  .fixed "WASM_JS_TYPES" #[.int 0] "No longer supported",
  .fixed "DETERMINISTIC" #[.int 0] "No longer supported",
  .fixed "LEGALIZE_JS_FFI" #[.int 0] "legacy JS FFI legalization is no longer supported",
  .fixed "SOCKET_WEBRTC" #[.int 0] "No longer supported",
  .fixed "NODE_CODE_CACHING" #[.int 0] "No longer supported"
]

/-- Strip JS `//` line comments and `/* ... */` block comments while preserving string literals. -/
private def stripJsComments (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let mut out : Array Char := Array.mkEmpty cs.size
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '\'' || c == '"' then
      let q := c
      out := out.push c
      i := i + 1
      while i < cs.size do
        let ch := cs[i]!
        out := out.push ch
        if ch == '\\' && i + 1 < cs.size then
          out := out.push cs[i + 1]!
          i := i + 2
        else if ch == q then
          i := i + 1
          break
        else
          i := i + 1
    else if c == '/' && i + 1 < cs.size && cs[i + 1]! == '/' then
      i := i + 2
      while i < cs.size && cs[i]! != '\n' do
        i := i + 1
    else if c == '/' && i + 1 < cs.size && cs[i + 1]! == '*' then
      i := i + 2
      while i + 1 < cs.size && !(cs[i]! == '*' && cs[i + 1]! == '/') do
        if cs[i]! == '\n' then out := out.push '\n'
        i := i + 1
      i := i + 2
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

/-- Evaluate a simple JS constant RHS from `settings.js` (`true`, `false`, int/product, float, string, array). -/
private def parseSettingsRhs (raw : String) : Option SettingValue :=
  let t := strTrim raw
  if t == "true" then some (.bool true)
  else if t == "false" then some (.bool false)
  else if t == "null" || t == "undefined" then some (.str "")
  else if t.length >= 2 && ((t.startsWith "'" && t.endsWith "'") || (t.startsWith "\"" && t.endsWith "\"")) then
    some (.str (strDropEnd (strDrop t 1) 1))
  else if t.startsWith "[" && t.endsWith "]" then
    let inner := strTrim (strDropEnd (strDrop t 1) 1)
    if inner.isEmpty then some (.list #[])
    else
      -- Parse comma-separated string elements
      let parts := inner.splitOn ","
      let items := parts.toArray.filterMap fun p =>
        let pt := strTrim p
        if pt.isEmpty then none
        else if pt.length >= 2 && ((pt.startsWith "'" && pt.endsWith "'") || (pt.startsWith "\"" && pt.endsWith "\"")) then
          some (strDropEnd (strDrop pt 1) 1)
        else
          some pt
      some (.list items)
  else if t.contains '*' then
    -- Handle integer products like `64*1024`, `96*1024*1024`, `16 * 1024 * 1024`
    let factors := t.splitOn "*"
    let prodOpt := factors.foldl (init := some (1 : Int)) fun acc f =>
      acc.bind fun a => (parseIntAuto f).map fun v => a * v
    prodOpt.map .int
  else if let some i := parseIntAuto t then
    some (.int i)
  else if let some f := parseFloat? t then
    some (.float f)
  else
    none

/-- Parse all `var NAME = VALUE;` declarations from `src/settings.js` or `src/settings_internal.js`. -/
def parseJsSettingsFile (content : String) : Std.HashMap String SettingValue := Id.run do
  let clean := stripJsComments content
  let mut result : Std.HashMap String SettingValue := {}
  for stmt in clean.splitOn ";" do
    let s := strTrim stmt
    if s.startsWith "var " then
      let body := strTrim (strDrop s 4)
      let parts := body.splitOn "="
      if parts.length >= 2 then
        let name := strTrim parts.head!
        let rhs := "=".intercalate parts.tail!
        if !name.isEmpty && name.all (fun c => c.isAlphanum || c == '_') then
          if let some v := parseSettingsRhs rhs then
            result := result.insert name v
  return result

/-- Complete Emscripten Settings Manager (mirrors `tools/settings.py:SettingsManager`). -/
structure SettingsManager where
  attrs            : Std.HashMap String SettingValue
  defaults         : Std.HashMap String SettingValue
  types            : Std.HashMap String String
  publicKeys       : Std.HashSet String
  internalKeys     : Std.HashSet String
  legacyKeys       : Std.HashSet String
  altNames         : Std.HashMap String String      -- old -> new
  reverseAltNames  : Std.HashMap String (Array String) -- new -> #[old...]
  fixedLegacy      : Std.HashMap String (Array SettingValue × String)
  userSettings     : Std.HashMap String String      -- raw user-specified `-s` overrides
  customJsDefs     : Std.HashSet String             -- keys added via `-jsD`
  allowedSettings  : Option (Std.HashSet String) := none
  deriving Inhabited

/-- Load `SettingsManager` from `EMSCRIPTEN_ROOT/src/settings.js` and `src/settings_internal.js`. -/
def SettingsManager.load (emscriptenRoot : System.FilePath) : IO SettingsManager := do
  let pubPath := emscriptenRoot / "src" / "settings.js"
  let intPath := emscriptenRoot / "src" / "settings_internal.js"
  let pubText ← IO.FS.readFile pubPath
  let intText ← IO.FS.readFile intPath
  let pubMap := parseJsSettingsFile pubText
  let intMap := parseJsSettingsFile intText

  let mut attrs : Std.HashMap String SettingValue := {}
  let mut types : Std.HashMap String String := {}
  let mut publicKeys : Std.HashSet String := {}
  let mut internalKeys : Std.HashSet String := {}
  let mut legacyKeys : Std.HashSet String := {}
  let mut altNames : Std.HashMap String String := {}
  let mut reverseAltNames : Std.HashMap String (Array String) := {}
  let mut fixedLegacy : Std.HashMap String (Array SettingValue × String) := {}

  for (k, v) in pubMap.toList do
    attrs := attrs.insert k v
    types := types.insert k v.typeTag
    publicKeys := publicKeys.insert k

  for (k, v) in intMap.toList do
    attrs := attrs.insert k v
    types := types.insert k v.typeTag
    internalKeys := internalKeys.insert k

  -- Register all 85 legacy rules
  for rule in legacyRules do
    match rule with
    | .renamed oldName newName =>
      legacyKeys := legacyKeys.insert oldName
      altNames := altNames.insert oldName newName
      let prev := reverseAltNames.getD newName #[]
      reverseAltNames := reverseAltNames.insert newName (prev.push oldName)
      if let some v := attrs.get? newName then
        attrs := attrs.insert oldName v
        types := types.insert oldName v.typeTag
    | .fixed name allowed reason =>
      legacyKeys := legacyKeys.insert name
      fixedLegacy := fixedLegacy.insert name (allowed, reason)
      if let some first := allowed[0]? then
        attrs := attrs.insert name first
        types := types.insert name first.typeTag

  attrs := attrs.insert "EMSCRIPTEN_VERSION" (.str emscriptenVersion)
  types := types.insert "EMSCRIPTEN_VERSION" "str"

  -- Register lean-emscripten native Wasm stack-safety & optimization extension settings
  -- (kept outside upstream `publicKeys`/`internalKeys` counts so Emscripten 7.0.3 parity holds).
  let extDefaults : Array (String × SettingValue) := #[
    ("ELASTIC_STACK",                 .bool false),
    ("ELASTIC_STACK_SEGMENT_DEPTH",   .int 128),
    ("ELASTIC_STACK_SLAB_BYTES",      .int 1048576),
    ("ELASTIC_STACK_MAX_BYTES",       .int 67108864),
    ("ELASTIC_STACK_ONLY",            .list #[]),
    ("ELASTIC_STACK_EXCLUDE",         .list #[]),
    ("ELASTIC_STACK_IGNORE_INDIRECT", .bool false),
    ("ELASTIC_STACK_MAX_TARGETS",     .int 0),
    ("ELASTIC_STACK_VALIDATE",        .bool true),
    ("ELASTIC_STACK_STATS",           .bool false),
    ("ELASTIC_STACK_INTRINSICS",      .bool false),
    ("WASM_LOCAL_COLORING",           .int 0),
    ("WASM_TAIL_CALL",                .bool false),
    ("WASM_TAIL_CALL_HOIST_SP",       .bool false),
    ("ERROR_ON_SIGNATURE_MISMATCH",   .bool false),
    ("WASM_NO_INLINE_FUNCS",          .list #[]),
    ("MIMALLOC_NEW_THROWS",           .bool false),
    ("ALLOW_UNVERIFIED_WASM2JS",      .bool false),
    ("ALLOW_UNVERIFIED_CLOSURE",      .bool false),
    ("VALIDATE_WASM",                 .bool false)
  ]
  for (k, v) in extDefaults do
    if !attrs.contains k then
      attrs := attrs.insert k v
      types := types.insert k v.typeTag

  let strictEnv := (← IO.getEnv "EMCC_STRICT").getD ""
  let mut mgr : SettingsManager := {
    attrs := attrs
    defaults := attrs
    types := types
    publicKeys := publicKeys
    internalKeys := internalKeys
    legacyKeys := legacyKeys
    altNames := altNames
    reverseAltNames := reverseAltNames
    fixedLegacy := fixedLegacy
    userSettings := {}
    customJsDefs := {}
    allowedSettings := none
  }
  if strictEnv != "" && strictEnv != "0" then
    let mut strictAttrs := mgr.attrs.insert "STRICT" (.bool true)
    for k in mgr.legacyKeys.toList do
      strictAttrs := strictAttrs.erase k
    mgr := { mgr with attrs := strictAttrs }
  return mgr

/-- Activate `STRICT=1`: strips all legacy settings from `attrs`. -/
def SettingsManager.enableStrict (s : SettingsManager) : SettingsManager := Id.run do
  let mut attrs := s.attrs.insert "STRICT" (.bool true)
  for k in s.legacyKeys.toList do
    attrs := attrs.erase k
  return { s with attrs := attrs }

/-- Read a setting value (returns `.bool false` if unset). -/
def SettingsManager.get (s : SettingsManager) (key : String) : SettingValue :=
  s.attrs.getD key (.bool false)

def SettingsManager.getBool (s : SettingsManager) (key : String) : Bool :=
  (s.get key).asBool

def SettingsManager.getInt (s : SettingsManager) (key : String) : Int :=
  (s.get key).asInt

def SettingsManager.getNat (s : SettingsManager) (key : String) : Nat :=
  (s.get key).asNat

def SettingsManager.getStr (s : SettingsManager) (key : String) : String :=
  (s.get key).asString

def SettingsManager.getList (s : SettingsManager) (key : String) : Array String :=
  (s.get key).asList

def SettingsManager.contains (s : SettingsManager) (key : String) : Bool :=
  s.attrs.contains key

def SettingsManager.isUserSet (s : SettingsManager) (key : String) : Bool :=
  s.userSettings.contains key

def SettingsManager.limitSettings (s : SettingsManager) (allowed : Option (Std.HashSet String)) : SettingsManager :=
  { s with allowedSettings := allowed }

/-- Resolve a possibly renamed legacy key to its canonical modern name. -/
def SettingsManager.canonicalName (s : SettingsManager) (key : String) : String :=
  s.altNames.getD key key

/-- Coerce/validate a `SettingValue` against the expected type of `key`. -/
def SettingsManager.checkAndCoerce (s : SettingsManager) (key : String) (val : SettingValue) : Except String SettingValue :=
  if variableTypeSettings.contains key then
    .ok val
  else
    match s.types.get? key with
    | none => .ok val
    | some expected =>
      match expected, val with
      | "bool", .bool b => .ok (.bool b)
      | "bool", .int i =>
        if i == 0 then .ok (.bool false)
        else if i == 1 then .ok (.bool true)
        else .error s!"Expected boolean (0 or 1) for setting '{key}', got {i}"
      | "bool", .str sv =>
        let low := sv.toLower
        if low == "true" || low == "false" then
          .error s!"Attempt to set `{key}` to `{sv}`; use 1/0 to set boolean settings"
        else
          .error s!"Expected boolean for setting '{key}', got string '{sv}'"
      | "int", .int i => .ok (.int i)
      | "int", .bool b => .ok (.int (if b then 1 else 0))
      | "float", .float f => .ok (.float f)
      | "float", .int i => .ok (.float (Float.ofInt i))
      | "str", .str sv => .ok (.str sv)
      | "list", .list a => .ok (.list a)
      | "list", .str sv => .ok (.list (if sv.isEmpty then #[] else #[sv]))
      | exp, got =>
        .error s!"Attempt to set `{key}` to `{got}` ({got.typeTag}), expected {exp}"

/--
Set a setting value with full upstream semantics:
- Enforces `STRICT` against legacy keys
- Checks fixed legacy allowed values and emits `-Wlegacy-settings`
- Syncs renamed aliases bidirectionally when not `STRICT`
- Enforces type checks and fuzzy typo suggestions for unknown keys
-/
def SettingsManager.set (s : SettingsManager) (diag : DiagnosticsState) (key : String) (val : SettingValue)
    (fromUser : Bool := false) : IO SettingsManager := do
  let isStrict := s.getBool "STRICT"
  if key == "STRICT" && val.asBool then
    return s.enableStrict

  -- Legacy setting handling
  if s.legacyKeys.contains key then
    if isStrict then
      exitWithError s!"legacy setting used in strict mode: {key}" diag.toolName diag.colorEnabled
    if let some newName := s.altNames.get? key then
      if fromUser then
        diag.warn "legacy-settings" s!"setting `{key}` has been renamed to `{newName}`"
      let coerced ← match s.checkAndCoerce newName val with
        | .ok v => pure v
        | .error e => exitWithError e diag.toolName diag.colorEnabled
      let attrs := (s.attrs.insert key coerced).insert newName coerced
      return { s with attrs := attrs }
    if let some (allowed, reason) := s.fixedLegacy.get? key then
      let valNorm := match val with
        | .bool b => .int (if b then 1 else 0)
        | other => other
      let ok := allowed.any fun a => a == val || a == valNorm
      if !ok then
        exitWithError s!"setting `{key}` has been removed ({reason})" diag.toolName diag.colorEnabled
      if fromUser then
        diag.warn "legacy-settings" s!"legacy setting `{key}` is ignored ({reason})"
      return { s with attrs := s.attrs.insert key val }

  -- Unknown setting check with close-match suggestions
  if !s.attrs.contains key && !s.customJsDefs.contains key then
    let cands := s.publicKeys.toList.toArray
    let close := getCloseMatches key cands 3
    let hint := if close.isEmpty then "" else s!" (did you mean: {", ".intercalate close.toList}?)"
    exitWithError s!"Attempt to set a non-existent setting: '{key}'{hint}" diag.toolName diag.colorEnabled

  let coerced ← match s.checkAndCoerce key val with
    | .ok v => pure v
    | .error e => exitWithError e diag.toolName diag.colorEnabled

  let mut attrs := s.attrs.insert key coerced
  if !isStrict then
    for oldAlias in s.reverseAltNames.getD key #[] do
      attrs := attrs.insert oldAlias coerced
  return { s with attrs := attrs }

/-- Pure unchecked internal update (for compiler-internal mutations after validation). -/
def SettingsManager.setRaw (s : SettingsManager) (key : String) (val : SettingValue) : SettingsManager := Id.run do
  let mut attrs := s.attrs.insert key val
  if !s.getBool "STRICT" then
    for oldAlias in s.reverseAltNames.getD key #[] do
      attrs := attrs.insert oldAlias val
  return { s with attrs := attrs }

/-- Define a custom `-jsD` setting (rejected if colliding with a built-in setting). -/
def SettingsManager.defineCustomJs (s : SettingsManager) (diag : DiagnosticsState) (key : String) (val : SettingValue) : IO SettingsManager := do
  if s.publicKeys.contains key || s.internalKeys.contains key || s.legacyKeys.contains key then
    exitWithError s!"-jsD cannot override built-in setting '{key}'; use -s{key}=... instead" diag.toolName diag.colorEnabled
  return {
    s with
    attrs := s.attrs.insert key val
    customJsDefs := s.customJsDefs.insert key
  }

/-- Update a setting only if the user did not explicitly set it on the command line (`default_setting`). -/
def SettingsManager.defaultSetting (s : SettingsManager) (key : String) (val : SettingValue) : SettingsManager :=
  if s.userSettings.contains key then s
  else s.setRaw key val

/-- Append unique items to a list setting. -/
def SettingsManager.appendList (s : SettingsManager) (key : String) (items : Array String) : SettingsManager :=
  let cur := s.getList key
  s.setRaw key (.list (cur ++ items))

/-- Check all 36 `INCOMPATIBLE_SETTINGS` pairs (mirrors `link.py:check_settings`). -/
def SettingsManager.checkIncompatible (s : SettingsManager) (diag : DiagnosticsState) : IO Unit := do
  for (a, b, reasonOpt) in incompatibleSettings do
    if s.getBool a then
      let bMatch :=
        if b.startsWith "NO_" then
          !(s.getBool (strDrop b 3))
        else
          s.getBool b
      if bMatch then
        let suffix := match reasonOpt with
          | some r => s!" ({r})"
          | none => ""
        exitWithError s!"{a} is not compatible with {b}{suffix}" diag.toolName diag.colorEnabled

/-- Serialize delta settings over defaults into JSON (exact match for `SettingsManager.external_dict`). -/
def SettingsManager.externalDict (s : SettingsManager) (skipKeys : Std.HashSet String := {}) : Lean.Json := Id.run do
  let isStrict := s.getBool "STRICT"
  let mut pairs : List (String × Lean.Json) := []
  let sortedKeys := s.attrs.toList.map (·.1) |>.toArray.qsort (· < ·)
  for k in sortedKeys do
    if internalExcludedSettings.contains k || skipKeys.contains k then
      continue
    if let some v := s.attrs.get? k then
      let changed := match s.defaults.get? k with
        | some d => v != d
        | none => true
      let includeLegacy := !isStrict && s.legacyKeys.contains k
      if changed || includeLegacy || s.customJsDefs.contains k then
        pairs := (k, v.toJson) :: pairs
  return Lean.Json.mkObj pairs.reverse

end LeanEmscripten
