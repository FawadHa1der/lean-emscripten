import LeanEmscripten.Utils
import LeanEmscripten.Version
import LeanEmscripten.Config
import LeanEmscripten.ResponseFile
import LeanEmscripten.Process
import LeanEmscripten.Cache
import LeanEmscripten.Settings
import LeanEmscripten.Compile

namespace LeanEmscripten.Tools

/-- `emar` — wraps LLVM `llvm-ar` with response file expansion (`emar.py`). -/
def runEmar (cfg : Config) (args : Array String) : IO UInt32 := do
  let expanded ← expandResponseFiles args
  execProcess cfg (cfg.llvmTool "llvm-ar") expanded

/-- `emranlib` — wraps LLVM `llvm-ranlib` (`emranlib.py`). -/
def runEmranlib (cfg : Config) (args : Array String) : IO UInt32 := do
  execProcess cfg (cfg.llvmTool "llvm-ranlib") args

/-- `emnm` — wraps LLVM `llvm-nm` (`emnm.py`). -/
def runEmnm (cfg : Config) (args : Array String) : IO UInt32 := do
  execProcess cfg (cfg.llvmTool "llvm-nm") args

/-- `emdwp` — wraps LLVM `llvm-dwp` (`emdwp.py`). -/
def runEmdwp (cfg : Config) (args : Array String) : IO UInt32 := do
  execProcess cfg (cfg.llvmTool "llvm-dwp") args

/-- Check whether `emstrip` CLI flags explicitly request removing custom section `secName`
    (via `-R <sec>`, `-R<sec>`, `-R=<sec>`, `--remove-section <sec>`, or `--remove-section=<sec>`). -/
def emstripExplicitlyRemovesSectionList (secName : String) : List String → Bool
  | [] => false
  | "--" :: _ => false
  | a :: rest =>
    if a == "-R" || a == "--remove-section" then
      match rest with
      | v :: tail => (v == secName) || emstripExplicitlyRemovesSectionList secName tail
      | [] => false
    else if a == ("-R" ++ secName) || a == ("-R=" ++ secName) || a == ("--remove-section=" ++ secName) then
      true
    else
      emstripExplicitlyRemovesSectionList secName rest

/-- Check whether `emstrip` CLI flags already keep custom section `secName`
    (via `--keep-section <sec>` or `--keep-section=<sec>`). -/
def emstripExplicitlyKeepsSectionList (secName : String) : List String → Bool
  | [] => false
  | "--" :: _ => false
  | a :: rest =>
    if a == "--keep-section" then
      match rest with
      | v :: tail => (v == secName) || emstripExplicitlyKeepsSectionList secName tail
      | [] => false
    else if a == ("--keep-section=" ++ secName) then
      true
    else
      emstripExplicitlyKeepsSectionList secName rest

/-- Check whether `emstrip` CLI flags are a help/version query or `--only-keep-debug`
    where injecting `--keep-section=dylink.0` would be inappropriate. -/
def emstripSkipKeepDylinkList : List String → Bool
  | [] => false
  | "--" :: _ => false
  | a :: rest =>
    if a == "-h" || a == "--help" || a == "-V" || a == "--version" || a == "--only-keep-debug" then
      true
    else
      emstripSkipKeepDylinkList rest

/--
Finalize `llvm-strip` argument list for `emstrip`: preserves the WebAssembly dynamic-linking
`dylink.0` custom section by default (upstream `emscripten#26563`) unless the caller
explicitly removes `dylink.0`, already keeps it, passes `--only-keep-debug`, or queries
`--help`/`--version`. Directly proved in `Proofs/DriverAndAbi.lean`.
-/
def finalizeEmstripArgs (mapped : Array String) : Array String :=
  let ls := mapped.toList
  if ls.isEmpty ||
     emstripSkipKeepDylinkList ls ||
     emstripExplicitlyRemovesSectionList "dylink.0" ls ||
     emstripExplicitlyKeepsSectionList "dylink.0" ls then
    mapped
  else
    #["--keep-section=dylink.0"] ++ mapped

/--
`emstrip` — wraps LLVM `llvm-strip`; transparently maps positional `.js`/`.mjs`/`.html` targets
to their companion `.wasm` binary while preserving flag-value pairs (`-o FILE`, `-N SYM`, `#43`)
and keeping the `dylink.0` custom section by default so `SIDE_MODULE=1` binaries remain linkable.
-/
def runEmstrip (cfg : Config) (args : Array String) : IO UInt32 := do
  let valueFlags : Array String := #[
    "-o", "-K", "-N", "-R", "-j", "-O", "-I", "-F",
    "--keep-symbol", "--strip-symbol", "--remove-section", "--keep-section",
    "--only-section", "--output-target", "--input-target", "--target"
  ]
  let mut mapped : Array String := Array.mkEmpty args.size
  let mut expectFlagVal := false
  let mut afterDashDash := false
  for a in args do
    if expectFlagVal then
      mapped := mapped.push a
      expectFlagVal := false
    else if !afterDashDash && a == "--" then
      mapped := mapped.push a
      afterDashDash := true
    else if !afterDashDash && a.startsWith "-" then
      mapped := mapped.push a
      if valueFlags.contains a then expectFlagVal := true
    else
      let ext := (getFileSuffix a).toLower
      if ext == ".js" || ext == ".mjs" || ext == ".html" then
        let wasmCand := unsuffixed a ++ ".wasm"
        if ← isRegularFile wasmCand then
          mapped := mapped.push wasmCand
        else
          mapped := mapped.push a
      else
        mapped := mapped.push a
  execProcess cfg (cfg.llvmTool "llvm-strip") (finalizeEmstripArgs mapped)

/--
`emsize` — wraps LLVM `llvm-size` (port of `emsize.py`).
Preserves flag-value pairs (`--format sysv`, `--radix 16`, `#43`) in exact order while
mapping positional `.js`/`.mjs` files to their companion `.wasm` binary.
-/
def runEmsize (cfg : Config) (args : Array String) : IO UInt32 := do
  let valueFlags : Array String := #["--format", "--radix", "-f", "--arch"]
  let mut llvmArgs : Array String := Array.mkEmpty args.size
  let mut jsSizes : Array (String × Nat) := #[]
  let mut expectFlagVal := false
  for a in args do
    if expectFlagVal then
      llvmArgs := llvmArgs.push a
      expectFlagVal := false
    else if a.startsWith "-" then
      llvmArgs := llvmArgs.push a
      if valueFlags.contains a then expectFlagVal := true
    else
      let ext := (getFileSuffix a).toLower
      if ext == ".js" || ext == ".mjs" then
        if ← isRegularFile a then
          let md ← (System.FilePath.mk a).metadata
          jsSizes := jsSizes.push (a, md.byteSize.toNat)
        let wasmCand := unsuffixed a ++ ".wasm"
        if ← isRegularFile wasmCand then
          llvmArgs := llvmArgs.push wasmCand
        else
          llvmArgs := llvmArgs.push a
      else
        llvmArgs := llvmArgs.push a

  let rc ← execProcess cfg (cfg.llvmTool "llvm-size") llvmArgs
  for (jf, sz) in jsSizes do
    IO.println s!"{jf}: {sz} bytes (JS)"
  return rc

/--
`emscan-deps` — wraps LLVM `clang-scan-deps`, rewriting `-- emcc ...` / `-- em++ ...`
invocations to LLVM `clang`/`clang++` with Emscripten target + sysroot flags (`emscan-deps.py`).
-/
def runEmscanDeps (cfg : Config) (args : Array String) : IO UInt32 := do
  let cache ← Cache.create cfg
  let mut outArgs : Array String := #[]
  let mut afterDash := false
  for a in args do
    if a == "--" && !afterDash then
      afterDash := true
      outArgs := outArgs.push "--"
    else if afterDash && (pathBasename a == "emcc" || pathBasename a == "em++") then
      let isCxx := pathBasename a == "em++"
      outArgs := outArgs ++ #[
        cfg.clangTool isCxx,
        "-target", "wasm32-unknown-emscripten",
        "--sysroot=" ++ cache.getSysroot.toString,
        "-DEMSCRIPTEN"
      ]
    else
      outArgs := outArgs.push a
  execProcess cfg (cfg.llvmTool "clang-scan-deps") outArgs

/-- `em-config` — query Emscripten configuration variables (`em-config.py`). -/
def runEmConfig (cfg : Config) (args : Array String) : IO UInt32 := do
  if args.isEmpty || args.contains "-h" || args.contains "--help" then
    IO.println "usage: em-config <PROP>"
    IO.println "Properties: LLVM_ROOT, EMSCRIPTEN_ROOT, BINARYEN_ROOT, NODE_JS, CACHE, PORTS, FROZEN_CACHE, EMSCRIPTEN_VERSION"
    return 0
  let prop := args[0]!
  let val? : Option String := match prop with
    | "LLVM_ROOT"          => some cfg.llvmRoot.toString
    | "EMSCRIPTEN_ROOT"    => some cfg.emscriptenRoot.toString
    | "BINARYEN_ROOT"      => some cfg.binaryenRoot.toString
    | "NODE_JS"            => some (cfg.nodeJs[0]?.getD "node")
    | "CACHE"              => some cfg.cacheDir.toString
    | "PORTS"              => some (cfg.cacheDir / "ports").toString
    | "FROZEN_CACHE"       => some (if cfg.frozenCache then "True" else "False")
    | "EMSCRIPTEN_VERSION" => some emscriptenVersion
    | _                    => none
  match val? with
  | some v => IO.println v; return 0
  | none =>
    IO.eprintln s!"em-config: error: unknown config property '{prop}'"
    return 1

end LeanEmscripten.Tools
