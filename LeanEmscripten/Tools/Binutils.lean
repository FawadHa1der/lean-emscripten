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

/--
`emstrip` — wraps LLVM `llvm-strip`; transparently maps positional `.js`/`.mjs`/`.html` targets
to their companion `.wasm` binary while preserving flag-value pairs (`-o FILE`, `-N SYM`, `#43`).
-/
def runEmstrip (cfg : Config) (args : Array String) : IO UInt32 := do
  let valueFlags : Array String := #[
    "-o", "-K", "-N", "-R", "--keep-symbol", "--strip-symbol", "--remove-section", "--keep-section"
  ]
  let mut mapped : Array String := Array.mkEmpty args.size
  let mut expectFlagVal := false
  for a in args do
    if expectFlagVal then
      mapped := mapped.push a
      expectFlagVal := false
    else if a.startsWith "-" then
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
  execProcess cfg (cfg.llvmTool "llvm-strip") mapped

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
