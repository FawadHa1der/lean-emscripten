import LeanEmscripten.Utils
import LeanEmscripten.Config
import LeanEmscripten.Process
import LeanEmscripten.Cache
import LeanEmscripten.Building

namespace LeanEmscripten.Tools

/-- Locate our `bin/` directory containing the Lean `emcc`/`em++`/`emar` wrappers
(supports both standalone `<prefix>/bin/lean-emscripten` and dev `.lake/build/bin/` layouts). -/
private def detectLeanBinDir : IO System.FilePath := do
  if let some envDir ← IO.getEnv "LEAN_EMSCRIPTEN_BIN" then
    if !envDir.isEmpty then return System.FilePath.mk envDir
  let app ← IO.appPath
  let emccName := "emcc" ++ wrapperSuffix
  if let some p1 := app.parent then
    -- Standalone install layout: `<prefix>/bin/lean-emscripten` alongside `<prefix>/bin/emcc`
    if ← (p1 / emccName).pathExists then return p1
    -- Dev repo layout: `<repo>/.lake/build/bin/lean-emscripten`, wrappers at `<repo>/bin`
    if let some p2 := p1.parent then
      if let some p3 := p2.parent then
        if let some repoRoot := p3.parent then
          let cand := repoRoot / "bin"
          if ← (cand / emccName).pathExists then return cand
  let cwd ← IO.currentDir
  if ← (cwd / "bin" / emccName).pathExists then return cwd / "bin"
  return app.parent.getD (System.FilePath.mk ".")

/--
`emconfigure` — run a `./configure` script with Emscripten cross-compilation environment
(`CC`, `CXX`, `AR`, `RANLIB`, `NM`, `PKG_CONFIG_LIBDIR`, `EMMAKEN_JUST_CONFIGURE=1`).
-/
def runEmconfigure (cfg : Config) (args : Array String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "emconfigure: error: no command specified (usage: emconfigure ./configure [args...])"
    return 1
  let cache ← Cache.create cfg
  let binDir ← detectLeanBinDir
  let baseEnv ← getBuildingEnv cfg cache binDir
  let env := baseEnv.push ("EMMAKEN_JUST_CONFIGURE", some "1")
  let cmd := args[0]!
  let rest := args.extract 1 args.size
  execProcess cfg cmd rest none env

/--
`emmake` — run `make` (or ninja/scons) with Emscripten cross-compilation environment (`emmake.py`).
-/
def runEmmake (cfg : Config) (args : Array String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "emmake: error: no command specified (usage: emmake make [args...])"
    return 1
  let cache ← Cache.create cfg
  let binDir ← detectLeanBinDir
  let env ← getBuildingEnv cfg cache binDir
  let cmd := args[0]!
  let rest := args.extract 1 args.size
  execProcess cfg cmd rest none env

/--
`emcmake` — run `cmake` with `-DCMAKE_TOOLCHAIN_FILE=.../Emscripten.cmake` and
`-DCMAKE_CROSSCOMPILING_EMULATOR=<node>` plus Emscripten environment (`emcmake.py`).
-/
def runEmcmake (cfg : Config) (args : Array String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "emcmake: error: no command specified (usage: emcmake cmake [args...])"
    return 1
  let cache ← Cache.create cfg
  let binDir ← detectLeanBinDir
  let env ← getBuildingEnv cfg cache binDir
  let cmd := args[0]!
  let rest := args.extract 1 args.size
  let localToolchain :=
    match binDir.parent with
    | some p => p / "cmake" / "Modules" / "Platform" / "Emscripten.cmake"
    | none => (binDir / ".." / "cmake" / "Modules" / "Platform" / "Emscripten.cmake").normalize
  let toolchainFile ←
    if ← isRegularFile localToolchain then pure localToolchain
    else pure (cfg.pathFromRoot "cmake/Modules/Platform/Emscripten.cmake")
  let nodeExe := cfg.nodeJs[0]?.getD "node"
  let mut cmakeArgs : Array String := #[]
  if !rest.any (·.startsWith "-DCMAKE_TOOLCHAIN_FILE=") then
    cmakeArgs := cmakeArgs.push s!"-DCMAKE_TOOLCHAIN_FILE={toolchainFile}"
  if !rest.any (·.startsWith "-DCMAKE_CROSSCOMPILING_EMULATOR=") then
    cmakeArgs := cmakeArgs.push s!"-DCMAKE_CROSSCOMPILING_EMULATOR={nodeExe}"
  if !rest.any (·.startsWith "-DCMAKE_C_COMPILER=") then
    cmakeArgs := cmakeArgs.push s!"-DCMAKE_C_COMPILER={(binDir / ("emcc" ++ wrapperSuffix)).toString}"
  if !rest.any (·.startsWith "-DCMAKE_CXX_COMPILER=") then
    cmakeArgs := cmakeArgs.push s!"-DCMAKE_CXX_COMPILER={(binDir / ("em++" ++ wrapperSuffix)).toString}"
  if !rest.any (·.startsWith "-DCMAKE_AR=") then
    cmakeArgs := cmakeArgs.push s!"-DCMAKE_AR={(binDir / ("emar" ++ wrapperSuffix)).toString}"
  if !rest.any (·.startsWith "-DCMAKE_RANLIB=") then
    cmakeArgs := cmakeArgs.push s!"-DCMAKE_RANLIB={(binDir / ("emranlib" ++ wrapperSuffix)).toString}"
  cmakeArgs := cmakeArgs ++ rest
  execProcess cfg cmd cmakeArgs none env

end LeanEmscripten.Tools
