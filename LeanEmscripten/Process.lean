import LeanEmscripten.Config
import LeanEmscripten.Utils
import LeanEmscripten.ResponseFile
import LeanEmscripten.TempFiles

namespace LeanEmscripten

/-- Captured result of running an external process. -/
structure ProcessResult where
  exitCode : UInt32
  stdout   : String
  stderr   : String
  deriving Repr, Inhabited

/-- Environment overlay entry (`some v` sets/overrides, `none` unsets). -/
abbrev EnvOverlay := Array (String × Option String)

/--
Run a subprocess capturing stdout and stderr, with optional stdin payload and env overlay.
Respects `cfg.verbose` (`EMCC_VERBOSE`) and `cfg.skipSubprocs` (`-###`).
-/
def runProcess (cfg : Config) (cmd : String) (args : Array String)
    (stdinData : Option String := none)
    (cwd : Option System.FilePath := none)
    (env : EnvOverlay := #[])
    (inheritOutput : Bool := false) : IO ProcessResult := do
  if cfg.verbose || cfg.debug || cfg.skipSubprocs then
    IO.eprintln s!" {shlexJoin (#[cmd] ++ args)}"
  if cfg.skipSubprocs then
    return { exitCode := 0, stdout := "", stderr := "" }
  match stdinData, inheritOutput with
  | none, true =>
    let child ← IO.Process.spawn {
      cmd := cmd, args := args, cwd := cwd, env := env
      stdin := .inherit, stdout := .inherit, stderr := .inherit
    }
    let code ← child.wait
    return { exitCode := code, stdout := "", stderr := "" }
  | some data, true =>
    let child ← IO.Process.spawn {
      cmd := cmd, args := args, cwd := cwd, env := env
      stdin := .piped, stdout := .inherit, stderr := .inherit
    }
    let (stdinH, child') ← child.takeStdin
    stdinH.putStr data
    stdinH.flush
    let code ← child'.wait
    return { exitCode := code, stdout := "", stderr := "" }
  | some data, false =>
    let child ← IO.Process.spawn {
      cmd := cmd, args := args, cwd := cwd, env := env
      stdin := .piped, stdout := .piped, stderr := .piped
    }
    let (stdinH, child') ← child.takeStdin
    stdinH.putStr data
    stdinH.flush
    let stdoutTask ← IO.asTask child'.stdout.readToEnd
    let stderrTask ← IO.asTask child'.stderr.readToEnd
    let code ← child'.wait
    let outStr ← IO.ofExcept stdoutTask.get
    let errStr ← IO.ofExcept stderrTask.get
    return { exitCode := code, stdout := outStr, stderr := errStr }
  | none, false =>
    let child ← IO.Process.spawn {
      cmd := cmd, args := args, cwd := cwd, env := env
      stdin := .inherit, stdout := .piped, stderr := .piped
    }
    let stdoutTask ← IO.asTask child.stdout.readToEnd
    let stderrTask ← IO.asTask child.stderr.readToEnd
    let code ← child.wait
    let outStr ← IO.ofExcept stdoutTask.get
    let errStr ← IO.ofExcept stderrTask.get
    return { exitCode := code, stdout := outStr, stderr := errStr }

/-- Run a subprocess inheriting stdio and throw if exit code is non-zero. -/
def checkCall (cfg : Config) (cmd : String) (args : Array String)
    (cwd : Option System.FilePath := none)
    (env : EnvOverlay := #[]) : IO Unit := do
  let res ← runProcess cfg cmd args none cwd env (inheritOutput := true)
  if res.exitCode != 0 then
    throw (IO.userError s!"'{shlexJoin (#[cmd] ++ args)}' failed (returned {res.exitCode})")

/-- Run a subprocess capturing stdout (inheriting stderr) and throw if exit code is non-zero. -/
def checkOutput (cfg : Config) (cmd : String) (args : Array String)
    (stdinData : Option String := none)
    (cwd : Option System.FilePath := none)
    (env : EnvOverlay := #[]) : IO String := do
  let res ← runProcess cfg cmd args stdinData cwd env (inheritOutput := false)
  if !res.stderr.isEmpty then
    IO.eprint res.stderr
  if res.exitCode != 0 then
    throw (IO.userError s!"'{shlexJoin (#[cmd] ++ args)}' failed (returned {res.exitCode})")
  return res.stdout

/-- Run a Node.js JS tool script (e.g. `dist/compiler.mjs` or `dist/acorn-optimizer.mjs`). -/
def runJsTool (cfg : Config) (script : System.FilePath) (args : Array String)
    (stdinData : Option String := none)
    (cwd : Option System.FilePath := none) : IO String := do
  let nodeExe := cfg.nodeJs[0]?.getD "node"
  let nodeExtra := cfg.nodeJs.extract 1 cfg.nodeJs.size
  let fullArgs := nodeExtra ++ #[script.toString] ++ args
  let mut env : EnvOverlay := #[]
  if !cfg.frozenCache then
    let nodeCache := cfg.cacheDir / "node_compile_cache"
    try safeEnsureDirs nodeCache catch _ => pure ()
    env := env.push ("NODE_COMPILE_CACHE", some nodeCache.toString)
  checkOutput cfg nodeExe fullArgs stdinData cwd env

/--
If the command line exceeds 7000 characters (or `EM_FORCE_RESPONSE_FILES=1`),
write `args` to a temporary `.rsp.utf-8` response file and return `#["@<rsp>"]`.
-/
def maybeUseResponseFile (tf : TempFiles) (cmd : String) (args : Array String) : IO (Array String) := do
  let forceRsp := (← IO.getEnv "EM_FORCE_RESPONSE_FILES").getD "" == "1"
  let totalLen := args.foldl (init := cmd.length) fun acc a => acc + a.length + 1
  if forceRsp || totalLen > 7000 then
    let rspPath ← tf.get ".rsp.utf-8" "emscripten_"
    writeResponseFile rspPath args
    return #[s!"@{rspPath}"]
  else
    return args

/-- Run a command as final exec-like exit, returning its exact UInt32 exit code. -/
def execProcess (cfg : Config) (cmd : String) (args : Array String)
    (cwd : Option System.FilePath := none)
    (env : EnvOverlay := #[]) : IO UInt32 := do
  let res ← runProcess cfg cmd args none cwd env (inheritOutput := true)
  return res.exitCode

end LeanEmscripten
