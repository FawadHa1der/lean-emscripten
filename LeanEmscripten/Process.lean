import Std.Sync.Mutex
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

/-- Parse a strictly positive integer (`≥ 1`), returning `none` for zero or non-numeric strings. -/
def parsePositiveNat? (s : String) : Option Nat :=
  match s.trimAscii.toString.toNat? with
  | some n => if n ≥ 1 then some n else none
  | none => none

/-- Resolve the effective concurrency limit from `EMCC_CORES` (when set to a positive integer)
or fall back to `max 1 detectedCores` (mirrors upstream `tools/utils.py:get_num_cores`). -/
def parseEmccCores (envVal : Option String) (detectedCores : Nat) : Nat :=
  match envVal.bind parsePositiveNat? with
  | some n => n
  | none => max 1 detectedCores

/-- Detect available CPU cores on Linux (`nproc`), macOS/BSD (`sysctl -n hw.ncpu`), or Windows
(`NUMBER_OF_PROCESSORS`), falling back safely to `1`. -/
def detectCpuCores : IO Nat := do
  if System.Platform.isWindows then
    if let some s ← IO.getEnv "NUMBER_OF_PROCESSORS" then
      if let some n := parsePositiveNat? s then
        return n
  for (cmd, args) in #[("nproc", #[]), ("sysctl", #["-n", "hw.ncpu"])] do
    try
      let out ← IO.Process.output { cmd := cmd, args := args }
      if out.exitCode == 0 then
        if let some n := parsePositiveNat? out.stdout then
          return n
    catch _ => pure ()
  return 1

/-- Return the number of worker jobs to use for parallel builds (`EMCC_CORES` or host CPU count). -/
def getNumCores : IO Nat := do
  let envVal ← IO.getEnv "EMCC_CORES"
  let detected ← detectCpuCores
  return parseEmccCores envVal detected

/-- Compute the bounded worker count for `numCommands` jobs under limit `maxJobs`. -/
def effectiveWorkerCount (maxJobs numCommands : Nat) : Nat :=
  min (max 1 maxJobs) numCommands

/-- A single external subprocess invocation suitable for bounded parallel execution. -/
structure SubprocJob where
  cmd  : String
  args : Array String
  cwd  : Option System.FilePath := none
  env  : EnvOverlay := #[]
  deriving Repr, Inhabited

/-- Deterministically select the failure with the lowest job index from a set of worker failures. -/
def firstJobFailure? {α : Type} (failures : Array (Nat × α)) : Option (Nat × α) :=
  failures.foldl (init := none) fun best cur =>
    match best with
    | none => some cur
    | some b => if cur.1 < b.1 then some cur else some b

/-- Run `jobs` with up to `maxJobs` concurrent OS subprocesses.
- Runs sequentially via `checkCall` (zero thread overhead) when `numWorkers ≤ 1` or `cfg.skipSubprocs`.
- Otherwise spawns `W = effectiveWorkerCount maxJobs jobs.size` dedicated worker tasks sharing a
  mutex-protected work index:
  - Captures each subprocess's stdout/stderr so diagnostic lines never interleave across workers.
  - Fails fast on the first non-zero exit or spawn error (stops pulling new jobs) while always
    awaiting all already-running children before returning so callers' `finally` cleanup never races
    with an active child process.
  - Deterministically reports the lowest-index failing job's stderr and error message. -/
def runCommandsParallel (cfg : Config) (jobs : Array SubprocJob) (maxJobs : Nat) : IO Unit := do
  if jobs.isEmpty then return
  let numWorkers := effectiveWorkerCount maxJobs jobs.size
  if numWorkers ≤ 1 || cfg.skipSubprocs then
    for j in jobs do
      checkCall cfg j.cmd j.args j.cwd j.env
    return
  let state ← Std.Mutex.new (0, false, (#[] : Array (Nat × String × String)))
  let ioLock ← Std.Mutex.new ()
  let worker : IO Unit := do
    for _ in [:jobs.size] do
      let next? ← state.atomically do
        let (idx, stopped, errs) ← get
        if stopped || idx >= jobs.size then
          return none
        set (idx + 1, stopped, errs)
        return some idx
      let some idx := next? | break
      let j := jobs[idx]!
      try
        let res ←
          if cfg.verbose || cfg.debug then
            ioLock.atomically do
              let _ : Unit ← (IO.eprintln s!" {shlexJoin (#[j.cmd] ++ j.args)}" : IO Unit)
              return ()
            runProcess { cfg with verbose := false, debug := false }
              j.cmd j.args none j.cwd j.env (inheritOutput := false)
          else
            runProcess cfg j.cmd j.args none j.cwd j.env (inheritOutput := false)
        if res.exitCode != 0 then
          let msg := s!"'{shlexJoin (#[j.cmd] ++ j.args)}' failed (returned {res.exitCode})"
          state.atomically do
            let (curIdx, _, errs) ← get
            set (curIdx, true, errs.push (idx, res.stderr, msg))
          break
        else if !res.stdout.isEmpty || !res.stderr.isEmpty then
          ioLock.atomically do
            if !res.stdout.isEmpty then
              let _ : Unit ← (IO.print res.stdout : IO Unit)
              pure ()
            if !res.stderr.isEmpty then
              let _ : Unit ← (IO.eprint res.stderr : IO Unit)
              pure ()
      catch e =>
        state.atomically do
          let (curIdx, _, errs) ← get
          set (curIdx, true, errs.push (idx, "", e.toString))
        break
  let mut tasks : Array (Task (Except IO.Error Unit)) := Array.mkEmpty numWorkers
  for _ in [:numWorkers] do
    tasks := tasks.push (← IO.asTask worker Task.Priority.dedicated)
  -- Always await every worker task before returning/throwing so no child outlives `tmpDir` cleanup.
  let mut taskErr? : Option IO.Error := none
  for t in tasks do
    match t.get with
    | .ok () => pure ()
    | .error e => if taskErr?.isNone then taskErr? := some e
  let (_, _, errs) ← state.atomically get
  if let some (_, errStderr, errMsg) := firstJobFailure? errs then
    if !errStderr.isEmpty then
      IO.eprint errStderr
    throw (IO.userError errMsg)
  if let some e := taskErr? then
    throw e

end LeanEmscripten
