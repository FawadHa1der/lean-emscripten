import LeanEmscripten.Utils
import LeanEmscripten.SysIO
import LeanEmscripten.Version
import LeanEmscripten.Config
import LeanEmscripten.FileLock
import LeanEmscripten.Settings
import LeanEmscripten.Cmdline
import LeanEmscripten.AbiFingerprint

namespace LeanEmscripten

/-- Cache layout & synchronized builder manager (mirrors `tools/cache.py`). -/
structure Cache where
  rootDir     : System.FilePath
  frozenCache : Bool := false
  lock        : FileLock

def Cache.create (cfg : Config) : IO Cache := do
  let lock ← FileLock.mkNew (cfg.cacheDir / "cache.lock")
  return {
    rootDir := cfg.cacheDir
    frozenCache := cfg.frozenCache
    lock := lock
  }

def Cache.getPath (c : Cache) (rel : String) : System.FilePath :=
  c.rootDir / rel

def Cache.getSysroot (c : Cache) : System.FilePath :=
  c.rootDir / "sysroot"

def Cache.getIncludeDir (c : Cache) : System.FilePath :=
  c.getSysroot / "include"

/-- Compute target-specific relative library directory (e.g. `sysroot/lib/wasm32-emscripten/lto-pic`) via `AbiFingerprint`. -/
def Cache.getLibDirRelative (s : SettingsManager) (opts : EmccOptions) : String :=
  (AbiFingerprint.fromSettings s opts).toLibDirRelative

def Cache.getLibDir (c : Cache) (s : SettingsManager) (opts : EmccOptions) : System.FilePath :=
  c.rootDir / Cache.getLibDirRelative s opts

def Cache.getLibName (c : Cache) (s : SettingsManager) (opts : EmccOptions) (name : String) : System.FilePath :=
  c.getLibDir s opts / name

/-- Clear the entire cache directory (for `--clear-cache`). -/
def Cache.erase (c : Cache) : IO Unit := do
  c.lock.withLock do
    if ← c.rootDir.pathExists then
      let entries ← c.rootDir.readDir
      for e in entries do
        if e.fileName != "cache.lock" then
          removeRecursive e.path

/--
Retrieve or build a cached artifact under exclusive `cache.lock` with atomic temp-stage + rename publish
(mirrors `tools/cache.py:Cache.get`, preventing concurrent readers from ever observing partial files — `#51`).
-/
def Cache.get (c : Cache) (shortname : String) (creator : System.FilePath → IO Unit)
    (what : String := "") (force : Bool := false) (quiet : Bool := false) : IO System.FilePath := do
  let target := c.rootDir / shortname
  if !force && (← isRegularFile target) then
    return target
  if c.frozenCache then
    throw (IO.userError s!"FROZEN_CACHE is set, but cached file '{shortname}' does not exist")
  c.lock.withLock do
    if !force && (← isRegularFile target) then
      return target
    if let some parent := target.parent then
      safeEnsureDirs parent
    if !quiet && !what.isEmpty then
      IO.eprintln s!"cache:INFO: generating {what}: {shortname}"
    let pid ← IO.Process.getPID
    let stagePath := System.FilePath.mk (target.toString ++ s!".tmp.{pid}")
    try
      creator stagePath
      if !(← isRegularFile stagePath) then
        throw (IO.userError s!"cache creator did not produce expected file: {target}")
      IO.FS.rename stagePath target
    catch e =>
      try IO.FS.removeFile stagePath catch _ => pure ()
      throw e
    return target

/--
Per-file locked content cache with atomic publish and bounded entry count (mirrors `emscripten.py:get_cached_file`).
-/
def Cache.getCachedFile (c : Cache) (filetype filename : String)
    (generator : IO String) (cacheLimit : Nat := 500)
    (shouldCache : String → Bool := fun _ => true) : IO String := do
  if c.frozenCache then
    let existing := c.rootDir / filetype / filename
    if ← isRegularFile existing then
      return ← IO.FS.readFile existing
    return ← generator
  let dir := c.rootDir / filetype
  safeEnsureDirs dir
  let filePath := dir / filename
  let lockPath := dir / (filename ++ ".lock")
  let content ← withFileLock lockPath do
    if ← isRegularFile filePath then
      IO.FS.readFile filePath
    else
      let generated ← generator
      if shouldCache generated then
        writeFileAtomic filePath generated.toUTF8
      return generated
  -- Prune oldest entries if directory exceeds `cacheLimit`
  let entries ← dir.readDir
  let dataEntries := entries.filter fun e => !e.fileName.endsWith ".lock" && !strContainsSubstr e.fileName ".tmp."
  if dataEntries.size > cacheLimit then
    let dirLock := c.rootDir / (filetype ++ ".lock")
    withFileLock dirLock do
      let freshEntries ← dir.readDir
      let dataOnly := freshEntries.filter fun e => !e.fileName.endsWith ".lock" && !strContainsSubstr e.fileName ".tmp."
      if dataOnly.size > cacheLimit then
        let mut withMtime : Array (Int × System.FilePath) := #[]
        for e in dataOnly do
          let md ← try some <$> e.path.metadata catch _ => pure none
          let mt := match md with | some m => m.modified.sec | none => 0
          withMtime := withMtime.push (mt, e.path)
        let sorted := withMtime.qsort fun a b => a.1 < b.1
        let dropCount := sorted.size - cacheLimit
        for i in [:dropCount] do
          if let some entry := sorted[i]? then
            try IO.FS.removeFile entry.2 catch _ => pure ()
  return content

/-- Verify `cache/sanity.txt` matches current Emscripten version & LLVM root. -/
def Cache.checkSanity (c : Cache) (cfg : Config) (force : Bool := false) : IO Unit := do
  if !force then
    if cfg.skipSubprocs || c.frozenCache || ((← IO.getEnv "EMCC_SKIP_SANITY_CHECK").getD "" == "1") then
      return
  let expected := s!"{emscriptenVersion}"
  let sanityFile := c.rootDir / "sanity_lean.txt"
  if !force && (← isRegularFile sanityFile) then
    let cur := strTrim (← IO.FS.readFile sanityFile)
    if cur == expected then return
  -- Verify clang exists
  if !(← isRegularFile (cfg.clangTool false)) then
    throw (IO.userError s!"LLVM clang not found at '{cfg.clangTool false}'")
  if !(← isRegularFile (cfg.llvmTool "wasm-ld")) then
    throw (IO.userError s!"LLVM wasm-ld not found at '{cfg.llvmTool "wasm-ld"}'")
  if !c.frozenCache then
    safeEnsureDirs c.rootDir
    try writeFileAtomic sanityFile (expected ++ "\n").toUTF8 catch _ => pure ()

end LeanEmscripten
