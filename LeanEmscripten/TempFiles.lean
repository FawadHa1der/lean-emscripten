import LeanEmscripten.Utils

namespace LeanEmscripten

/--
Manages temporary files and `EMCC_DEBUG` intermediate output files
(mirrors `tools/tempfiles.py` and `tools/building.py:save_intermediate`).
-/
structure TempFiles where
  tmpDir : System.FilePath
  debugMode : Bool := false
  saveDebugFiles : Bool := false
  counterRef : IO.Ref Nat
  createdRef : IO.Ref (Array System.FilePath)
  intermediateIdxRef : IO.Ref Nat

def TempFiles.create (debugMode : Bool := false) : IO TempFiles := do
  let baseDir : System.FilePath ← do
    if let some envDir ← IO.getEnv "EMCC_TEMP_DIR" then
      if !envDir.isEmpty then
        safeEnsureDirs envDir
        pure (System.FilePath.mk envDir)
      else
        IO.FS.createTempDir
    else if debugMode then
      let d := System.FilePath.mk "/tmp/emscripten_temp"
      safeEnsureDirs d
      pure d
    else
      IO.FS.createTempDir
  let saveDebug := debugMode || ((← IO.getEnv "EMCC_DEBUG_SAVE").getD "" == "1")
  return {
    tmpDir := baseDir
    debugMode := debugMode
    saveDebugFiles := saveDebug
    counterRef := ← IO.mkRef 0
    createdRef := ← IO.mkRef #[]
    intermediateIdxRef := ← IO.mkRef 0
  }

/-- Allocate a unique temporary file path inside `tmpDir` with given `suffix` and optional `prefixStr`. -/
def TempFiles.get (tf : TempFiles) (suffix : String := ".tmp") (prefixStr : String := "emscripten_temp_") : IO System.FilePath := do
  let idx ← tf.counterRef.modifyGet fun n => (n, n + 1)
  let pid ← IO.Process.getPID
  let name := s!"{prefixStr}{pid}_{idx}{suffix}"
  let path := tf.tmpDir / name
  tf.createdRef.modify fun arr => arr.push path
  return path

/-- Return a named file path inside `tmpDir` (mirrors `shared.in_temp`). -/
def TempFiles.inTemp (tf : TempFiles) (name : String) : IO System.FilePath := do
  let path := tf.tmpDir / name
  if let some parent := path.parent then
    safeEnsureDirs parent
  tf.createdRef.modify fun arr => arr.push path
  return path

/-- Create a unique temporary subdirectory inside `tmpDir`. -/
def TempFiles.getDir (tf : TempFiles) (prefixStr : String := "emscripten_dir_") : IO System.FilePath := do
  let idx ← tf.counterRef.modifyGet fun n => (n, n + 1)
  let pid ← IO.Process.getPID
  let dir := tf.tmpDir / s!"{prefixStr}{pid}_{idx}"
  safeEnsureDirs dir
  tf.createdRef.modify fun arr => arr.push dir
  return dir

/-- Save a debug intermediate copy of `src` when `EMCC_DEBUG` is active. -/
def TempFiles.saveIntermediate (tf : TempFiles) (src : System.FilePath) (name : String) : IO Unit := do
  if !tf.debugMode then return
  if !(← isRegularFile src) then return
  let idx ← tf.intermediateIdxRef.modifyGet fun n => (n, n + 1)
  let dst := tf.tmpDir / s!"emcc-{idx}-{name}"
  copyFile src dst

/-- Write a debug intermediate string `content` when `EMCC_DEBUG` is active. -/
def TempFiles.writeIntermediate (tf : TempFiles) (content : String) (name : String) : IO Unit := do
  if !tf.debugMode then return
  let idx ← tf.intermediateIdxRef.modifyGet fun n => (n, n + 1)
  let dst := tf.tmpDir / s!"emcc-{idx}-{name}"
  IO.FS.writeFile dst content

/-- Clean up all registered temporary files and directory (unless `saveDebugFiles` is true). -/
def TempFiles.clean (tf : TempFiles) : IO Unit := do
  if tf.saveDebugFiles then return
  let created ← tf.createdRef.get
  for p in created do
    removeRecursive p
  if (← IO.getEnv "EMCC_TEMP_DIR").isNone then
    removeRecursive tf.tmpDir

/-- Run `action` with a scoped `TempFiles` manager, cleaning up afterwards. -/
def withTempFiles (debugMode : Bool := false) (action : TempFiles → IO α) : IO α := do
  let tf ← TempFiles.create debugMode
  try
    action tf
  finally
    tf.clean

end LeanEmscripten
