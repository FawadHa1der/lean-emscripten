import LeanEmscripten.Utils

namespace LeanEmscripten

/--
Multiprocess advisory file lock backed by Lean 4.36 native `IO.FS.Handle.lock` / `tryLock` / `unlock`.
Supports re-entrant acquisition within the same process via a counter `IO.Ref`.
-/
structure FileLock where
  path : System.FilePath
  countRef : IO.Ref Nat
  handleRef : IO.Ref (Option IO.FS.Handle)

def FileLock.mkNew (path : System.FilePath) : IO FileLock := do
  return {
    path := path
    countRef := ← IO.mkRef 0
    handleRef := ← IO.mkRef none
  }

/-- Acquire exclusive file lock (re-entrant within process). -/
def FileLock.acquire (lock : FileLock) : IO Unit := do
  let count ← lock.countRef.get
  if count > 0 then
    lock.countRef.set (count + 1)
    return
  if let some parent := lock.path.parent then
    safeEnsureDirs parent
  if !(← lock.path.pathExists) then
    try IO.FS.writeFile lock.path "" catch _ => pure ()
  let h ← IO.FS.Handle.mk lock.path .readWrite
  h.lock (exclusive := true)
  lock.handleRef.set (some h)
  lock.countRef.set 1

/-- Release exclusive file lock (decrements re-entrant count; unlocks on 0). -/
def FileLock.release (lock : FileLock) : IO Unit := do
  let count ← lock.countRef.get
  if count == 0 then return
  if count > 1 then
    lock.countRef.set (count - 1)
    return
  lock.countRef.set 0
  if let some h ← lock.handleRef.get then
    try h.unlock catch _ => pure ()
    lock.handleRef.set none

/-- Run `action` while holding the exclusive file lock, always releasing on exit or error. -/
def FileLock.withLock (lock : FileLock) (action : IO α) : IO α := do
  lock.acquire
  try
    action
  finally
    lock.release

/-- Convenience one-shot file lock helper. -/
def withFileLock (path : System.FilePath) (action : IO α) : IO α := do
  let lock ← FileLock.mkNew path
  lock.withLock action

end LeanEmscripten
