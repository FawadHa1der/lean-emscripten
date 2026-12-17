namespace LeanEmscripten

/-!
# Audited POSIX Syscall Boundary (`SysIO`), Pure Path Containment & `MockFS` Model

Separates security-critical path containment and symlink-safe filesystem traversal
into a 100% pure, total, zero-`partial`, zero-`!` Functional Core that is directly
verified in `LeanEmscripten/Proofs/Security.lean`.
-/

/-- Split a POSIX path string into normalized non-empty components (pure, total). -/
def splitPathSegments (p : String) : List String :=
  (p.splitOn "/").filter fun seg => !seg.isEmpty && seg != "."

/-- Check whether a single relative path segment is safe (not empty, not `.`, not `..`, no NUL or `\`). -/
def isSafeRelSegment (seg : String) : Bool :=
  !seg.isEmpty &&
  seg != "." &&
  seg != ".." &&
  !seg.toList.any (fun c => c == '\x00' || c == '\\' || c == '/')

/--
Pure, fail-closed relative request path parser for HTTP static serving (`emrun`):
- Rejects NUL bytes, backslashes, leading double-slashes (`//etc/passwd`, `#33`),
  query/fragment tricks, and any `..` segment.
- Maps empty / `"/"` to `["index.html"]`.
- Returns normalized relative segments guaranteed to satisfy `isSafeRelSegment`.
-/
def parseSafeHttpRelSegments (rawPath : String) : Except String (List String) :=
  if rawPath.any (fun c => c == '\x00' || c == '\\') then
    .error "invalid character in request path"
  else
    let noQuery := (rawPath.splitOn "?").headD ""
    let noFrag := (noQuery.splitOn "#").headD ""
    if noFrag.startsWith "//" then
      .error "double-slash path rejected"
    else
      let stripped := if noFrag.startsWith "/" then (noFrag.drop 1).toString else noFrag
      if stripped.isEmpty then
        .ok ["index.html"]
      else
        let rawSegs := stripped.splitOn "/"
        if rawSegs.any (fun s => s.isEmpty || !isSafeRelSegment s) then
          .error "unsafe path segment rejected"
        else
          .ok rawSegs

/--
Pure safe single filename sanitizer for `emrun` `POST ?file=...` dumps:
accepts ONLY a single non-empty basename with no `/`, `\`, NUL, `.` or `..`.
-/
def parseSafeSingleFilename (raw : String) : Except String String :=
  let noQuery := (raw.splitOn "&").headD ""
  -- Take basename only if no traversal
  if noQuery.any (fun c => c == '\x00' || c == '\\' || c == '/') then
    .error "unsafe dump filename"
  else if !isSafeRelSegment noQuery then
    .error "invalid dump filename"
  else
    .ok noQuery

/-- Pure list-prefix predicate representing canonical directory containment (`root ⊆ target`). -/
def pathSegsPrefixOf : List String → List String → Bool
  | [], _ => true
  | r :: rs, t :: ts => (r == t) && pathSegsPrefixOf rs ts
  | _ :: _, [] => false

/--
Pure canonical containment check after OS `realpath` symlink resolution:
`targetReal` is strictly contained within `rootReal` iff the canonical segments of
`rootReal` form a prefix of the canonical segments of `targetReal` (and neither
contains `..` or NUL).
-/
def isCanonicalPathContained (rootReal targetReal : String) : Bool :=
  if rootReal.any (· == '\x00') || targetReal.any (· == '\x00') then false
  else if !rootReal.startsWith "/" || !targetReal.startsWith "/" then false
  else
    let rSegs := splitPathSegments rootReal
    let tSegs := splitPathSegments targetReal
    if rSegs.any (· == "..") || tSegs.any (· == "..") then false
    else pathSegsPrefixOf rSegs tSegs

-- ============================================================================
-- Pure `MockFS` Model for Symlink-Safe `removeRecursive` Verification (#35)
-- ============================================================================

/-- Entry kinds returned by POSIX `lstat` (distinguishing symlinks from real directories). -/
inductive MockEntry where
  | file (data : ByteArray)
  | dir  (children : List String)
  | symlink (target : String)

/-- Pure finite filesystem state mapping canonical paths (`List String`) to `lstat` entries. -/
abbrev MockFS := List String → Option MockEntry

/-- Delete a single exact path entry from `MockFS` without following symlinks (`unlink`/`rmdir`). -/
def mockUnlink (fs : MockFS) (p : List String) : MockFS :=
  fun q => if q == p then none else fs q

/--
Fuel-bounded, total, symlink-safe recursive removal over `MockFS` using `lstat` semantics:
- If `lstat p` is `.file _` or `.symlink _` → calls `mockUnlink` ONLY on `p` (NEVER follows symlink!).
- If `lstat p` is `.dir children` → recursively removes `p ++ [c]` for each child, then removes `p`.
- Mirrors exact control flow of `Utils.removeRecursive` (`symlinkMetadata`).
-/
def removeRecursiveMockList (removeOne : List String → MockFS → MockFS)
    (parent : List String) : List String → MockFS → MockFS
  | [], fs => fs
  | c :: cs, fs => removeRecursiveMockList removeOne parent cs (removeOne (parent ++ [c]) fs)

def removeRecursiveMock : Nat → List String → MockFS → MockFS
  | 0, _, fs => fs
  | fuel + 1, p, fs =>
    match fs p with
    | none => fs
    | some (.file _) => mockUnlink fs p
    | some (.symlink _) => mockUnlink fs p
    | some (.dir children) =>
      let fsAfterChildren := removeRecursiveMockList (removeRecursiveMock fuel) p children fs
      mockUnlink fsAfterChildren p

/--
Pure `IO` atomic file write helper: writes to a unique sibling temp file and renames
atomically into place so concurrent readers never observe half-written artifacts.
-/
def writeFileAtomic (target : System.FilePath) (data : ByteArray) : IO Unit := do
  if let some parent := target.parent then
    if !(← parent.pathExists) then
      IO.FS.createDirAll parent
  let pid ← IO.Process.getPID
  let tmp := System.FilePath.mk s!"{target}.tmp.{pid}"
  IO.FS.writeBinFile tmp data
  IO.FS.rename tmp target

/--
Check containment of a candidate path under `serveRoot` using POSIX `realpath`:
resolves symlinks on both `serveRoot` and `candidate`, returning `some canonicalPath`
ONLY if `candidate` exists and resolves strictly inside `serveRoot`.
-/
def resolveContainedRealPath (serveRoot candidate : System.FilePath) : IO (Option System.FilePath) := do
  try
    let rootReal ← IO.FS.realPath serveRoot
    let candReal ← IO.FS.realPath candidate
    if isCanonicalPathContained rootReal.toString candReal.toString then
      return some candReal
    else
      return none
  catch _ =>
    return none

end LeanEmscripten
