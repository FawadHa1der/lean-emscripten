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
  consecutive slashes (`//`), query/fragment tricks, and any `.` / `..` segment.
- Maps empty / `"/"` to `["index.html"]`.
- Strips a single trailing `"/"` on directory URLs (e.g. `"/sub/"` → `["sub"]`) while
  still rejecting `"/sub//"` and `"//"`.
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
      let strippedLead := if noFrag.startsWith "/" then (noFrag.drop 1).toString else noFrag
      if strippedLead.isEmpty then
        .ok ["index.html"]
      else
        let stripped :=
          if strippedLead.endsWith "/" then (strippedLead.dropEnd 1).toString
          else strippedLead
        if stripped.isEmpty then
          .error "double-slash path rejected"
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
-- Atomic File Write & Canonical Containment Helpers
-- ============================================================================

/--
Pure `IO` atomic file write helper: writes to a unique sibling temp file (`pid` + monotonic
nanosecond nonce so concurrent intra-process `Task.spawn` workers never collide) and renames
atomically into place so concurrent readers never observe half-written artifacts.
-/
def writeFileAtomic (target : System.FilePath) (data : ByteArray) : IO Unit := do
  if let some parent := target.parent then
    if !(← parent.pathExists) then
      IO.FS.createDirAll parent
  let pid ← IO.Process.getPID
  let nonce ← IO.monoNanosNow
  let tmp := System.FilePath.mk s!"{target}.tmp.{pid}.{nonce}"
  try
    IO.FS.writeBinFile tmp data
    IO.FS.rename tmp target
  catch e =>
    try IO.FS.removeFile tmp catch _ => pure ()
    throw e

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
