import Lean.Data.Json
import Std.Data.HashSet

namespace LeanEmscripten

/-- Trim ASCII whitespace from both ends of a `String`. -/
@[inline] def strTrim (s : String) : String :=
  s.trimAscii.toString

/-- Drop `n` characters from the front of a `String`. -/
@[inline] def strDrop (s : String) (n : Nat) : String :=
  (s.drop n).toString

/-- Drop `n` characters from the end of a `String`. -/
@[inline] def strDropEnd (s : String) (n : Nat) : String :=
  (s.dropEnd n).toString

/-- Check if `haystack` contains `needle` as a substring. -/
def strContainsSubstr (haystack needle : String) : Bool :=
  if needle.isEmpty then true
  else (haystack.splitOn needle).length > 1

/-- Align `n` upward to the next multiple of `alignment` (for `alignment > 0`). -/
def alignMemory (n : Nat) (alignment : Nat := 16) : Nat :=
  if alignment == 0 then n
  else ((n + alignment - 1) / alignment) * alignment

/-- Mangle a C/JS symbol name to assembly/JS level (`$foo` -> `foo`, `foo` -> `_foo`). -/
def asmjsMangle (name : String) : String :=
  if name == "__main_argc_argv" then
    "_main"
  else if name.startsWith "$" then
    strDrop name 1
  else
    "_" ++ name

/-- Strip leading underscore from a mangled C symbol name. -/
def demangleCSymbol (name : String) : String :=
  if name.startsWith "_" then strDrop name 1 else name

/-- Return the extension including leading dot (e.g. `".c"`), or `""` if none. -/
def getFileSuffix (path : String) : String :=
  let fp := System.FilePath.mk path
  match fp.extension with
  | some ext => "." ++ ext
  | none => ""

/-- Return path without its last extension. -/
def unsuffixed (path : String) : String :=
  let fp := System.FilePath.mk path
  match fp.extension with
  | none => path
  | some ext =>
    let suffixLen := ext.length + 1
    if path.length >= suffixLen then strDropEnd path suffixLen else path

/-- Return basename without its last extension. -/
def unsuffixedBasename (path : String) : String :=
  let fp := System.FilePath.mk path
  match fp.fileStem with
  | some s => s
  | none => path

/-- Return basename (file name with extension). -/
def pathBasename (path : String) : String :=
  let fp := System.FilePath.mk path
  match fp.fileName with
  | some s => s
  | none => path

/-- Return parent directory as String, or `"."` if none. -/
def pathDirname (path : String) : String :=
  let fp := System.FilePath.mk path
  match fp.parent with
  | some p => p.toString
  | none => "."

/-- Replace suffix if present, or append `newSuffix` (which should include leading `.`). -/
def replaceSuffix (path newSuffix : String) : String :=
  unsuffixed path ++ newSuffix

/-- Replace suffix if `path` has one, else append `newSuffix`. -/
def replaceOrAppendSuffix (path newSuffix : String) : String :=
  if (getFileSuffix path).isEmpty then path ++ newSuffix
  else unsuffixed path ++ newSuffix

/-- Check if `s` is an ASCII unsigned decimal integer. -/
def isUnsignedInt (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit

/-- Decode a single ASCII digit in `radix ∈ {2, 8, 10, 16}`. -/
def parseRadixDigit? (radix : Nat) (c : Char) : Option Nat :=
  let n := c.toNat
  let d? : Option Nat :=
    if '0'.toNat <= n && n <= '9'.toNat then some (n - '0'.toNat)
    else if 'a'.toNat <= n && n <= 'f'.toNat then some (n - 'a'.toNat + 10)
    else if 'A'.toNat <= n && n <= 'F'.toNat then some (n - 'A'.toNat + 10)
    else none
  match d? with
  | some d => if d < radix then some d else none
  | none => none

/-- Parse a non-empty list of digits in `radix` (`2`, `8`, `10`, or `16`). -/
def parseRadixNat? (radix : Nat) (cs : List Char) : Option Nat :=
  if cs.isEmpty then none
  else
    cs.foldl (init := some 0) fun acc c =>
      acc.bind fun v =>
        (parseRadixDigit? radix c).map fun d => v * radix + d

/-- Parse decimal, `0x`/`0X` hex, `0o`/`0O` octal, or `0b`/`0B` binary signed integer (ignoring `_` separators). -/
def parseIntAuto (s : String) : Option Int :=
  let t := (strTrim s).replace "_" ""
  if t.isEmpty then none
  else
    let (neg, rest) : Bool × String :=
      if t.startsWith "-" then (true, strDrop t 1)
      else if t.startsWith "+" then (false, strDrop t 1)
      else (false, t)
    let natOpt : Option Nat :=
      if rest.startsWith "0x" || rest.startsWith "0X" then
        parseRadixNat? 16 (strDrop rest 2).toList
      else if rest.startsWith "0o" || rest.startsWith "0O" then
        parseRadixNat? 8 (strDrop rest 2).toList
      else if rest.startsWith "0b" || rest.startsWith "0B" then
        parseRadixNat? 2 (strDrop rest 2).toList
      else
        parseRadixNat? 10 rest.toList
    natOpt.map fun n => if neg then -(n : Int) else (n : Int)

/-- Parse any valid JS/JSON floating-point literal (e.g. `"0.2"`, `".5"`, `"5."`, `"5.e2"`, `"-3.14"`, `"1e+5"`, `"1_000.5"`). -/
def parseFloat? (s : String) : Option Float :=
  let t0 := (strTrim s).replace "_" ""
  if t0.isEmpty then none
  else
    let t1 := if t0.startsWith "+" then strDrop t0 1 else t0
    if !t1.any Char.isDigit || t1.startsWith ".e" || t1.startsWith ".E" ||
       t1.startsWith "-.e" || t1.startsWith "-.E" then none
    else
      let t2 :=
        if t1.startsWith "." then "0" ++ t1
        else if t1.startsWith "-." then "-0." ++ strDrop t1 2
        else t1
      let t3 := (t2.replace ".e" ".0e").replace ".E" ".0E"
      let norm := if t3.endsWith "." then t3 ++ "0" else t3
      match Lean.Json.parse norm with
      | .ok (.num n) => some n.toFloat
      | _ => none

/-- Parse any valid ECMAScript numeric literal (`0x`, `0o`, `0b`, decimal, `.5`, `5.`, `1e+5`, `_`, BigInt `n`). -/
def parseJsNumber? (raw : String) : Option Float :=
  let clean := (if raw.endsWith "n" then strDropEnd raw 1 else raw).replace "_" ""
  if clean.isEmpty then none
  else
    match parseIntAuto clean with
    | some iv => some (Float.ofInt iv)
    | none =>
      if raw.endsWith "n" then none
      else parseFloat? clean

/-- Expand Emscripten byte-size suffixes (`B`, `KB`, `MB`, `GB`, `TB`, case-insensitive). -/
def expandByteSizeSuffixes (value : String) : String :=
  let t := strTrim value
  let lower := t.toLower
  let (numStr, mult) : String × Nat :=
    if lower.endsWith "tb" then (strDropEnd t 2, 1024 * 1024 * 1024 * 1024)
    else if lower.endsWith "gb" then (strDropEnd t 2, 1024 * 1024 * 1024)
    else if lower.endsWith "mb" then (strDropEnd t 2, 1024 * 1024)
    else if lower.endsWith "kb" then (strDropEnd t 2, 1024)
    else if lower.endsWith "b" then (strDropEnd t 1, 1)
    else (t, 1)
  match (strTrim numStr).toNat? with
  | some n => toString (n * mult)
  | none => value

/-- POSIX shell tokenizer (`shlex.split` compatible for response files and `EMCC_CFLAGS`). -/
def shlexSplit (input : String) : Except String (Array String) := Id.run do
  let cs := input.toList.toArray
  let mut tokens : Array String := #[]
  let mut cur : Array Char := #[]
  let mut inToken := false
  let mut inSingle := false
  let mut inDouble := false
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if inSingle then
      if c == '\'' then
        inSingle := false
      else
        cur := cur.push c
      i := i + 1
    else if inDouble then
      if c == '"' then
        inDouble := false
        i := i + 1
      else if c == '\\' && i + 1 < cs.size then
        let nxt := cs[i + 1]!
        if nxt == '"' || nxt == '\\' || nxt == '$' || nxt == '`' || nxt == '\n' then
          cur := cur.push nxt
          i := i + 2
        else
          cur := cur.push c
          i := i + 1
      else
        cur := cur.push c
        i := i + 1
    else
      if c == ' ' || c == '\t' || c == '\n' || c == '\r' then
        if inToken then
          tokens := tokens.push (String.ofList cur.toList)
          cur := #[]
          inToken := false
        i := i + 1
      else if c == '\'' then
        inSingle := true
        inToken := true
        i := i + 1
      else if c == '"' then
        inDouble := true
        inToken := true
        i := i + 1
      else if c == '\\' then
        inToken := true
        if i + 1 < cs.size then
          cur := cur.push cs[i + 1]!
          i := i + 2
        else
          i := i + 1
      else
        inToken := true
        cur := cur.push c
        i := i + 1
  if inSingle || inDouble then
    return .error "No closing quotation in shell string"
  if inToken then
    tokens := tokens.push (String.ofList cur.toList)
  return .ok tokens

/-- POSIX shell quoting of a single argument (`shlex.quote`). -/
def shlexQuote (s : String) : String :=
  if s.isEmpty then "''"
  else
    let safe := s.all fun c =>
      c.isAlphanum || c == '@' || c == '%' || c == '+' || c == '=' ||
      c == ':' || c == ',' || c == '.' || c == '/' || c == '-' || c == '_'
    if safe then s
    else "'" ++ s.replace "'" "'\"'\"'" ++ "'"

/-- Join argv list with POSIX shell quoting (`shlex.join`). -/
def shlexJoin (args : Array String) : String :=
  " ".intercalate (args.toList.map shlexQuote)

/-- Simple glob pattern matcher supporting `*` and `?` (like Python `fnmatch.fnmatch`). -/
def globMatch (pat text : String) : Bool :=
  let p := pat.toList.toArray
  let t := text.toList.toArray
  Id.run do
    let mut pi := 0
    let mut ti := 0
    let mut starPi : Option Nat := none
    let mut starTi := 0
    while ti < t.size do
      if pi < p.size && (p[pi]! == '?' || p[pi]! == t[ti]!) then
        pi := pi + 1
        ti := ti + 1
      else if pi < p.size && p[pi]! == '*' then
        starPi := some pi
        starTi := ti
        pi := pi + 1
      else if let some sp := starPi then
        pi := sp + 1
        starTi := starTi + 1
        ti := starTi
      else
        return false
    while pi < p.size && p[pi]! == '*' do
      pi := pi + 1
    return pi == p.size

/-- Levenshtein edit distance for close-match setting typo suggestions. -/
def editDistance (a b : String) : Nat := Id.run do
  let ca := a.toList.toArray
  let cb := b.toList.toArray
  let m := ca.size
  let n := cb.size
  if m == 0 then return n
  if n == 0 then return m
  let mut prev : Array Nat := Array.range (n + 1)
  let mut curr : Array Nat := Array.replicate (n + 1) 0
  for i in [:m] do
    curr := curr.set! 0 (i + 1)
    for j in [:n] do
      let cost := if ca[i]! == cb[j]! then 0 else 1
      let del := prev[j + 1]! + 1
      let ins := curr[j]! + 1
      let sub := prev[j]! + cost
      curr := curr.set! (j + 1) (min del (min ins sub))
    prev := curr
  return prev[n]!

/-- Return up to `limit` closest matching candidates (like `difflib.get_close_matches`). -/
def getCloseMatches (word : String) (candidates : Array String) (limit : Nat := 3) : Array String := Id.run do
  let mut scored : Array (Nat × String) := #[]
  let wLen := max 1 word.length
  for c in candidates do
    let d := editDistance word c
    let maxLen := max wLen c.length
    if d * 5 <= maxLen * 2 || (word.length >= 4 && strContainsSubstr c word) then
      scored := scored.push (d, c)
  let sorted := scored.qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2 < b.2
  return (sorted.take limit).map (·.2)

/-- Read first `n` bytes of a file if readable. -/
def readMagic (path : String) (n : Nat) : IO ByteArray := do
  try
    let h ← IO.FS.Handle.mk path .read
    h.read n.toUSize
  catch _ =>
    return ByteArray.empty

/-- Check if file starts with WebAssembly binary magic `\0asm`. -/
def isWasmFile (path : String) : IO Bool := do
  let m ← readMagic path 4
  return m.size >= 4 && m[0]! == 0x00 && m[1]! == 0x61 && m[2]! == 0x73 && m[3]! == 0x6d

/-- Check if file is a Unix `ar` archive (`!<arch>\n` or `!<thin>\n`). -/
def isArFile (path : String) : IO Bool := do
  let m ← readMagic path 8
  if m.size < 8 then return false
  match String.fromUTF8? m with
  | some s => return s == "!<arch>\n" || s == "!<thin>\n"
  | none => return false

/-- Check if file is LLVM bitcode (`BC\xc0\xde` or wrapper `\xde\xc0\x17\x0b`). -/
def isBitcodeFile (path : String) : IO Bool := do
  let m ← readMagic path 4
  if m.size < 4 then return false
  let bc := m[0]! == 0x42 && m[1]! == 0x43 && m[2]! == 0xc0 && m[3]! == 0xde
  let wrap := m[0]! == 0xde && m[1]! == 0xc0 && m[2]! == 0x17 && m[3]! == 0x0b
  return bc || wrap

/-- Check if a file exists and is a regular file (not directory). -/
def isRegularFile (path : System.FilePath) : IO Bool := do
  if !(← path.pathExists) then return false
  return !(← path.isDir)

/-- Ensure directory and parents exist. -/
def safeEnsureDirs (dir : System.FilePath) : IO Unit := do
  if !(← dir.pathExists) then
    IO.FS.createDirAll dir

/-- Copy file binary contents from `src` to `dst`, creating parent directory if needed. -/
def copyFile (src dst : System.FilePath) : IO Unit := do
  if let some parent := dst.parent then
    safeEnsureDirs parent
  let data ← IO.FS.readBinFile src
  IO.FS.writeBinFile dst data

/-- Fuel-bounded recursive directory copy (total, prevents symlink cycles). -/
def copyDirRecursiveAux (fuel : Nat) (src dst : System.FilePath) : IO Unit := do
  match fuel with
  | 0 => throw (IO.userError s!"copyDirRecursive: directory nesting limit exceeded at '{src}'")
  | fuel + 1 =>
    safeEnsureDirs dst
    let entries ← src.readDir
    for entry in entries do
      let sp := entry.path
      let dp := dst / entry.fileName
      if ← sp.isDir then
        copyDirRecursiveAux fuel sp dp
      else
        copyFile sp dp

/-- Recursively copy directory `src` into `dst`. -/
def copyDirRecursive (src dst : System.FilePath) : IO Unit :=
  copyDirRecursiveAux 128 src dst

/--
Fuel-bounded recursive removal of a file, symlink, or real directory (`#35`).
Uses `symlinkMetadata` (`lstat`) so symlinks (including directory symlinks) are unlinked
directly and NEVER followed outside the target subtree.
-/
def removeRecursiveAux (fuel : Nat) (path : System.FilePath) : IO Unit := do
  match fuel with
  | 0 => throw (IO.userError s!"removeRecursive: directory nesting depth exceeded at '{path}'")
  | fuel + 1 =>
    let mdOpt ← try some <$> path.symlinkMetadata catch _ => pure none
    match mdOpt with
    | none => return
    | some md =>
      match md.type with
      | .dir =>
        let entries ← try path.readDir catch _ => pure #[]
        for entry in entries do
          removeRecursiveAux fuel entry.path
        try IO.FS.removeDir path catch _ => pure ()
      | _ =>
        try IO.FS.removeFile path catch _ => pure ()

/-- Recursively remove a file, symlink, or real directory if it exists. -/
def removeRecursive (path : System.FilePath) : IO Unit :=
  removeRecursiveAux 128 path

/-- Convert path to absolute path using current working directory if relative. -/
def abspath (path : System.FilePath) : IO System.FilePath := do
  if path.isAbsolute then
    return path.normalize
  else
    let cwd ← IO.currentDir
    return (cwd / path).normalize

/-- Platform executable suffix (`".exe"` on Windows, `""` on POSIX). -/
def exeSuffix : String :=
  if System.Platform.isWindows then ".exe" else ""

/-- Platform script wrapper suffix (`".cmd"` on Windows, `""` on POSIX). -/
def wrapperSuffix : String :=
  if System.Platform.isWindows then ".cmd" else ""

/-- Search `PATH` for an executable binary (cross-platform POSIX + Windows `.exe`/`.cmd`/`.bat`). -/
def findInPath (exe : String) : IO (Option System.FilePath) := do
  let fp := System.FilePath.mk exe
  if exe.contains '/' || exe.contains '\\' then
    if ← isRegularFile fp then return some fp
    if System.Platform.isWindows && !exe.endsWith ".exe" then
      let fpExe := System.FilePath.mk (exe ++ ".exe")
      if ← isRegularFile fpExe then return some fpExe
    return none
  let pathEnv := (← IO.getEnv "PATH").getD ""
  let candidates : Array String :=
    if System.Platform.isWindows && !exe.endsWith ".exe" && !exe.endsWith ".cmd" && !exe.endsWith ".bat" then
      #[exe ++ ".exe", exe ++ ".cmd", exe ++ ".bat", exe]
    else
      #[exe]
  for dir in System.SearchPath.parse pathEnv do
    for name in candidates do
      let candidate := dir / name
      if ← isRegularFile candidate then
        return some candidate
  return none

/-- Deduplicate an array while preserving first-seen order. -/
def dedupPreserveOrder [BEq α] [Hashable α] (xs : Array α) : Array α := Id.run do
  let mut seen : Std.HashSet α := {}
  let mut out : Array α := Array.mkEmpty xs.size
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out

end LeanEmscripten
