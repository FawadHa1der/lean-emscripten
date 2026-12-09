import LeanEmscripten.Utils

namespace LeanEmscripten

/-- Strip UTF-8 BOM (`\uFEFF`) if present at start of text. -/
private def stripBom (s : String) : String :=
  if s.startsWith "\uFEFF" then strDrop s 1 else s

/-- Read and tokenize a single response file. -/
def readResponseFile (filename : String) : IO (Array String) := do
  let raw ← IO.FS.readFile filename
  let content := stripBom raw
  match shlexSplit content with
  | .ok toks => return toks
  | .error err => throw (IO.userError s!"failed to parse response file '{filename}': {err}")

/--
Recursively expand `@file` and `-Wl,@file` response file arguments
(mirrors `tools/response_file.py:substitute_response_files`).
Only expands `@path` if `path` exists as a regular file, matching clang/emcc behavior.
-/
partial def substituteResponseFiles (args : Array String) (depth : Nat := 0) : IO (Array String) := do
  if depth > 64 then
    throw (IO.userError "response file recursion limit exceeded")
  let mut out : Array String := Array.mkEmpty args.size
  for arg in args do
    if arg.startsWith "@" && arg.length > 1 then
      let path := strDrop arg 1
      if ← isRegularFile path then
        let nested ← readResponseFile path
        let expanded ← substituteResponseFiles nested (depth + 1)
        out := out ++ expanded
      else
        out := out.push arg
    else if arg.startsWith "-Wl,@" && arg.length > 5 then
      let path := strDrop arg 5
      if ← isRegularFile path then
        let nested ← readResponseFile path
        let expanded ← substituteResponseFiles nested (depth + 1)
        for tok in expanded do
          out := out.push ("-Wl," ++ tok)
      else
        out := out.push arg
    else
      out := out.push arg
  return out

/-- Single-pass char escaper for double-quoted POSIX response-file tokens (`\` → `\\`, `"` → `\"`). -/
def escapeResponseChars : List Char → List Char
  | [] => []
  | '\\' :: cs => '\\' :: '\\' :: escapeResponseChars cs
  | '"' :: cs => '\\' :: '"' :: escapeResponseChars cs
  | c :: cs => c :: escapeResponseChars cs

/-- Escape a single argument for writing into a UTF-8 response file. -/
def escapeResponseArg (arg : String) : String :=
  let needsQuote := arg.isEmpty || arg.any fun c =>
    c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '"' || c == '\'' || c == '\\'
  if !needsQuote then
    arg
  else
    "\"" ++ String.ofList (escapeResponseChars arg.toList) ++ "\""

/-- Write arguments to a response file at `path` (one escaped arg per line). -/
def writeResponseFile (path : System.FilePath) (args : Array String) : IO Unit := do
  let content := "\n".intercalate (args.toList.map escapeResponseArg) ++ "\n"
  IO.FS.writeFile path content

/-- Expand any `@response_file` arguments in `args` (with recursion depth guard). -/
partial def expandResponseFiles (args : Array String) (depth : Nat := 8) : IO (Array String) := do
  if depth == 0 then return args
  let mut out : Array String := Array.mkEmpty args.size
  for a in args do
    if a.startsWith "@" && a.length > 1 then
      let rspPath := strDrop a 1
      if ← isRegularFile rspPath then
        let sub ← readResponseFile rspPath
        let expanded ← expandResponseFiles sub (depth - 1)
        out := out ++ expanded
      else
        out := out.push a
    else
      out := out.push a
  return out

end LeanEmscripten
