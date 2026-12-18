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
Fuel-bounded recursive helper expanding `@file` and `-Wl,@file` response file arguments
(mirrors `tools/response_file.py:substitute_response_files`).
Only expands `@path` if `path` exists as a regular file, matching clang/emcc behavior.
Fails closed when `fuel` reaches `0` (guarding against cyclic response files).
-/
def substituteResponseFilesFuel : Nat → Array String → IO (Array String)
  | 0, _ => throw (IO.userError "response file recursion limit exceeded")
  | fuel + 1, args => do
    let mut out : Array String := Array.mkEmpty args.size
    for arg in args do
      if arg.startsWith "@" && arg.length > 1 then
        let path := strDrop arg 1
        if ← isRegularFile path then
          let nested ← readResponseFile path
          let expanded ← substituteResponseFilesFuel fuel nested
          out := out ++ expanded
        else
          out := out.push arg
      else if arg.startsWith "-Wl,@" && arg.length > 5 then
        let path := strDrop arg 5
        if ← isRegularFile path then
          let nested ← readResponseFile path
          let expanded ← substituteResponseFilesFuel fuel nested
          for tok in expanded do
            out := out.push ("-Wl," ++ tok)
        else
          out := out.push arg
      else
        out := out.push arg
    return out

/-- Recursively expand `@file` and `-Wl,@file` response file arguments (depth cap = 64). -/
def substituteResponseFiles (args : Array String) (depth : Nat := 0) : IO (Array String) :=
  if depth > 64 then
    throw (IO.userError "response file recursion limit exceeded")
  else
    substituteResponseFilesFuel (65 - depth) args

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

/-- Expand any `@response_file` and `-Wl,@response_file` arguments in `args` (with fail-closed recursion depth cap). -/
def expandResponseFiles (args : Array String) (maxDepth : Nat := 32) : IO (Array String) :=
  substituteResponseFilesFuel (maxDepth + 1) args

end LeanEmscripten
