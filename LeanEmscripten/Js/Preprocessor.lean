import LeanEmscripten.Utils
import LeanEmscripten.Settings
import LeanEmscripten.Js.Eval

namespace LeanEmscripten.Js

private def charAt (cs : Array Char) (idx : Nat) : Char :=
  cs.getD idx '\x00'

/--
Mangle syntax constructs that Closure/ES6 need placeholders for (`parseTools.mjs:mangleUnsupportedSyntax`).
-/
def mangleUnsupportedSyntax (s : SettingsManager) (text : String) : String := Id.run do
  let mut t := text
  if s.getBool "EXPORT_ES6" then
    t := t.replace "import.meta" "EMSCRIPTEN$IMPORT$META"
  if s.getBool "MODULARIZE" && s.getBool "USE_CLOSURE_COMPILER" then
    if s.getBool "EXPORT_ES6" then
      t := t.replace "await import" "EMSCRIPTEN$AWAIT||import"
    t := t.replace "await createWasm()" "EMSCRIPTEN$AWAIT(createWasm())"
    t := t.replace "await run()" "EMSCRIPTEN$AWAIT(run())"
    t := t.replace "await instantiatePromise" "EMSCRIPTEN$AWAIT(instantiatePromise)"
    t := t.replace "await init()" "EMSCRIPTEN$AWAIT(init())"
  return t

/--
Expand `{{{ code }}}` compile-time macros using the Pure Lean `Js.Eval` environment
(exact port of `src/parseTools.mjs:processMacros`, zero panics).
-/
def processMacros (env : JsScope) (s : SettingsManager) (text : String) (_filename : String := "<macro>") : IO String := do
  let cs := text.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i : Nat := 0
  while i < n do
    if i + 2 < n && charAt cs i == '{' && charAt cs (i + 1) == '{' && charAt cs (i + 2) == '{' then
      let mut j := i + 3
      let mut foundEnd : Option Nat := none
      while j + 2 < n do
        if charAt cs j == '}' && charAt cs (j + 1) == '}' && charAt cs (j + 2) == '}' then
          foundEnd := some j
          break
        j := j + 1
      match foundEnd with
      | some endIdx =>
        let exprSrc := String.ofList (cs.extract (i + 3) endIdx).toList
        let val ← evalJsExprStr env exprSrc
        let repl : String ← match val with
          | .undef | .null => pure ""
          | other => env.toJsString other
        for c in repl.toList do out := out.push c
        i := endIdx + 3
      | none =>
        out := out.push (charAt cs i)
        i := i + 1
    else
      out := out.push (charAt cs i)
      i := i + 1
  return mangleUnsupportedSyntax s (String.ofList out.toList)

/-- Locate an `#include` file relative to `currentDir` or `srcDir`. -/
def findIncludeFile (filename : String) (currentDir srcDir : System.FilePath) : IO (Option System.FilePath) := do
  let fp := System.FilePath.mk filename
  if fp.isAbsolute then
    if ← isRegularFile fp then return some fp else return none
  let c1 := currentDir / filename
  if ← isRegularFile c1 then return some c1
  let c2 := srcDir / filename
  if ← isRegularFile c2 then return some c2
  let c3 := srcDir / "lib" / filename
  if ← isRegularFile c3 then return some c3
  return none

/-- Branch state on preprocessor conditional stack (`IGNORE=0`, `SHOW=1`, `IGNORE_ALL=2`). -/
private inductive ShowState where
  | ignore
  | showLine
  | ignoreAll
  deriving BEq, Inhabited

/-- Pure predicate governing whether a `#warning` directive emits a diagnostic (`upstream #26577`).
    Disabled (`emitWarnings = false`) during `--symbols-only` discovery so JS library `#warning`s
    are emitted once during final `runJsify` instead of twice. -/
def shouldEmitPreprocessorWarning (inActiveBranch emitWarnings : Bool) : Bool :=
  inActiveBranch && emitWarnings

/--
Total fuel-bounded preprocessor (fail-closed on `#include` cycles, zero panics).
Handles `#if`, `#elif`, `#else`, `#endif`, `#include`, `#error`, `#warning`, `#preprocess`,
and preserves CSS `<style>...</style>` blocks inside `.html`/`.htm` files.
-/
def preprocessTextAux (includeFuel : Nat) (env : JsScope) (srcDir : System.FilePath)
    (text : String) (filename : String) (currentDir : System.FilePath)
    (emitWarnings : Bool := true) : IO String := do
  match includeFuel with
  | 0 => throw (IO.userError s!"{filename}: #include recursion limit exceeded")
  | includeFuel + 1 =>
    let unix := text.replace "\r\n" "\n"
    let rawLines := unix.splitOn "\n"
    let lines :=
      match rawLines.reverse with
      | "" :: rest => rest.reverse
      | _ => rawLines
    let ext := (getFileSuffix filename).toLower
    let isHtml := ext == ".html" || ext == ".htm"
    let mut inStyle := false
    let mut stack : Array ShowState := #[]
    let showCurrent (st : Array ShowState) : Bool := st.all (· == .showLine)

    let mut outLines : Array String := Array.mkEmpty lines.length
    let mut lineNum : Nat := 0

    for line in lines do
      lineNum := lineNum + 1
      if isHtml then
        if strContainsSubstr line "<style" && !inStyle then inStyle := true
        if strContainsSubstr line "</style" && inStyle then inStyle := false
        if inStyle then
          if showCurrent stack then outLines := outLines.push line
          continue

      let trimmed := strTrim line
      if trimmed.startsWith "#" then
        let parts := (trimmed.splitOn " ").filter (!·.isEmpty)
        let directive := parts.headD ""
        let arg := strTrim (strDrop trimmed directive.length)

        match directive with
        | "#if" =>
          if !showCurrent stack then
            stack := stack.push .ignoreAll
          else
            let v ← evalJsExprStr env arg
            stack := stack.push (if v.isTruthy then .showLine else .ignore)
        | "#elif" =>
          match stack.back? with
          | none => throw (IO.userError s!"{filename}:{lineNum}: #elif without #if")
          | some top =>
            stack := stack.pop
            match top with
            | .showLine | .ignoreAll =>
              stack := stack.push .ignoreAll
            | .ignore =>
              if !showCurrent stack then
                stack := stack.push .ignoreAll
              else
                let v ← evalJsExprStr env arg
                stack := stack.push (if v.isTruthy then .showLine else .ignore)
        | "#else" =>
          match stack.back? with
          | none => throw (IO.userError s!"{filename}:{lineNum}: #else without #if")
          | some top =>
            stack := stack.pop
            match top with
            | .showLine | .ignoreAll => stack := stack.push .ignoreAll
            | .ignore => stack := stack.push (if showCurrent stack then .showLine else .ignoreAll)
        | "#endif" =>
          if stack.isEmpty then
            throw (IO.userError s!"{filename}:{lineNum}: #endif without #if")
          stack := stack.pop
        | "#include" =>
          if showCurrent stack then
            let incRaw := strTrim arg
            let incName :=
              if incRaw.length >= 2 && ((incRaw.startsWith "\"" && incRaw.endsWith "\"") || (incRaw.startsWith "'" && incRaw.endsWith "'")) then
                strDropEnd (strDrop incRaw 1) 1
              else incRaw
            match ← findIncludeFile incName currentDir srcDir with
            | some fullPath =>
              let incText ← IO.FS.readFile fullPath
              let incDir := System.FilePath.mk (pathDirname fullPath.toString)
              let processed ← preprocessTextAux includeFuel env srcDir incText fullPath.toString incDir emitWarnings
              outLines := outLines.push processed
            | none =>
              throw (IO.userError s!"{filename}:{lineNum}: #include file not found: '{incName}'")
        | "#error" =>
          if showCurrent stack then
            throw (IO.userError s!"{filename}:{lineNum}: #error {arg}")
        | "#warning" =>
          if shouldEmitPreprocessorWarning (showCurrent stack) emitWarnings then
            IO.eprintln s!"warning: {filename}:{lineNum}: {arg}"
        | "#preprocess" =>
          pure ()
        | _ =>
          if showCurrent stack then outLines := outLines.push line
      else
        if showCurrent stack then outLines := outLines.push line

    if !stack.isEmpty then
      throw (IO.userError s!"{filename}: unterminated #if directive")
    return "\n".intercalate outLines.toList ++ (if outLines.isEmpty then "" else "\n")

def preprocessText (env : JsScope) (srcDir : System.FilePath)
    (text : String) (filename : String) (currentDir : System.FilePath)
    (emitWarnings : Bool := true) : IO String :=
  preprocessTextAux 64 env srcDir text filename currentDir emitWarnings

/-- Preprocess a file from disk using `preprocessText`. -/
def preprocessFile (env : JsScope) (srcDir : System.FilePath) (path : System.FilePath)
    (emitWarnings : Bool := true) : IO String := do
  let text ← IO.FS.readFile path
  let dir := System.FilePath.mk (pathDirname path.toString)
  preprocessText env srcDir text path.toString dir emitWarnings

end LeanEmscripten.Js
