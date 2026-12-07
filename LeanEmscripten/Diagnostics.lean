import Std.Data.HashMap
import Std.Data.HashSet

namespace LeanEmscripten

/-- Configuration of a single warning category (mirrors `tools/diagnostics.py`). -/
structure WarningCategory where
  enabled : Bool := true
  isError : Bool := false
  shared  : Bool := false
  deriving Repr, Inhabited

/-- Diagnostics state tracking all Emscripten warning categories and color settings. -/
structure DiagnosticsState where
  categories : Std.HashMap String WarningCategory
  allAsErrors : Bool := false
  colorEnabled : Bool := false
  toolName : String := "emcc"
  deriving Inhabited

/-- All 20 upstream Emscripten warning categories with their exact default enablement & shared flags. -/
def defaultWarningCategories : Std.HashMap String WarningCategory := Id.run do
  let specs : Array (String × Bool × Bool) := #[
    ("deprecated", true, true),
    ("experimental", true, false),
    ("legacy-settings", false, false),
    ("linkflags", true, false),
    ("emcc", true, false),
    ("undefined", true, false),
    ("unused-command-line-argument", true, true),
    ("unused-main", true, false),
    ("pthreads-mem-growth", true, false),
    ("em-js-i64", true, false),
    ("js-compiler", true, false),
    ("version-check", true, false),
    ("closure", true, false),
    ("transpile", true, false),
    ("limited-linking-support", true, false),
    ("al", true, false),
    ("compatibility", true, false),
    ("absolute-paths", false, false),
    ("address-of-temporary", true, true),
    ("runtime-preload", true, false),
    ("pointer-sign", true, true),
    ("wasm-exceptions", true, false),
    ("closure-friendly", true, false)
  ]
  let mut m : Std.HashMap String WarningCategory := {}
  for (name, enabled, shared) in specs do
    m := m.insert name { enabled := enabled, isError := false, shared := shared }
  return m

def DiagnosticsState.init (toolName : String := "emcc") : IO DiagnosticsState := do
  let stderr ← IO.getStderr
  let tty ← try stderr.isTty catch _ => pure false
  let noColor := (← IO.getEnv "NO_COLOR").isSome
  return {
    categories := defaultWarningCategories
    allAsErrors := false
    colorEnabled := tty && !noColor
    toolName := toolName
  }

def DiagnosticsState.isEnabled (d : DiagnosticsState) (cat : String) : Bool :=
  match d.categories.get? cat with
  | some c => c.enabled
  | none => true

def DiagnosticsState.isError (d : DiagnosticsState) (cat : String) : Bool :=
  match d.categories.get? cat with
  | some c => c.isError || d.allAsErrors
  | none => d.allAsErrors

def DiagnosticsState.enableWarning (d : DiagnosticsState) (cat : String) (asError : Bool := false) : DiagnosticsState :=
  let prev := d.categories.getD cat {}
  { d with categories := d.categories.insert cat { prev with enabled := true, isError := prev.isError || asError } }

def DiagnosticsState.disableWarning (d : DiagnosticsState) (cat : String) : DiagnosticsState :=
  let prev := d.categories.getD cat {}
  { d with categories := d.categories.insert cat { prev with enabled := false, isError := false } }

def DiagnosticsState.setError (d : DiagnosticsState) (cat : String) (asError : Bool) : DiagnosticsState :=
  let prev := d.categories.getD cat {}
  { d with categories := d.categories.insert cat { prev with isError := asError } }

/--
Process `-W*` flags from argv, updating diagnostics state and returning remaining args
(keeping flags that clang should also see). Mirrors `tools/diagnostics.py:capture_warnings`.
-/
def DiagnosticsState.captureWarnings (d : DiagnosticsState) (args : Array String) : DiagnosticsState × Array String × Bool := Id.run do
  let mut st := d
  let mut out : Array String := Array.mkEmpty args.size
  let mut warnDeprecated := true
  for arg in args do
    if arg == "-fcolor-diagnostics" then
      st := { st with colorEnabled := true }
      out := out.push arg
    else if arg == "-fno-color-diagnostics" then
      st := { st with colorEnabled := false }
      out := out.push arg
    else if arg == "-Werror" then
      st := { st with allAsErrors := true }
      out := out.push arg
    else if arg == "-Wno-error" then
      st := { st with allAsErrors := false }
      out := out.push arg
    else if arg.startsWith "-Werror=" then
      let name := (arg.drop 8).toString
      if let some cat := st.categories.get? name then
        st := st.enableWarning name (asError := true)
        if cat.shared then out := out.push arg
      else
        out := out.push arg
    else if arg.startsWith "-Wno-error=" then
      let name := (arg.drop 11).toString
      if let some cat := st.categories.get? name then
        st := st.setError name false
        if cat.shared then out := out.push arg
      else
        out := out.push arg
    else if arg.startsWith "-Wno-" then
      let name := (arg.drop 5).toString
      if name == "deprecated" then warnDeprecated := false
      if let some cat := st.categories.get? name then
        st := st.disableWarning name
        if cat.shared then out := out.push arg
      else
        out := out.push arg
    else if arg.startsWith "-W" && arg.length > 2 && !arg.startsWith "-Wl," && !arg.startsWith "-Wp," && !arg.startsWith "-Wa," then
      let name := (arg.drop 2).toString
      if let some cat := st.categories.get? name then
        st := st.enableWarning name
        if cat.shared then out := out.push arg
      else
        out := out.push arg
    else
      out := out.push arg
  return (st, out, warnDeprecated)

/-- Emit an error message and throw an `IO.userError`. -/
def exitWithError (msg : String) (toolName : String := "emcc") (color : Bool := false) : IO α := do
  let prefixStr :=
    if color then s!"\x1b[1;31m{toolName}: error:\x1b[0m "
    else s!"{toolName}: error: "
  IO.eprintln (prefixStr ++ msg)
  throw (IO.userError msg)

/-- Emit a warning (or promote to fatal error if `-Werror=<cat>` / `-Werror`). -/
def DiagnosticsState.warn (d : DiagnosticsState) (cat : String) (msg : String) : IO Unit := do
  if !d.isEnabled cat then return
  if d.isError cat then
    exitWithError s!"{msg} [-W{cat}] [-Werror]" d.toolName d.colorEnabled
  else
    let prefixStr :=
      if d.colorEnabled then s!"\x1b[1;35m{d.toolName}: warning:\x1b[0m "
      else s!"{d.toolName}: warning: "
    IO.eprintln s!"{prefixStr}{msg} [-W{cat}]"

/-- Emit an informational message to stderr. -/
def logInfo (msg : String) (toolName : String := "emcc") : IO Unit :=
  IO.eprintln s!"{toolName}:INFO: {msg}"

/-- Emit a debug message when `debugEnabled` is true. -/
def logDebug (debugEnabled : Bool) (msg : String) (toolName : String := "emcc") : IO Unit := do
  if debugEnabled then
    IO.eprintln s!"{toolName}:DEBUG: {msg}"

end LeanEmscripten
