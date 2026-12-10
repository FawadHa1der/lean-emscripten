import LeanEmscripten.Utils
import LeanEmscripten.Encoding.Base64
import LeanEmscripten.Settings
import LeanEmscripten.Js.Eval
import LeanEmscripten.Js.Preprocessor
import LeanEmscripten.Js.ParseTools
import LeanEmscripten.Js.Manipulation

namespace LeanEmscripten

/-- Simple pure-Lean HTML whitespace minifier (collapses inter-tag whitespace & HTML comments). -/
def minifyHtml (html : String) : String := Id.run do
  let mut out : Array String := #[]
  let mut inScriptOrStyle := false
  for line in html.splitOn "\n" do
    let t := strTrim line
    if t.isEmpty then continue
    if strContainsSubstr t "<script" || strContainsSubstr t "<style" then inScriptOrStyle := true
    if inScriptOrStyle then
      out := out.push line
    else
      out := out.push t
    if strContainsSubstr t "</script" || strContainsSubstr t "</style" then inScriptOrStyle := false
  return "\n".intercalate out.toList

/--
Pure placeholder substitution and fail-closed validation for traditional Emscripten HTML shells:
- Fails closed (`.error`) if `{{{ SCRIPT }}}` is absent.
- Expands `{{{ SCRIPT }}}` and `{{{ EXPORT_NAME }}}`.
- If `{{{ SHELL_CSS }}}` is present, requires `cssOpt = some css` (fails closed on `none`).
- If `{{{ SHELL_LOGO }}}` is present, expands `logoHtmlOpt.getD ""`.
-/
def expandTraditionalHtmlPlaceholders (html scriptTag exportName : String)
    (cssOpt logoHtmlOpt : Option String) : Except String String :=
  if !strContainsSubstr html "{{{ SCRIPT }}}" then
    .error "HTML shell must contain {{{ SCRIPT }}}, see html/shell.html for an example"
  else
    let h1 := html.replace "{{{ SCRIPT }}}" scriptTag
    let h2 := h1.replace "{{{ EXPORT_NAME }}}" exportName
    let h3Res : Except String String :=
      if strContainsSubstr h2 "{{{ SHELL_CSS }}}" then
        match cssOpt with
        | some css => .ok (h2.replace "{{{ SHELL_CSS }}}" css)
        | none => .error "HTML shell CSS asset not found"
      else .ok h2
    h3Res.map fun h3 =>
      if strContainsSubstr h3 "{{{ SHELL_LOGO }}}" then
        h3.replace "{{{ SHELL_LOGO }}}" (logoHtmlOpt.getD "")
      else h3

/--
Generate traditional HTML wrapper page using `--shell-file` or `EMSCRIPTEN_ROOT/html/shell.html`
(mirrors `tools/link.py:generate_traditional_runtime_html`):
1. Runs the shell file through the Emscripten JS preprocessor (`#if` / `#else` / `#endif` / `#include`).
2. Requires `{{{ SCRIPT }}}` to be present (failing closed like upstream `tools/link.py:2525`).
3. Substitutes `{{{ SCRIPT }}}`, `{{{ EXPORT_NAME }}}`, `{{{ SHELL_CSS }}}`, and `{{{ SHELL_LOGO }}}`.
-/
def generateTraditionalHtml (emscriptenRoot : System.FilePath) (s : SettingsManager)
    (shellHtmlOpt : Option String) (jsTarget : System.FilePath) (targetHtml : System.FilePath) : IO Unit := do
  let shellPath := match shellHtmlOpt with
    | some p => System.FilePath.mk p
    | none => emscriptenRoot / "html" / "shell.html"
  if !(← isRegularFile shellPath) then
    throw (IO.userError s!"HTML shell file not found: {shellPath}")
  let srcDir := emscriptenRoot / "src"
  let env ← Js.JsScope.mkRoot
  Js.installStdJsBuiltins env
  let cts ← Js.CompileTimeState.init srcDir s
  Js.hydrateSettingsIntoEnv env s
  Js.installParseTools env cts
  let preHtml ← Js.preprocessFile env srcDir shellPath
  let scriptTag ←
    if s.getBool "SINGLE_FILE" then
      let jsCode ← IO.FS.readFile jsTarget
      removeRecursive jsTarget
      pure s!"<script>\n{jsCode}\n</script>"
    else
      let jsName := pathBasename jsTarget.toString
      let tyAttr := if s.getBool "EXPORT_ES6" then " type=\"module\"" else ""
      pure s!"<script async{tyAttr} src=\"{jsName}\"></script>"
  let cssOpt ← do
    let cssPath := emscriptenRoot / "html" / "shell.css"
    if ← isRegularFile cssPath then some <$> IO.FS.readFile cssPath else pure none
  let logoHtmlOpt ← do
    let logoPath := emscriptenRoot / "media" / "powered_by_logo_shell.png"
    if ← isRegularFile logoPath then
      let logoB64 := Encoding.base64Encode (← IO.FS.readBinFile logoPath)
      pure (some s!"<img id=\"emscripten_logo\" src=\"data:image/png;base64,{logoB64}\">")
    else pure none
  let mut html ← match expandTraditionalHtmlPlaceholders preHtml scriptTag (s.getStr "EXPORT_NAME") cssOpt logoHtmlOpt with
    | .ok h => pure h
    | .error e => throw (IO.userError s!"{e} (shell: '{shellPath}')")
  if s.getBool "MINIFY_HTML" && (s.getInt "OPT_LEVEL" >= 1 || s.getInt "SHRINK_LEVEL" >= 1) then
    html := minifyHtml html
  IO.FS.writeFile targetHtml html

/--
Generate `MINIMAL_RUNTIME` HTML shell using `EMSCRIPTEN_ROOT/html/shell_minimal_runtime.html`
(mirrors `tools/minimal_runtime_shell.py:generate_minimal_runtime_html`).
-/
def generateMinimalRuntimeHtml (emscriptenRoot : System.FilePath) (s : SettingsManager)
    (shellHtmlOpt : Option String) (jsTarget : System.FilePath) (wasmTarget : System.FilePath)
    (targetHtml : System.FilePath) : IO Unit := do
  let shellPath := match shellHtmlOpt with
    | some p => System.FilePath.mk p
    | none => emscriptenRoot / "html" / "shell_minimal_runtime.html"
  if !(← isRegularFile shellPath) then
    throw (IO.userError s!"MINIMAL_RUNTIME HTML shell file not found: {shellPath}")
  let srcDir := emscriptenRoot / "src"
  let env ← Js.JsScope.mkRoot
  Js.installStdJsBuiltins env
  let cts ← Js.CompileTimeState.init srcDir s
  Js.hydrateSettingsIntoEnv env s
  Js.installParseTools env cts
  env.define "TARGET_BASENAME" (.str (unsuffixedBasename targetHtml.toString))
  env.define "TARGET_JS_NAME" (.str (pathBasename jsTarget.toString))
  env.define "TARGET_WASM_NAME" (.str (pathBasename wasmTarget.toString))

  let pre ← Js.preprocessFile env srcDir shellPath
  let mut html ← Js.processMacros env s pre shellPath.toString

  if s.getBool "SINGLE_FILE" then
    let jsCode ← IO.FS.readFile jsTarget
    removeRecursive jsTarget
    html := html.replace "{{{ SCRIPT }}}" s!"<script>\n{jsCode}\n</script>"
  else
    let jsName := pathBasename jsTarget.toString
    html := html.replace "{{{ SCRIPT }}}" s!"<script src=\"{jsName}\"></script>"

  if s.getBool "MINIFY_HTML" && (s.getInt "OPT_LEVEL" >= 1 || s.getInt "SHRINK_LEVEL" >= 1) then
    html := minifyHtml html
  IO.FS.writeFile targetHtml html

end LeanEmscripten
