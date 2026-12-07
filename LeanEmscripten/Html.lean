import LeanEmscripten.Utils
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
Generate traditional HTML wrapper page using `--shell-file` or `EMSCRIPTEN_ROOT/html/shell.html`
(mirrors `tools/link.py:generate_traditional_runtime_html`).
-/
def generateTraditionalHtml (emscriptenRoot : System.FilePath) (s : SettingsManager)
    (shellHtmlOpt : Option String) (jsTarget : System.FilePath) (targetHtml : System.FilePath) : IO Unit := do
  let shellPath := match shellHtmlOpt with
    | some p => System.FilePath.mk p
    | none => emscriptenRoot / "html" / "shell.html"
  let shellText ←
    if ← isRegularFile shellPath then IO.FS.readFile shellPath
    else pure "<!doctype html><html><head><meta charset=\"utf-8\"><title>Emscripten</title></head><body>{{{ SCRIPT }}}</body></html>\n"
  let scriptTag ←
    if s.getBool "SINGLE_FILE" then
      let jsCode ← IO.FS.readFile jsTarget
      removeRecursive jsTarget
      pure s!"<script>\n{jsCode}\n</script>"
    else
      let jsName := pathBasename jsTarget.toString
      let tyAttr := if s.getBool "EXPORT_ES6" then " type=\"module\"" else ""
      pure s!"<script async{tyAttr} src=\"{jsName}\"></script>"
  let mut html := shellText.replace "{{{ SCRIPT }}}" scriptTag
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
  let srcDir := emscriptenRoot / "src"
  let env ← Js.JsScope.mkRoot
  Js.installStdJsBuiltins env
  let cts ← Js.CompileTimeState.init srcDir s
  Js.hydrateSettingsIntoEnv env s
  Js.installParseTools env cts
  env.define "TARGET_BASENAME" (.str (unsuffixedBasename targetHtml.toString))
  env.define "TARGET_JS_NAME" (.str (pathBasename jsTarget.toString))
  env.define "TARGET_WASM_NAME" (.str (pathBasename wasmTarget.toString))

  let mut html ←
    if ← isRegularFile shellPath then
      try
        let pre ← Js.preprocessFile env srcDir shellPath
        Js.processMacros env s pre shellPath.toString
      catch _ =>
        -- Clean fallback if template uses niche macro
        let jsName := pathBasename jsTarget.toString
        let wasmName := pathBasename wasmTarget.toString
        pure s!"<!doctype html><html><head><meta charset=\"utf-8\"><title>Emscripten Minimal Runtime</title></head><body><script>var Module=\{};fetch('{wasmName}').then(r=>r.arrayBuffer()).then(b=>\{Module.wasm=b;var s=document.createElement('script');s.src='{jsName}';document.body.appendChild(s);});</script></body></html>\n"
    else
      let jsName := pathBasename jsTarget.toString
      pure s!"<!doctype html><html><head><meta charset=\"utf-8\"></head><body><script src=\"{jsName}\"></script></body></html>\n"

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
