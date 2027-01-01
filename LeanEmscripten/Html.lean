import LeanEmscripten.Utils
import LeanEmscripten.Encoding.Base64
import LeanEmscripten.Settings
import LeanEmscripten.Js.Eval
import LeanEmscripten.Js.Preprocessor
import LeanEmscripten.Js.ParseTools
import LeanEmscripten.Js.Manipulation
import LeanEmscripten.Js.Spec.Escaping

namespace LeanEmscripten

/-- Raw-text element state for `minifyHtml` (`upstream #27600`):
    `<script>` and `<style>` are tracked independently so `</style` inside `<script>`
    (or `</script` inside `<style>`) never prematurely exits raw-text preservation, and
    blank lines inside `<script>` / `<style>` (e.g. JS template literals) are preserved verbatim. -/
inductive HtmlMinifyState where
  | normal
  | inScript
  | inStyle
  deriving BEq, Repr, Inhabited

/-- Pure per-line state transition for `minifyHtml` (directly proved in `Proofs/Security.lean`). -/
def minifyHtmlStep (st : HtmlMinifyState) (line : String) : HtmlMinifyState × Option String :=
  let t := strTrim line
  let tl := t.toLower
  match st with
  | .inScript =>
    let nextSt := if strContainsSubstr tl "</script" then .normal else .inScript
    (nextSt, some line)
  | .inStyle =>
    let nextSt := if strContainsSubstr tl "</style" then .normal else .inStyle
    (nextSt, some line)
  | .normal =>
    if t.isEmpty then
      (.normal, none)
    else
      let opensScript := strContainsSubstr tl "<script" && !strContainsSubstr tl "</script"
      let opensStyle  := !opensScript && strContainsSubstr tl "<style" && !strContainsSubstr tl "</style"
      let nextSt :=
        if opensScript then .inScript
        else if opensStyle then .inStyle
        else .normal
      (nextSt, some (if opensScript || opensStyle then line else t))

/-- Pure structural line driver for `minifyHtml` (directly proved in `Proofs/Security.lean`). -/
def minifyHtmlLines (st : HtmlMinifyState) : List String → List String
  | [] => []
  | line :: rest =>
    match minifyHtmlStep st line with
    | (st', some kept) => kept :: minifyHtmlLines st' rest
    | (st', none) => minifyHtmlLines st' rest

/-- Simple pure-Lean HTML whitespace minifier (collapses inter-tag whitespace while preserving
    `<script>` and `<style>` bodies verbatim, including blank lines and embedded tag text). -/
def minifyHtml (html : String) : String :=
  "\n".intercalate (minifyHtmlLines .normal (html.splitOn "\n"))

/--
Build an inline `<script>...</script>` tag with verified `</script` escaping (#37)
so user/Wasm JS payloads can never break out of the `<script>` element (XSS).
-/
def mkInlineScriptTag (jsCode : String) : String :=
  s!"<script>\n{Js.Spec.escapeInlineScript jsCode}\n</script>"

/--
Pure single-pass placeholder substitution and fail-closed validation for traditional
Emscripten HTML shells (#37):
- Fails closed (`.error`) if `{{{ SCRIPT }}}` is absent.
- Fails closed (`.error`) if `{{{ SHELL_CSS }}}` is present in the shell template and `cssOpt = none`.
- Expands `{{{ SCRIPT }}}`, `{{{ EXPORT_NAME }}}`, `{{{ SHELL_CSS }}}`, and `{{{ SHELL_LOGO }}}`
  in ONE single pass via `Js.Spec.splicePlaceholdersSinglePass`, so replacement payloads
  (e.g. embedded Wasm/JS under `SINGLE_FILE=1`) are NEVER rescanned or corrupted!
-/
def expandTraditionalHtmlPlaceholders (html scriptTag exportName : String)
    (cssOpt logoHtmlOpt : Option String) : Except String String :=
  if !strContainsSubstr html "{{{ SCRIPT }}}" then
    .error "HTML shell must contain {{{ SCRIPT }}}, see html/shell.html for an example"
  else if strContainsSubstr html "{{{ SHELL_CSS }}}" && cssOpt.isNone then
    .error "HTML shell CSS asset not found"
  else
    let repls : List (String × String) := [
      ("{{{ SCRIPT }}}", scriptTag),
      ("{{{ EXPORT_NAME }}}", exportName),
      ("{{{ SHELL_CSS }}}", cssOpt.getD ""),
      ("{{{ SHELL_LOGO }}}", logoHtmlOpt.getD "")
    ]
    .ok (Js.Spec.splicePlaceholdersSinglePass html repls)

/--
Pure `MINIMAL_RUNTIME` HTML shell expander (#45):
Supports upstream `shell_minimal_runtime.html` (`{{{ EXPORT_NAME }}}`,
`{{{ DOWNLOAD_JS_AND_WASM_FILES }}}`, `{{{ JS_CONTENTS_IN_SINGLE_FILE_BUILD }}}`)
as well as custom `--shell-file` templates containing `{{{ SCRIPT }}}`, using
single-pass splicing and `escapeInlineScript` under `SINGLE_FILE=1`.
Returns `(renderedHtml, inlinedJs)` so callers ONLY remove `jsTarget` when JS was
actually inlined into the HTML!
-/
def expandMinimalRuntimeHtml (shellHtml exportName jsName wasmName : String)
    (singleFile exportEs6 : Bool) (jsCodeOpt : Option String) : Except String (String × Bool) :=
  let hasDownload := strContainsSubstr shellHtml "{{{ DOWNLOAD_JS_AND_WASM_FILES }}}"
  let hasSingleSlot := strContainsSubstr shellHtml "{{{ JS_CONTENTS_IN_SINGLE_FILE_BUILD }}}"
  let hasScriptSlot := strContainsSubstr shellHtml "{{{ SCRIPT }}}"
  if !hasDownload && !hasSingleSlot && !hasScriptSlot then
    .error "MINIMAL_RUNTIME HTML shell must contain {{{ DOWNLOAD_JS_AND_WASM_FILES }}} or {{{ SCRIPT }}}"
  else if singleFile then
    match jsCodeOpt with
    | none => .error "SINGLE_FILE=1 requires JS payload to inline"
    | some jsCode =>
      let safeJs := Js.Spec.escapeInlineScript jsCode
      let inlineBlock := s!"<script>\n{safeJs}\n</script>"
      let downloadJs :=
        if hasSingleSlot then
          -- Inlined JS code will execute right below in {{{ JS_CONTENTS_IN_SINGLE_FILE_BUILD }}}
          ""
        else
          safeJs
      let repls : List (String × String) := [
        ("{{{ EXPORT_NAME }}}", exportName),
        ("{{{ DOWNLOAD_JS_AND_WASM_FILES }}}", downloadJs),
        ("{{{ JS_CONTENTS_IN_SINGLE_FILE_BUILD }}}", safeJs),
        ("{{{ SCRIPT }}}", inlineBlock)
      ]
      .ok (Js.Spec.splicePlaceholdersSinglePass shellHtml repls, true)
  else
    let tyAttr := if exportEs6 then " type=\"module\"" else ""
    let downloadJs :=
      s!"  var s = document.createElement('script');\n" ++
      (if exportEs6 then "  s.type = 'module';\n" else "") ++
      s!"  s.src = '{Js.Spec.escapeJsSingleQuote jsName}';\n" ++
      s!"  if (typeof {exportName} === 'object') {exportName}.wasmBinaryFile = '{Js.Spec.escapeJsSingleQuote wasmName}';\n" ++
      s!"  document.body.appendChild(s);"
    let scriptTag := s!"<script async{tyAttr} src=\"{Js.Spec.escapeHtml jsName}\"></script>"
    let repls : List (String × String) := [
      ("{{{ EXPORT_NAME }}}", exportName),
      ("{{{ DOWNLOAD_JS_AND_WASM_FILES }}}", downloadJs),
      ("{{{ JS_CONTENTS_IN_SINGLE_FILE_BUILD }}}", ""),
      ("{{{ SCRIPT }}}", scriptTag)
    ]
    .ok (Js.Spec.splicePlaceholdersSinglePass shellHtml repls, false)

/--
Generate traditional HTML wrapper page using `--shell-file` or `EMSCRIPTEN_ROOT/html/shell.html`
(mirrors `tools/link.py:generate_traditional_runtime_html`):
1. Runs the shell file through the Emscripten JS preprocessor (`#if` / `#else` / `#endif` / `#include`).
2. Requires `{{{ SCRIPT }}}` to be present (failing closed like upstream `tools/link.py:2525`).
3. Substitutes `{{{ SCRIPT }}}`, `{{{ EXPORT_NAME }}}`, `{{{ SHELL_CSS }}}`, and `{{{ SHELL_LOGO }}}`
   in a single pass with `escapeInlineScript` protection under `SINGLE_FILE=1` (#37).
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
  let singleFile := s.getBool "SINGLE_FILE"
  let scriptTag ←
    if singleFile then
      let jsCode ← IO.FS.readFile jsTarget
      pure (mkInlineScriptTag jsCode)
    else
      let jsName := pathBasename jsTarget.toString
      let tyAttr := if s.getBool "EXPORT_ES6" then " type=\"module\"" else ""
      pure s!"<script async{tyAttr} src=\"{Js.Spec.escapeHtml jsName}\"></script>"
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
  if singleFile then
    removeRecursive jsTarget

/--
Generate `MINIMAL_RUNTIME` HTML shell using `EMSCRIPTEN_ROOT/html/shell_minimal_runtime.html`
(mirrors `tools/minimal_runtime_shell.py:generate_minimal_runtime_html`, fixes #45).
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
  let singleFile := s.getBool "SINGLE_FILE"
  let jsCodeOpt ← if singleFile then some <$> IO.FS.readFile jsTarget else pure none
  let (rendered, inlined) ←
    match expandMinimalRuntimeHtml pre (s.getStr "EXPORT_NAME")
            (pathBasename jsTarget.toString) (pathBasename wasmTarget.toString)
            singleFile (s.getBool "EXPORT_ES6") jsCodeOpt with
    | .ok pair => pure pair
    | .error e => throw (IO.userError s!"{e} (shell: '{shellPath}')")
  let mut html := rendered
  if s.getBool "MINIFY_HTML" && (s.getInt "OPT_LEVEL" >= 1 || s.getInt "SHRINK_LEVEL" >= 1) then
    html := minifyHtml html
  IO.FS.writeFile targetHtml html
  if singleFile && inlined then
    removeRecursive jsTarget

end LeanEmscripten
