import Std.Data.HashMap
import Std.Data.HashSet
import Lean.Data.Json
import LeanEmscripten.Utils
import LeanEmscripten.Encoding.Hash
import LeanEmscripten.Encoding.Lz4
import LeanEmscripten.ResponseFile
import LeanEmscripten.Config
import LeanEmscripten.Process
import LeanEmscripten.Js.Manipulation

namespace LeanEmscripten.Tools

/-- Single file entry collected for preloading or embedding. -/
structure PackagedFile where
  srcPath  : System.FilePath
  dstPath  : String   -- virtual POSIX path (e.g. "/foo/bar.txt")
  mode     : String   -- "preload" or "embed"
  dataStart : Nat := 0
  dataEnd   : Nat := 0
  size      : Nat := 0
  deriving Repr, Inhabited

/-- Options for `file_packager` (exact port of `tools/file_packager.py`). -/
structure FilePackagerOptions where
  dataTarget        : String := ""
  preloadSpecs      : Array String := #[]
  embedSpecs        : Array String := #[]
  excludes          : Array String := #[]
  jsOutput          : Option String := none
  objOutput         : Option String := none
  depFile           : Option String := none
  exportName        : String := "Module"
  usePreloadCache   : Bool := false
  usePreloadPlugins : Bool := false
  indexedDbName     : String := "/emscripten_filesystem"
  lz4               : Bool := false
  exportEs6         : Bool := false
  noNode            : Bool := false
  noForce           : Bool := false
  separateMetadata  : Bool := false
  wasm64            : Bool := false
  fromEmcc          : Bool := false
  caseInsensitive   : Bool := false
  deriving Repr, Inhabited

/-- Simple wildcard matcher supporting `*` and `?` for `--exclude` (total, proved terminating). -/
private def globMatch (pat text : String) : Bool :=
  let ps := pat.toList.toArray
  let ts := text.toList.toArray
  let rec go (pi ti : Nat) : Bool :=
    if hp : pi < ps.size then
      if ps[pi] == '*' then
        if go (pi + 1) ti then true
        else if ht : ti < ts.size then go pi (ti + 1) else false
      else if ht : ti < ts.size then
        if ps[pi] == '?' || ps[pi] == ts[ti] then go (pi + 1) (ti + 1) else false
      else false
    else ti >= ts.size
  termination_by (ps.size - pi) + (ts.size - ti)
  go 0 0

private def isExcluded (path : String) (excludes : Array String) : Bool := Id.run do
  let base := pathBasename path
  let mut excluded := false
  for raw in excludes do
    if raw.startsWith "!" then
      let pat := strDrop raw 1
      if globMatch pat path || globMatch pat base then excluded := false
    else
      if globMatch raw path || globMatch raw base then excluded := true
  return excluded

/-- Normalize a virtual destination path (`#43`): strip leading `./`, strip trailing `/`
    (preserving root `"/"`), collapse duplicate `/`, and ensure a leading `"/"`.
    Directly proved in `Proofs/JsCoreAndTools.lean`. -/
def normalizeVirtualDstPath (dStr : String) : String :=
  let segs := (dStr.splitOn "/").filter (fun s => !s.isEmpty && s != ".")
  if segs.isEmpty then "/"
  else "/" ++ "/".intercalate segs

/-- Canonical collision key for a normalized virtual destination path (`upstream #26327`).
    When `caseInsensitive = true` (`-sCASE_INSENSITIVE_FS=1` / `--case-insensitive`),
    folds case via `String.toLower`. -/
def virtualPathCollisionKey (caseInsensitive : Bool) (dst : String) : String :=
  let norm := normalizeVirtualDstPath dst
  if caseInsensitive then norm.toLower else norm

/-- Strict ancestor directory keys of a virtual file path (excluding `"/"`).
    For `"/a/b/c.txt"` returns `["/a", "/a/b"]` (case-folded when `caseInsensitive = true`). -/
def virtualParentDirKeys (caseInsensitive : Bool) (dst : String) : List String :=
  let norm := normalizeVirtualDstPath dst
  let segs := (norm.splitOn "/").filter (!·.isEmpty)
  let rec go (prefixStr : String) : List String → List String
    | [] | [_] => []
    | seg :: rest =>
      let next := prefixStr ++ "/" ++ seg
      (if caseInsensitive then next.toLower else next) :: go next rest
  go "" segs

/-- Total O(N) structural accumulator for `validatePackagedFileCollisions`, directly proved
    in `Proofs/JsCoreAndTools.lean` to guarantee pairwise-distinct canonical file keys and
    absence of file-vs-parent-directory path collisions. -/
def validatePackagedFileCollisionsAux (caseInsensitive : Bool)
    (seenFiles seenDirs : Std.HashMap String PackagedFile) :
    List PackagedFile → Except String Unit
  | [] => .ok ()
  | f :: rest =>
    let key := virtualPathCollisionKey caseInsensitive f.dstPath
    match seenFiles.get? key with
    | some prev =>
      let modeHint :=
        if caseInsensitive && normalizeVirtualDstPath prev.dstPath != normalizeVirtualDstPath f.dstPath then
          " (case-insensitive collision under CASE_INSENSITIVE_FS)"
        else ""
      .error s!"file_packager: virtual path collision{modeHint}: '{prev.srcPath}' ('{prev.dstPath}') and '{f.srcPath}' ('{f.dstPath}')"
    | none =>
      match seenDirs.get? key with
      | some child =>
        .error s!"file_packager: virtual file path '{f.dstPath}' ('{f.srcPath}') collides with parent directory of '{child.dstPath}' ('{child.srcPath}')"
      | none =>
        let parentKeys := virtualParentDirKeys caseInsensitive f.dstPath
        match parentKeys.find? (fun pk => seenFiles.contains pk) with
        | some pk =>
          let prevDesc := match seenFiles.get? pk with
            | some prev => s!"'{prev.dstPath}' ('{prev.srcPath}')"
            | none => s!"'{pk}'"
          .error s!"file_packager: parent directory of '{f.dstPath}' ('{f.srcPath}') collides with virtual file {prevDesc}"
        | none =>
          let seenFiles' := seenFiles.insert key f
          let seenDirs' := parentKeys.foldl (fun m pk => if m.contains pk then m else m.insert pk f) seenDirs
          validatePackagedFileCollisionsAux caseInsensitive seenFiles' seenDirs' rest

/-- Reject duplicate virtual file paths (always for exact duplicates; case-insensitively
    when `caseInsensitive = true`) and file-vs-parent-directory collisions at build time
    instead of silently packing colliding entries that fail with `EEXIST` at runtime. -/
def validatePackagedFileCollisions (caseInsensitive : Bool) (files : Array PackagedFile) :
    Except String Unit :=
  validatePackagedFileCollisionsAux caseInsensitive {} {} files.toList

/-- Parse `src@dst` (handling `@@` literal `@` escaping) with normalized virtual destination (`#43`). -/
def parseSrcDstSpec (spec : String) : String × String := Id.run do
  let cs := spec.toList.toArray
  let mut src : Array Char := #[]
  let mut dst : Array Char := #[]
  let mut inDst := false
  let mut i := 0
  while i < cs.size do
    let ch := cs.getD i '\x00'
    if ch == '@' then
      if i + 1 < cs.size && cs.getD (i + 1) '\x00' == '@' then
        if inDst then dst := dst.push '@' else src := src.push '@'
        i := i + 2
      else if !inDst then
        inDst := true
        i := i + 1
      else
        dst := dst.push '@'
        i := i + 1
    else
      if inDst then dst := dst.push ch else src := src.push ch
      i := i + 1
  let sStr := String.ofList src.toList
  let dStr := if inDst then String.ofList dst.toList else sStr
  return (sStr, normalizeVirtualDstPath dStr)

/-- Recursively collect files from a source path (file or directory, total fuel-bounded). -/
private def collectSpecFilesAux (fuel : Nat) (src : System.FilePath) (dst : String) (mode : String)
    (excludes : Array String) : IO (Array PackagedFile) := do
  match fuel with
  | 0 => throw (IO.userError s!"file_packager: directory nesting limit exceeded at '{src}'")
  | fuel + 1 =>
    if isExcluded src.toString excludes then return #[]
    if ← isRegularFile src then
      let md ← src.metadata
      return #[{ srcPath := src, dstPath := normalizeVirtualDstPath dst, mode := mode, size := md.byteSize.toNat }]
    if ← src.pathExists then
      let entries ← src.readDir
      let sorted := entries.qsort fun a b => a.fileName < b.fileName
      let normParent := normalizeVirtualDstPath dst
      let mut out : Array PackagedFile := #[]
      for e in sorted do
        let childDst := if normParent == "/" then "/" ++ e.fileName else normParent ++ "/" ++ e.fileName
        let sub ← collectSpecFilesAux fuel e.path childDst mode excludes
        out := out ++ sub
      return out
    throw (IO.userError s!"file_packager: file or directory not found: '{src}'")

private def collectSpecFiles (src : System.FilePath) (dst : String) (mode : String)
    (excludes : Array String) : IO (Array PackagedFile) :=
  collectSpecFilesAux 128 src dst mode excludes

/-- Collect unique parent directories for a list of virtual file paths, sorted shallowest first. -/
private def collectVirtualDirs (files : Array PackagedFile) : Array (String × String) := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out : Array (String × String) := #[]
  for f in files do
    let parts := (f.dstPath.splitOn "/").filter (!·.isEmpty)
    let mut cur := ""
    for i in [:parts.length - 1] do
      let seg := parts[i]!
      let parent := if cur.isEmpty then "/" else cur
      let full := cur ++ "/" ++ seg
      if !seen.contains full then
        seen := seen.insert full
        out := out.push (parent, seg)
      cur := full
  return out

/-- Escape a virtual filename for C string literal in embedded `.s`/`.c` glue. -/
private def cEscapeStr (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n"

/-- Parse `file_packager` CLI arguments (with `@response_file` expansion). -/
def parseFilePackagerArgs (rawArgs : Array String) : IO FilePackagerOptions := do
  let args ← expandResponseFiles rawArgs
  let mut opts : FilePackagerOptions := {}
  let mut i : Nat := 0
  let mut mode : String := ""
  while i < args.size do
    let a := args[i]!
    if a == "--preload" then
      mode := "preload"; i := i + 1
    else if a == "--embed" then
      mode := "embed"; i := i + 1
    else if a == "--exclude" then
      mode := "exclude"; i := i + 1
    else if a.startsWith "--js-output=" then
      opts := { opts with jsOutput := some (strDrop a 12) }; mode := ""; i := i + 1
    else if a.startsWith "--obj-output=" then
      opts := { opts with objOutput := some (strDrop a 13) }; mode := ""; i := i + 1
    else if a.startsWith "--depfile=" then
      opts := { opts with depFile := some (strDrop a 10) }; mode := ""; i := i + 1
    else if a.startsWith "--export-name=" then
      opts := { opts with exportName := strDrop a 14 }; mode := ""; i := i + 1
    else if a.startsWith "--indexeddb-name=" then
      opts := { opts with indexedDbName := strDrop a 17 }; mode := ""; i := i + 1
    else if a == "--use-preload-cache" then
      opts := { opts with usePreloadCache := true }; mode := ""; i := i + 1
    else if a == "--use-preload-plugins" then
      opts := { opts with usePreloadPlugins := true }; mode := ""; i := i + 1
    else if a == "--lz4" then
      opts := { opts with lz4 := true }; mode := ""; i := i + 1
    else if a == "--export-es6" then
      opts := { opts with exportEs6 := true }; mode := ""; i := i + 1
    else if a == "--no-node" then
      opts := { opts with noNode := true }; mode := ""; i := i + 1
    else if a == "--no-force" then
      opts := { opts with noForce := true }; mode := ""; i := i + 1
    else if a == "--separate-metadata" then
      opts := { opts with separateMetadata := true }; mode := ""; i := i + 1
    else if a == "--wasm64" then
      opts := { opts with wasm64 := true }; mode := ""; i := i + 1
    else if a == "--from-emcc" then
      opts := { opts with fromEmcc := true }; mode := ""; i := i + 1
    else if a == "--case-insensitive" then
      opts := { opts with caseInsensitive := true }; mode := ""; i := i + 1
    else if a.startsWith "-" then
      mode := ""; i := i + 1
    else
      if mode == "preload" then
        opts := { opts with preloadSpecs := opts.preloadSpecs.push a }
      else if mode == "embed" then
        opts := { opts with embedSpecs := opts.embedSpecs.push a }
      else if mode == "exclude" then
        opts := { opts with excludes := opts.excludes.push a }
      else if opts.dataTarget.isEmpty then
        opts := { opts with dataTarget := a }
      i := i + 1
  return opts

/--
Execute `file_packager` in Pure Lean 4 (zero Python, zero Node.js!).
Returns the generated JS loader string (also writes `--js-output`, `--obj-output`, `.data`, `.metadata`, `--depfile`).
-/
def runFilePackager (cfg : Config) (opts : FilePackagerOptions) : IO String := do
  let mut allFiles : Array PackagedFile := #[]
  for sp in opts.preloadSpecs do
    let (src, dst) := parseSrcDstSpec sp
    let collected ← collectSpecFiles (System.FilePath.mk src) dst "preload" opts.excludes
    allFiles := allFiles ++ collected
  for sp in opts.embedSpecs do
    let (src, dst) := parseSrcDstSpec sp
    let collected ← collectSpecFiles (System.FilePath.mk src) dst "embed" opts.excludes
    allFiles := allFiles ++ collected

  -- Fail closed on exact, case-insensitive (CASE_INSENSITIVE_FS), or file-vs-directory virtual path collisions (#26327)
  if let .error err := validatePackagedFileCollisions opts.caseInsensitive allFiles then
    throw (IO.userError err)

  let preloadFiles := allFiles.filter fun f => f.mode == "preload"
  let embedFiles := allFiles.filter fun f => f.mode == "embed"

  -- Emit optional Make depfile
  if let some df := opts.depFile then
    let target := opts.jsOutput.getD opts.dataTarget
    let deps := " ".intercalate (allFiles.map fun f => f.srcPath.toString).toList
    IO.FS.writeFile df s!"{target}: {deps}\n"

  -- 1. Handle `--embed` files via either `--obj-output` (LLVM .s `.incbin`) OR inline JS byte arrays
  let mut embedJsLines : Array String := #[]
  if !embedFiles.isEmpty then
    let dirs := collectVirtualDirs embedFiles
    if let some objOut := opts.objOutput then
      -- Generate C + assembly object embedding raw bytes into Wasm binary via LLVM clang!
      let tmpDir ← IO.FS.createTempDir
      try
        let cSrc := tmpDir / "embed_files.c"
        let mut cCode := "#include <emscripten.h>\n"
        for idx in [:embedFiles.size] do
          let f := embedFiles[idx]!
          let raw ← IO.FS.readBinFile f.srcPath
          cCode := cCode ++ s!"static const unsigned char _em_embed_data_{idx}[] = \{"
          let mut byteStrs : Array String := Array.mkEmpty raw.size
          for b in raw.data do byteStrs := byteStrs.push (toString b.toNat)
          cCode := cCode ++ ",".intercalate byteStrs.toList ++ (if raw.isEmpty then "0" else "") ++ "};\n"
        cCode := cCode ++ "EM_JS(void, __em_embed_create_file, (const char* parent, const char* name, const unsigned char* ptr, int len), {\n"
        if opts.wasm64 then
          cCode := cCode ++ "  var p = Number(ptr);\n"
          cCode := cCode ++ "  FS.createPath('/', UTF8ToString(Number(parent)), true, true);\n"
          cCode := cCode ++ "  FS.createDataFile(UTF8ToString(Number(parent)), UTF8ToString(Number(name)), HEAPU8.subarray(p, p + len), true, true, true);\n"
        else
          cCode := cCode ++ "  FS.createPath('/', UTF8ToString(parent), true, true);\n"
          cCode := cCode ++ "  FS.createDataFile(UTF8ToString(parent), UTF8ToString(name), HEAPU8.subarray(ptr, ptr + len), true, true, true);\n"
        cCode := cCode ++ "});\n"
        cCode := cCode ++ "__attribute__((constructor(49))) static void __em_init_embedded_files(void) {\n"
        for idx in [:embedFiles.size] do
          let f := embedFiles[idx]!
          let parent := pathDirname f.dstPath
          let base := pathBasename f.dstPath
          cCode := cCode ++ s!"  __em_embed_create_file(\"{cEscapeStr parent}\", \"{cEscapeStr base}\", _em_embed_data_{idx}, {f.size});\n"
        cCode := cCode ++ "}\n"
        IO.FS.writeFile cSrc cCode
        let triple := if opts.wasm64 then "wasm64-unknown-emscripten" else "wasm32-unknown-emscripten"
        let sysroot := cfg.cacheDir / "sysroot"
        checkCall cfg (cfg.clangTool false) #[
          "-target", triple, "--sysroot=" ++ sysroot.toString,
          "-O2", "-c", cSrc.toString, "-o", objOut
        ]
      finally
        removeRecursive tmpDir
    else
      for (parent, seg) in dirs do
        embedJsLines := embedJsLines.push s!"  FS.createPath('{Js.escapeForJsString parent}', '{Js.escapeForJsString seg}', true, true);"
      for f in embedFiles do
        let raw ← IO.FS.readBinFile f.srcPath
        let bytes := ",".intercalate (raw.data.map fun b => toString b.toNat).toList
        let parent := pathDirname f.dstPath
        let base := pathBasename f.dstPath
        embedJsLines := embedJsLines.push s!"  FS.createDataFile('{Js.escapeForJsString parent}', '{Js.escapeForJsString base}', [{bytes}], true, true, true);"

  -- 2. Handle `--preload` files: pack contiguous `.data` file (or MiniLZ4 compressed chunks!)
  let mut jsCode := ""
  if !preloadFiles.isEmpty || !embedJsLines.isEmpty then
    let mut dataBuf := ByteArray.empty
    let mut positioned : Array PackagedFile := #[]
    for f in preloadFiles do
      let raw ← IO.FS.readBinFile f.srcPath
      let startOff := dataBuf.size
      dataBuf := dataBuf ++ raw
      let endOff := dataBuf.size
      positioned := positioned.push { f with dataStart := startOff, dataEnd := endOff, size := raw.size }

    let (finalData, lz4MetaJson) ←
      if opts.lz4 && !preloadFiles.isEmpty then
        let pkg := Encoding.lz4CompressPackage dataBuf
        let metaObj := Lean.Json.mkObj [
          ("compressedSize", Lean.toJson pkg.data.size),
          ("uncompressedSize", Lean.toJson dataBuf.size),
          ("chunkSize", Lean.toJson Encoding.lz4ChunkSize),
          ("offsets", Lean.toJson (pkg.offsets.map Lean.toJson)),
          ("sizes", Lean.toJson (pkg.sizes.map Lean.toJson)),
          ("successes", Lean.toJson (pkg.successes.map Lean.toJson))
        ]
        pure (pkg.data, some metaObj)
      else
        pure (dataBuf, none)

    let pkgUuid := Encoding.sha256Hex finalData
    let dataFileName := if opts.dataTarget.isEmpty then "data.data" else pathBasename opts.dataTarget
    if !opts.dataTarget.isEmpty && !preloadFiles.isEmpty then
      if let some par := (System.FilePath.mk opts.dataTarget).parent then
        if !par.toString.isEmpty then safeEnsureDirs par
      IO.FS.writeBinFile opts.dataTarget finalData

    let filesJsonArr : Array Lean.Json := positioned.map fun f =>
      Lean.Json.mkObj [
        ("filename", .str f.dstPath),
        ("start", Lean.toJson f.dataStart),
        ("end", Lean.toJson f.dataEnd)
      ]
    let metadataJson := Lean.Json.mkObj ([
      ("files", .arr filesJsonArr),
      ("remote_package_size", Lean.toJson finalData.size),
      ("package_uuid", .str pkgUuid)
    ] ++ (match lz4MetaJson with | some lm => [("lz4", lm)] | none => []))

    if opts.separateMetadata && !opts.dataTarget.isEmpty then
      IO.FS.writeFile (opts.dataTarget ++ ".metadata") metadataJson.pretty

    let dirs := collectVirtualDirs positioned
    let dirLines := dirs.map fun (p, seg) =>
      s!"      FS.createPath('{Js.escapeForJsString p}', '{Js.escapeForJsString seg}', true, true);"

    let modExpr := opts.exportName
    let mut sb := ""
    sb := sb ++ s!"var {modExpr} = typeof {modExpr} != 'undefined' ? {modExpr} : \{};\n"
    sb := sb ++ s!"if (!{modExpr}.expectedDataFileDownloads) \{ {modExpr}.expectedDataFileDownloads = 0; }\n"
    if !preloadFiles.isEmpty then
      sb := sb ++ s!"{modExpr}.expectedDataFileDownloads++;\n"
    sb := sb ++ "(() => {\n"
    sb := sb ++ "  var isPthread = typeof ENVIRONMENT_IS_PTHREAD != 'undefined' && ENVIRONMENT_IS_PTHREAD;\n"
    sb := sb ++ "  var isWasmWorker = typeof ENVIRONMENT_IS_WASM_WORKER != 'undefined' && ENVIRONMENT_IS_WASM_WORKER;\n"
    sb := sb ++ "  if (isPthread || isWasmWorker) return;\n"
    sb := sb ++ "  function loadPackage(metadata) {\n"
    sb := sb ++ s!"    var PACKAGE_NAME = '{Js.escapeForJsString opts.dataTarget}';\n"
    sb := sb ++ s!"    var REMOTE_PACKAGE_BASE = '{Js.escapeForJsString dataFileName}';\n"
    sb := sb ++ s!"    var REMOTE_PACKAGE_NAME = {modExpr}['locateFile'] ? {modExpr}['locateFile'](REMOTE_PACKAGE_BASE, '') : REMOTE_PACKAGE_BASE;\n"
    sb := sb ++ "    var REMOTE_PACKAGE_SIZE = metadata['remote_package_size'];\n"
    sb := sb ++ "    function fetchRemotePackage(packageName, packageSize, callback, errback) {\n"
    if !opts.noNode then
      sb := sb ++ "      if (typeof process == 'object' && typeof process.versions == 'object' && typeof process.versions.node == 'string') {\n"
      if opts.exportEs6 then
        sb := sb ++ "        Promise.all([import('node:fs'), import('node:path'), import('node:url')]).then(([fs, path, url]) => {\n"
        sb := sb ++ "          var baseDir = path.dirname(url.fileURLToPath(import.meta.url));\n"
        sb := sb ++ "          var filePath = path.isAbsolute(packageName) ? packageName : path.join(baseDir, packageName);\n"
        sb := sb ++ "          fs.readFile(filePath, (err, contents) => {\n"
        sb := sb ++ "            if (err) { errback(err); return; }\n"
        sb := sb ++ "            callback(contents.buffer.slice(contents.byteOffset, contents.byteOffset + contents.byteLength));\n"
        sb := sb ++ "          });\n"
        sb := sb ++ "        }, errback);\n"
      else
        sb := sb ++ "        var fs = require('node:fs');\n"
        sb := sb ++ "        var path = require('node:path');\n"
        sb := sb ++ "        var filePath = path.isAbsolute(packageName) ? packageName : path.join(__dirname, packageName);\n"
        sb := sb ++ "        fs.readFile(filePath, (err, contents) => {\n"
        sb := sb ++ "          if (err) { errback(err); return; }\n"
        sb := sb ++ "          callback(contents.buffer.slice(contents.byteOffset, contents.byteOffset + contents.byteLength));\n"
        sb := sb ++ "        });\n"
      sb := sb ++ "        return;\n"
      sb := sb ++ "      }\n"
    sb := sb ++ "      fetch(packageName).then(r => {\n"
    sb := sb ++ "        if (!r.ok) throw new Error('Network error fetching ' + packageName + ': ' + r.status);\n"
    sb := sb ++ "        return r.arrayBuffer();\n"
    sb := sb ++ "      }).then(callback, errback);\n"
    sb := sb ++ "    }\n"
    sb := sb ++ "    function decompressLz4Package(comp, lz4Meta) {\n"
    sb := sb ++ "      var out = new Uint8Array(lz4Meta['uncompressedSize']);\n"
    sb := sb ++ "      var offsets = lz4Meta['offsets'];\n"
    sb := sb ++ "      var sizes = lz4Meta['sizes'];\n"
    sb := sb ++ "      var successes = lz4Meta['successes'];\n"
    sb := sb ++ "      var chunkSize = lz4Meta['chunkSize'];\n"
    sb := sb ++ "      for (var c = 0; c < offsets.length; ++c) {\n"
    sb := sb ++ "        var dstStart = c * chunkSize;\n"
    sb := sb ++ "        var srcStart = offsets[c];\n"
    sb := sb ++ "        var srcEnd = srcStart + sizes[c];\n"
    sb := sb ++ "        if (!successes[c]) {\n"
    sb := sb ++ "          out.set(comp.subarray(srcStart, srcEnd), dstStart);\n"
    sb := sb ++ "        } else {\n"
    sb := sb ++ "          var ip = srcStart, op = dstStart;\n"
    sb := sb ++ "          while (ip < srcEnd) {\n"
    sb := sb ++ "            var token = comp[ip++];\n"
    sb := sb ++ "            var litLen = token >>> 4;\n"
    sb := sb ++ "            if (litLen === 15) { var b; do { b = comp[ip++]; litLen += b; } while (b === 255); }\n"
    sb := sb ++ "            for (var k = 0; k < litLen; ++k) out[op++] = comp[ip++];\n"
    sb := sb ++ "            if (ip >= srcEnd) break;\n"
    sb := sb ++ "            var off = comp[ip++] | (comp[ip++] << 8);\n"
    sb := sb ++ "            var mLen = (token & 15) + 4;\n"
    sb := sb ++ "            if ((token & 15) === 15) { var b2; do { b2 = comp[ip++]; mLen += b2; } while (b2 === 255); }\n"
    sb := sb ++ "            var mp = op - off;\n"
    sb := sb ++ "            for (var k = 0; k < mLen; ++k) out[op++] = out[mp++];\n"
    sb := sb ++ "          }\n"
    sb := sb ++ "        }\n"
    sb := sb ++ "      }\n"
    sb := sb ++ "      return out;\n"
    sb := sb ++ "    }\n"
    sb := sb ++ "    var addDep = (typeof addRunDependency == 'function') ? addRunDependency : (id => { if (" ++ modExpr ++ "['addRunDependency']) " ++ modExpr ++ "['addRunDependency'](id); });\n"
    sb := sb ++ "    var remDep = (typeof removeRunDependency == 'function') ? removeRunDependency : (id => { if (" ++ modExpr ++ "['removeRunDependency']) " ++ modExpr ++ "['removeRunDependency'](id); });\n"
    sb := sb ++ "    function processPackageData(arrayBuffer) {\n"
    sb := sb ++ "      var byteArray = new Uint8Array(arrayBuffer);\n"
    if opts.lz4 then
      sb := sb ++ s!"      if (typeof {modExpr}['LZ4'] === 'object' && typeof {modExpr}['LZ4'].loadPackage === 'function') \{\n"
      sb := sb ++ s!"        {modExpr}['LZ4'].loadPackage(\{ 'metadata': metadata, 'compressedData': byteArray });\n"
      sb := sb ++ "        remDep('datafile_' + PACKAGE_NAME);\n"
      sb := sb ++ "        return;\n"
      sb := sb ++ "      }\n"
      sb := sb ++ "      if (metadata['lz4']) byteArray = decompressLz4Package(byteArray, metadata['lz4']);\n"
    for dl in dirLines do sb := sb ++ dl ++ "\n"
    sb := sb ++ "      var files = metadata['files'];\n"
    sb := sb ++ "      for (var i = 0; i < files.length; ++i) {\n"
    sb := sb ++ "        var f = files[i];\n"
    sb := sb ++ "        var parts = f['filename'].split('/');\n"
    sb := sb ++ "        var name = parts.pop();\n"
    sb := sb ++ "        var parent = parts.join('/') || '/';\n"
    sb := sb ++ "        FS.createDataFile(parent, name, byteArray.subarray(f['start'], f['end']), true, true, true);\n"
    sb := sb ++ "      }\n"
    sb := sb ++ "      remDep('datafile_' + PACKAGE_NAME);\n"
    sb := sb ++ "    }\n"
    sb := sb ++ "    addDep('datafile_' + PACKAGE_NAME);\n"
    sb := sb ++ "    fetchRemotePackage(REMOTE_PACKAGE_NAME, REMOTE_PACKAGE_SIZE, (buf) => {\n"
    sb := sb ++ "      processPackageData(buf);\n"
    sb := sb ++ "    }, (err) => { throw err; });\n"
    sb := sb ++ "  }\n"
    if !embedJsLines.isEmpty then
      sb := sb ++ s!"  if (!{modExpr}['preRun']) {modExpr}['preRun'] = [];\n"
      sb := sb ++ s!"  {modExpr}['preRun'].push(() => \{\n"
      for el in embedJsLines do sb := sb ++ "  " ++ el ++ "\n"
      sb := sb ++ "  });\n"
    if !preloadFiles.isEmpty then
      sb := sb ++ s!"  if ({modExpr}['calledRun']) loadPackage({metadataJson.compress});\n"
      sb := sb ++ s!"  else \{ if (!{modExpr}['preRun']) {modExpr}['preRun'] = []; {modExpr}['preRun'].push(() => loadPackage({metadataJson.compress})); }\n"
    sb := sb ++ "})();\n"
    jsCode := sb

  if let some jsOut := opts.jsOutput then
    IO.FS.writeFile jsOut jsCode
  return jsCode

/-- CLI entrypoint for `file_packager` tool. -/
def runFilePackagerCli (cfg : Config) (args : Array String) : IO UInt32 := do
  if args.isEmpty || args.contains "-h" || args.contains "--help" then
    IO.println "usage: file_packager TARGET [--preload ...] [--embed ...] [--exclude ...] [--js-output=FILE] [--obj-output=FILE] [--lz4]"
    return 0
  let opts ← parseFilePackagerArgs args
  let js ← runFilePackager cfg opts
  if opts.jsOutput.isNone && !js.isEmpty then
    IO.print js
  return 0

end LeanEmscripten.Tools
