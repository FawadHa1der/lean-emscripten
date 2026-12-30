import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Settings
import LeanEmscripten.Js.Eval
import LeanEmscripten.Js.Preprocessor
import LeanEmscripten.Js.ParseTools

namespace LeanEmscripten.Js

/-- Entry in the JS `LibraryManager` table for a single library symbol (port of `src/modules.mjs`). -/
structure LibSymbol where
  val        : JsVal := .undef
  deps       : Array String := #[]
  dynDeps    : Array JsVal := #[]
  sig        : Option String := none
  postset    : Option JsVal := none
  proxy      : Option String := none
  isAsync    : Bool := false
  asyncMode  : Option String := none
  isInternal : Bool := false
  isExport   : Bool := false
  isConst    : Bool := false
  isForce    : Bool := false
  isI53Abi   : Bool := false
  docs       : Option String := none

def isJsOnlySymbol (sym : String) : Bool :=
  sym.startsWith "$"

def mangleCSymbolName (f : String) : String :=
  let base := if f == "__main_argc_argv" then "main" else f
  if base.startsWith "$" then strDrop base 1 else "_" ++ base

/-- Compute the default Emscripten JS library filenames selected by `s` (before user `JS_LIBRARIES`). -/
def defaultJsLibraryNames (s : SettingsManager) : Array String :=
  if s.getBool "BOOTSTRAPPING_STRUCT_INFO" then
    #["libbootstrap.js", "libstrings.js", "libint53.js"]
  else
    Array.flatten #[
      #[
        "libint53.js", "libcore.js", "libsigs.js", "libccall.js",
        "libaddfunction.js", "libgetvalue.js", "libmath.js", "libpath.js",
        "libstrings.js", "libhtml5.js", "libstack_trace.js", "libwasi.js",
        "libeventloop.js", "libpromise.js", "libsyscall_shared.js"
      ],
      if s.getBool "LINK_AS_CXX" then
        if s.getBool "DISABLE_EXCEPTION_THROWING" && !s.getBool "WASM_EXCEPTIONS" then
          #["libexceptions_stub.js"]
        else
          #["libexceptions.js"]
      else #[],
      if !s.getBool "WASM_EXCEPTIONS" then #["libunwind.js"] else #[],
      if !s.getBool "MINIMAL_RUNTIME" then #["libbrowser.js", "libwget.js"] else #[],
      if !s.getBool "STANDALONE_WASM" then #["libtime.js"] else #[],
      if s.getBool "SUPPORT_BASE64_EMBEDDING" || s.getBool "ENVIRONMENT_MAY_BE_SHELL" then #["libbase64.js"] else #[],
      if s.getBool "AUTODEBUG" then #["libautodebug.js"] else #[],
      if !s.getBool "WASMFS" then #["libsyscall.js"] else #[],
      if s.getBool "MAIN_MODULE" then #["libdylink.js"] else #[],
      if s.getBool "FILESYSTEM" then
        #["libfs_shared.js"] ++
          if s.getBool "WASMFS" then
            #[
              "libwasmfs.js", "libwasmfs_js_file.js", "libwasmfs_jsimpl.js",
              "libwasmfs_fetch.js", "libwasmfs_node.js", "libwasmfs_opfs.js"
            ]
          else
            #["libfs.js", "libmemfs.js", "libtty.js", "libpipefs.js", "libsockfs.js", "libepoll.js"] ++
              (if s.getBool "NODERAWSOCKETS" then #["libsockfs_node.js"] else #[]) ++
              (if s.getBool "NODERAWFS" then #["libnodefs.js", "libnoderawfs.js", "libnodepath.js"] else #[])
      else #[],
      if s.getBool "AUTO_JS_LIBRARIES" then
        #[
          "libwebgl.js", "libhtml5_webgl.js", "libopenal.js", "libglut.js",
          "libxlib.js", "libegl.js", "libuuid.js", "libglew.js",
          "libidbstore.js", "libasync.js"
        ] ++ (if s.getInt "USE_SDL" != 2 then #["libsdl.js"] else #[])
      else
        (if s.getBool "ASYNCIFY" then #["libasync.js"] else #[]) ++
          (if s.getInt "USE_SDL" == 1 then #["libsdl.js"] else #[]) ++
          (if s.getInt "USE_SDL" == 2 then #["libegl.js", "libwebgl.js", "libhtml5_webgl.js"] else #[]),
      if s.getBool "USE_GLFW" then #["libglfw.js"] else #[],
      if s.getBool "LZ4" then #["liblz4.js"] else #[],
      if s.getBool "SHARED_MEMORY" then #["libatomic.js"] else #[],
      if s.getInt "MAX_WEBGL_VERSION" >= 2 then #["libwebgl.js", "libwebgl2.js"] else #[],
      if s.getBool "GL_EXPLICIT_UNIFORM_LOCATION" || s.getBool "GL_EXPLICIT_UNIFORM_BINDING" then #["libc_preprocessor.js"] else #[],
      if s.getBool "LEGACY_GL_EMULATION" then #["libglemu.js"] else #[],
      if !s.getBool "STRICT" then #["liblegacy.js"] else #[],
      if s.getBool "SUPPORT_BIG_ENDIAN" then #["liblittle_endian_heap.js"] else #[],
      if s.getBool "PTHREADS" then #["libpthread.js"] else #["libpthread_stub.js"],
      if s.getBool "WASM_WORKERS" || (s.getBool "SHARED_MEMORY" && !s.getBool "PTHREADS") then #["libwasm_worker.js"] else #[],
      if s.getBool "AUDIO_WORKLET" then #["libwebaudio.js"] else #[],
      if s.getBool "FETCH" then #["libfetch.js"] else #[],
      if s.getBool "EMBIND" then #["libembind_shared.js", "libemval.js", "libembind.js"] else #[]
    ]

/-- Short system JS library names recognized via `-l<name>` (mapped to `src/lib/lib<name>`). -/
def shortSysJsLibNames : List String := [
  "nodefs.js", "noderawfs.js", "nodepath.js", "workerfs.js", "idbfs.js",
  "proxyfs.js", "fetchfs.js", "opfs.js", "case_insensitive_fs.js",
  "websocket.js", "webgl.js", "webgl2.js", "html5.js", "html5_webgl.js",
  "openal.js", "sdl.js", "glfw.js", "glut.js", "xlib.js", "egl.js",
  "glew.js", "uuid.js", "lz4.js", "idbstore.js", "fetch.js", "webaudio.js",
  "webgpu.js", "glemu.js", "legacy.js", "pthread.js", "wasm_worker.js",
  "embind.js", "emval.js", "async.js", "jspi.js", "browser.js", "wget.js"
]

/-- Resolve a single user `JS_LIBRARIES` entry (`-lnodefs.js`, `library_idbfs.js`, or custom path). -/
def resolveUserJsLibrary (sysLibDir : System.FilePath) (userLib : String) : System.FilePath :=
  let fp := System.FilePath.mk userLib
  if fp.isAbsolute then fp
  else if !userLib.contains '/' then
    if userLib.startsWith "library_" then sysLibDir / ("lib" ++ strDrop userLib 8)
    else if userLib.startsWith "lib" then sysLibDir / userLib
    else if shortSysJsLibNames.contains userLib then sysLibDir / ("lib" ++ userLib)
    else fp
  else fp

/-- Pure user JS library path selector (`upstream #26577` + local `--js-library lib*.js` fix):
    When `localExists = true` (the path exists as a regular file on disk, e.g. `--js-library liba.js`
    in CWD), ALWAYS prefers the local file `System.FilePath.mk userLib` instead of redirecting
    `lib*`/`library_*` into `EMSCRIPTEN_ROOT/src/lib/`. Otherwise falls back to `resolveUserJsLibrary`.
    Directly proved in `Proofs/JsCoreAndTools.lean`. -/
def selectUserJsLibraryPath (sysLibDir : System.FilePath) (userLib : String) (localExists : Bool) :
    System.FilePath :=
  if localExists then System.FilePath.mk userLib
  else resolveUserJsLibrary sysLibDir userLib

/-- Compute exact ordered list of JS library files to load (port of `src/modules.mjs:calculateLibraries`). -/
def calculateLibraries (s : SettingsManager) (srcDir : System.FilePath) : Array System.FilePath :=
  let sysLibDir := srcDir / "lib"
  let basePaths := (defaultJsLibraryNames s).map fun (f : String) => sysLibDir / f
  let userPaths := (s.getList "JS_LIBRARIES").map (resolveUserJsLibrary sysLibDir)
  dedupPreserveOrder (basePaths ++ userPaths)

/-- IO-aware `calculateLibraries` that checks whether each user `JS_LIBRARIES` entry exists as a
    local regular file (e.g. `--js-library liba.js` in CWD) before falling back to `src/lib/`. -/
def calculateLibrariesIO (s : SettingsManager) (srcDir : System.FilePath) : IO (Array System.FilePath) := do
  let sysLibDir := srcDir / "lib"
  let basePaths := (defaultJsLibraryNames s).map fun (f : String) => sysLibDir / f
  let mut userPaths : Array System.FilePath := #[]
  for userLib in s.getList "JS_LIBRARIES" do
    let localExists ← isRegularFile (System.FilePath.mk userLib)
    userPaths := userPaths.push (selectUserJsLibraryPath sysLibDir userLib localExists)
  return dedupPreserveOrder (basePaths ++ userPaths)

/-- Split a JS library property key like `foo__deps` into `("foo", some "deps")`. -/
def splitDecorator (key : String) : String × Option String :=
  let decorators := #["deps", "sig", "postset", "proxy", "async", "internal", "export", "const", "force", "docs", "i53abi", "nothrow"]
  match decorators.find? (fun d => key.endsWith ("__" ++ d)) with
  | some d => (strDropEnd key (d.length + 2), some d)
  | none => (key, none)

/-- Load all JS library files into `libMap` using our Pure Lean `Js.Eval` engine (port of `src/modules.mjs:LibraryManager.load`). -/
def loadAllLibraries (env : JsScope) (cts : CompileTimeState)
    (libFiles : Array System.FilePath) : IO (Std.HashMap String LibSymbol) := do
  let libRef ← IO.mkRef ({} : Std.HashMap String LibSymbol)
  let libObj ← env.mkObj #[]

  let mergeObjIntoLib (sc : JsScope) (objVal : JsVal) : IO Unit := do
    match objVal with
    | .obj oid =>
      let pairs ← sc.getObjPairs oid
      for (k, rawV) in pairs do
        let v ← match ← sc.objGetGetter? oid k with
          | some gfn => callJsVal sc gfn objVal #[]
          | none => pure rawV
        sc.objSet libObj k v
        let (baseName, decOpt) := splitDecorator k
        match decOpt with
        | none =>
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with val := v }
        | some "deps" =>
          let (arr, dyn) : Array String × Array JsVal ← match v with
            | .arr aid => do
              let xs ← sc.getArr aid
              let mut out : Array String := #[]
              let mut dynOut : Array JsVal := #[]
              for x in xs do
                match x with
                | .str s => out := out.push s
                | .closure .. | .native .. => dynOut := dynOut.push x
                | _ => pure ()
              pure (out, dynOut)
            | _ => pure (#[], #[])
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with deps := arr, dynDeps := dyn }
        | some "sig" =>
          let sig ← sc.toJsString v
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with sig := some sig }
        | some "postset" =>
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with postset := some v }
        | some "proxy" =>
          let px ← sc.toJsString v
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with proxy := some px }
        | some "async" =>
          let modeOpt : Option String := match v with
            | .str sv => if sv.isEmpty then none else some sv
            | _ => if v.isTruthy then some "true" else none
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with isAsync := modeOpt.isSome, asyncMode := modeOpt }
        | some "internal" =>
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with isInternal := v.isTruthy }
        | some "export" =>
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with isExport := v.isTruthy }
        | some "const" =>
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with isConst := v.isTruthy }
        | some "force" =>
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with isForce := v.isTruthy }
        | some "i53abi" =>
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with isI53Abi := v.isTruthy }
        | some "docs" =>
          let ds ← sc.toJsString v
          libRef.modify fun m =>
            let cur := m.getD baseName {}
            m.insert baseName { cur with docs := some ds }
        | _ => pure ()
    | _ => pure ()

  let _ ← env.defineNative "addToLibrary" fun sc _ args => do
    mergeObjIntoLib sc (args.getD 0 .undef)
    return .undef
  let _ ← env.defineNative "mergeInto" fun sc _ args => do
    let tgt := args.getD 0 .undef
    let src := args.getD 1 .undef
    if let .obj sid := src then
      for (k, v) in (← sc.getObjPairs sid) do sc.objSet tgt k v
    mergeObjIntoLib sc src
    return .undef
  let _ ← env.defineNative "autoAddDeps" fun sc _ args => do
    let objVal := args.getD 0 .undef
    let depName ← sc.toJsString (args.getD 1 (.str ""))
    if let .obj oid := objVal then
      let pairs ← sc.getObjPairs oid
      for (k, _) in pairs do
        if !strContainsSubstr k "__" && k != depName then
          let depsKey := k ++ "__deps"
          let existing ← sc.objGet objVal depsKey
          match existing with
          | .arr aid => sc.setArr aid ((← sc.getArr aid).push (.str depName))
          | _ => sc.objSet objVal depsKey (← sc.mkArr #[.str depName])
    return .undef
  let libBases := Std.HashSet.ofList (libFiles.map fun p => pathBasename p.toString).toList
  let hasFn ← env.mkNative "has" fun sc _ args => do
    let raw ← sc.toJsString (args.getD 0 (.str ""))
    let base := pathBasename raw
    let norm := if base.startsWith "library_" then "lib" ++ strDrop base 8 else base
    return .bool (libBases.contains norm || libBases.contains base)
  let lmObj ← env.mkObj #[("library", libObj), ("has", hasFn)]
  env.define "LibraryManager" lmObj
  env.define "extraLibraryFuncs" (← env.mkArr #[])

  -- Populate C_DEFINES into LibraryManager.library as `$KEY` constants (matching modules.mjs:557)
  if let some (.obj did) ← env.lookup? "C_DEFINES" then
    for (k, v) in (← env.getObjPairs did) do
      if !k.contains ':' then
        let sym := "$" ++ k
        env.objSet libObj sym v
        env.objSet libObj (sym ++ "__const") (.bool true)
        env.objSet libObj (sym ++ "__internal") (.bool true)
        libRef.modify fun m =>
          m.insert sym { val := v, isConst := true, isInternal := true }

  -- Load each library file in order: preprocess -> apply QED64 runtime patches -> processMacros -> eval
  for libPath0 in libFiles do
    let libPath ←
      if ← isRegularFile libPath0 then pure libPath0
      else
        let alt := cts.srcDir / "lib" / ("lib" ++ pathBasename libPath0.toString)
        if ← isRegularFile alt then pure alt else pure libPath0
    if !(← isRegularFile libPath) then
      throw (IO.userError s!"JS library file not found: {libPath0}")
    try
      let mut pre ← preprocessFile env cts.srcDir libPath (emitWarnings := cts.emitWarnings)
      let base := pathBasename libPath.toString
      if base == "libnodefs.js" then
        -- QED64 upstream patch: split >2^31-1 transfers & never turn unmapped Node error into 0
        if !strContainsSubstr pre "doChunkedIO" then
          let before := pre
          let a1 := "return ERRNO_CODES[code];"
          let a2 := "    mount(mount) {"
          let a3 := "fs.readSync(stream.nfd, buffer, offset, length, position)"
          let a4 := "fs.writeSync(stream.nfd, buffer, offset, length, position)"
          if strContainsSubstr pre a1 && strContainsSubstr pre a2 && strContainsSubstr pre a3 && strContainsSubstr pre a4 then
            pre := pre.replace a1 "return ERRNO_CODES[code] ?? ERRNO_CODES['EIO'];"
            pre := pre.replace a2
              ("    MAX_IO_CHUNK: 1 << 30,\n" ++
               "    doChunkedIO(func, nfd, buffer, offset, length, position) {\n" ++
               "      if (length <= NODEFS.MAX_IO_CHUNK) {\n" ++
               "        return func(nfd, buffer, offset, length, position);\n" ++
               "      }\n" ++
               "      var done = 0;\n" ++
               "      while (done < length) {\n" ++
               "        var len = Math.min(length - done, NODEFS.MAX_IO_CHUNK);\n" ++
               "        var n = func(nfd, buffer, offset + done, len, position == null ? position : position + done);\n" ++
               "        done += n;\n" ++
               "        if (n < len) break;\n" ++
               "      }\n" ++
               "      return done;\n" ++
               "    },\n" ++
               "    mount(mount) {")
            pre := pre.replace a3 "NODEFS.doChunkedIO(fs.readSync, stream.nfd, buffer, offset, length, position)"
            pre := pre.replace a4 "NODEFS.doChunkedIO(fs.writeSync, stream.nfd, buffer, offset, length, position)"
          else if cts.emitWarnings then
            IO.eprintln s!"warning: built-in chunked-IO patch anchors did not match '{libPath}' (check Emscripten asset version)"
          let _ := before
      else if base == "libnoderawfs.js" then
        if !strContainsSubstr pre "doChunkedIO" then
          let a1 := "throw new FS.ErrnoError(ERRNO_CODES[e.code]);"
          let a2 := "fs.readSync(stream.nfd, buffer, offset, length, position)"
          let a3 := "fs.writeSync(stream.nfd, buffer, offset, length, position)"
          if strContainsSubstr pre a1 && strContainsSubstr pre a2 && strContainsSubstr pre a3 then
            pre := pre.replace a1 "throw new FS.ErrnoError(ERRNO_CODES[e.code] ?? ERRNO_CODES['EIO']);"
            pre := pre.replace a2 "NODEFS.doChunkedIO(fs.readSync, stream.nfd, buffer, offset, length, position)"
            pre := pre.replace a3 "NODEFS.doChunkedIO(fs.writeSync, stream.nfd, buffer, offset, length, position)"
          else if cts.emitWarnings then
            IO.eprintln s!"warning: built-in chunked-IO patch anchors did not match '{libPath}' (check Emscripten asset version)"
      else if base == "libpthread.js" then
        -- QED64 Patch 0020: hold keepalive across checkMailbox callback so EXIT_RUNTIME=1 doesn't tear down on proxied work
        if !strContainsSubstr pre "runtimeKeepalivePush" then
          let mbOld := "    var pthread_ptr = _pthread_self();\n    if (!pthread_ptr) return;\n    callUserCallback(() => {"
          let mbTail := "      __emscripten_check_mailbox();\n    });\n  },"
          if strContainsSubstr pre mbOld && strContainsSubstr pre mbTail then
            pre := pre.replace mbOld
              "    var pthread_ptr = _pthread_self();\n    if (!pthread_ptr) return;\n    {{{ runtimeKeepalivePush() }}}\n    callUserCallback(() => {"
            pre := pre.replace mbTail
              "      __emscripten_check_mailbox();\n    });\n    {{{ runtimeKeepalivePop() }}}\n  },"
          else if cts.emitWarnings then
            IO.eprintln s!"warning: built-in checkMailbox keepalive patch anchors did not match '{libPath}' (check Emscripten asset version)"
      let mac ← processMacros env cts.settings pre libPath.toString
      let _ ← evalJsProgramStr env mac libPath.toString
    catch e =>
      throw (IO.userError s!"error loading JS library '{libPath}': {e}")

  -- Also pull any extraLibraryFuncs appended by libraries
  if let some (.arr aid) ← env.lookup? "extraLibraryFuncs" then
    for x in (← env.getArr aid) do
      let nm ← env.toJsString x
      cts.extraLibFuncs.modify (·.push nm)

  return (← libRef.get)

end LeanEmscripten.Js
