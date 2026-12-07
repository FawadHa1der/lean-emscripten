import Std.Data.HashMap
import Std.Http.Server
import Lean.Data.Json
import LeanEmscripten.Utils
import LeanEmscripten.Config

namespace LeanEmscripten.Tools

/-- MIME type table matching upstream `emrun.py`. -/
def emrunMimeType (path : String) : String :=
  match (getFileSuffix path).toLower with
  | ".html" | ".htm" => "text/html; charset=utf-8"
  | ".js" | ".mjs" => "application/javascript; charset=utf-8"
  | ".wasm" => "application/wasm"
  | ".css" => "text/css; charset=utf-8"
  | ".json" | ".map" => "application/json; charset=utf-8"
  | ".data" | ".mem" => "application/octet-stream"
  | ".png" => "image/png"
  | ".jpg" | ".jpeg" => "image/jpeg"
  | ".gif" => "image/gif"
  | ".svg" => "image/svg+xml"
  | ".txt" | ".log" => "text/plain; charset=utf-8"
  | _ => "application/octet-stream"

/-- Shared mutable state of an `emrun` HTTP test-runner session. -/
structure EmrunState where
  serveRoot      : System.FilePath
  serveAfterExit : Bool := false
  pageLoaded     : IO.Ref Bool
  exitCode       : IO.Ref (Option Int)
  nextOutSeq     : IO.Ref Nat
  pendingOut     : IO.Ref (Std.HashMap Nat (Bool × String)) -- seq -> (isErr, msg)
  serverRef      : IO.Ref (Option Std.Http.Server)

/-- Flush ordered `^out^N^...` / `^err^N^...` messages once sequence numbers arrive in order. -/
def flushOrderedOutput (st : EmrunState) : IO Unit := do
  let mut keepGoing := true
  while keepGoing do
    let seq ← st.nextOutSeq.get
    let pend ← st.pendingOut.get
    match pend.get? seq with
    | some (isErr, msg) =>
      if isErr then IO.eprintln msg else IO.println msg
      st.pendingOut.modify (·.erase seq)
      st.nextOutSeq.set (seq + 1)
    | none => keepGoing := false

/-- Handle an `emrun` POST message payload (`^pageload^`, `^exit^N`, `^out^N^text`, `^err^N^text`). -/
def handleEmrunPostMessage (st : EmrunState) (body : String) : IO Unit := do
  if body == "^pageload^" then
    st.pageLoaded.set true
  else if body.startsWith "^exit^" then
    let codeStr := strTrim (strDrop body 6)
    let code := (parseIntAuto codeStr).getD 0
    -- Flush any remaining buffered output in seq order
    let pend ← st.pendingOut.get
    let sorted := pend.toList.toArray.qsort fun a b => a.1 < b.1
    for (_, (isErr, msg)) in sorted do
      if isErr then IO.eprintln msg else IO.println msg
    st.pendingOut.set {}
    st.exitCode.set (some code)
  else if body.startsWith "^out^" || body.startsWith "^err^" then
    let isErr := body.startsWith "^err^"
    let rest := strDrop body 5
    match rest.splitOn "^" with
    | seqStr :: msgParts =>
      let msg := "^".intercalate msgParts
      match seqStr.toNat? with
      | some seq =>
        st.pendingOut.modify fun m => m.insert seq (isErr, msg)
        flushOrderedOutput st
      | none =>
        if isErr then IO.eprintln rest else IO.println rest
    | [] => pure ()
  else if !body.isEmpty then
    IO.println body

private def addCrossOriginHeaders (b : Std.Http.Response.Builder) : Std.Http.Response.Builder :=
  b.header! "Cross-Origin-Opener-Policy" "same-origin"
   |>.header! "Cross-Origin-Embedder-Policy" "require-corp"
   |>.header! "Cross-Origin-Resource-Policy" "cross-origin"
   |>.header! "Cache-Control" "no-cache, no-store, must-revalidate"

/-- Pure Lean `Std.Http.Server.Handler` implementing Emscripten's `emrun` server! -/
structure EmrunHandler where
  state : EmrunState

instance : Std.Http.Server.Handler EmrunHandler where
  ResponseBody := Std.Http.Body.Full
  onRequest self req := do
    let st := self.state
    let (rawPath, rawQuery) : String × Option String :=
      match req.line.uri with
      | .originForm p q => (toString p, q.map toString)
      | .absoluteForm u => (toString u.path, u.query.map toString)
      | _ => ("/", none)

    -- 1. POST `/stdio.html` or `?file=...` dump upload
    if req.line.method == .post then
      let bodyBytes : ByteArray ← req.body.readAll
      let bodyStr := String.fromUTF8! bodyBytes
      if let some q := rawQuery then
        if q.startsWith "file=" then
          let dumpName := pathBasename (strDrop q 5)
          if !dumpName.isEmpty then
            IO.FS.writeBinFile (st.serveRoot / dumpName) bodyBytes
          return ← (addCrossOriginHeaders Std.Http.Response.ok).text "OK"
      handleEmrunPostMessage st bodyStr
      -- Trigger server shutdown on ^exit^ unless --serve_after_exit
      if !st.serveAfterExit then
        if (← st.exitCode.get).isSome then
          if let some srv ← st.serverRef.get then
            let _ ← srv.shutdown
      return ← (addCrossOriginHeaders Std.Http.Response.ok).text "OK"

    -- 2. GET `/system_info`
    if rawPath == "/system_info" then
      let info := Lean.Json.mkObj [
        ("os", .str "linux"),
        ("server", .str "lean-emscripten emrun")
      ]
      return ← (addCrossOriginHeaders Std.Http.Response.ok
        |>.header! "Content-Type" "application/json").text info.compress

    -- 3. Serve static files under `serveRoot` (preventing `..` path traversal)
    let cleanRel :=
      let trimmed := if rawPath.startsWith "/" then strDrop rawPath 1 else rawPath
      let noQuery := (trimmed.splitOn "?").headD ""
      if noQuery.isEmpty then "index.html" else noQuery
    if strContainsSubstr cleanRel ".." then
      return ← (addCrossOriginHeaders Std.Http.Response.notFound).text "Forbidden"

    let fullPath := st.serveRoot / cleanRel
    if ← isRegularFile fullPath then
      let data ← IO.FS.readBinFile fullPath
      let mut builder := addCrossOriginHeaders Std.Http.Response.ok
      if cleanRel.endsWith ".gz" then
        builder := builder.header! "Content-Encoding" "gzip"
        builder := builder.header! "Content-Type" (emrunMimeType (strDropEnd cleanRel 3))
      else if cleanRel.endsWith ".br" then
        builder := builder.header! "Content-Encoding" "br"
        builder := builder.header! "Content-Type" (emrunMimeType (strDropEnd cleanRel 3))
      else
        builder := builder.header! "Content-Type" (emrunMimeType cleanRel)
      return ← builder.bytes data
    else
      return ← (addCrossOriginHeaders Std.Http.Response.notFound).text s!"Not Found: {cleanRel}"

/-- Parse IPv4 dotted quad string into `Std.Net.IPv4Addr` (defaulting to `127.0.0.1`). -/
private def parseIPv4 (host : String) : Std.Net.IPv4Addr :=
  if host == "localhost" || host == "127.0.0.1" then Std.Net.IPv4Addr.ofParts 127 0 0 1
  else if host == "0.0.0.0" then Std.Net.IPv4Addr.ofParts 0 0 0 0
  else
    match (host.splitOn ".").filterMap (·.toNat?) with
    | [a, b, c, d] => Std.Net.IPv4Addr.ofParts (UInt8.ofNat a) (UInt8.ofNat b) (UInt8.ofNat c) (UInt8.ofNat d)
    | _ => Std.Net.IPv4Addr.ofParts 127 0 0 1

/-- CLI entrypoint for Pure Lean `emrun` HTTP/1.1 test runner (`emrun.py`). -/
def runEmrun (_cfg : Config) (args : Array String) : IO UInt32 := do
  if args.contains "-h" || args.contains "--help" then
    IO.println "usage: emrun [--port PORT] [--hostname HOST] [--serve_root DIR] [--no_browser] [--serve_after_exit] [HTML_FILE]"
    return 0

  let mut port : UInt16 := 6931
  let mut hostname := "127.0.0.1"
  let mut serveRoot : Option System.FilePath := none
  let mut serveAfterExit := false
  let mut targetFile := ""

  let mut i := 0
  while i < args.size do
    let a := args[i]!
    if a == "--port" && i + 1 < args.size then
      port := UInt16.ofNat ((args[i + 1]!).toNat?.getD 6931); i := i + 2
    else if a.startsWith "--port=" then
      port := UInt16.ofNat ((strDrop a 7).toNat?.getD 6931); i := i + 1
    else if a == "--hostname" && i + 1 < args.size then
      hostname := args[i + 1]!; i := i + 2
    else if a.startsWith "--hostname=" then
      hostname := strDrop a 11; i := i + 1
    else if a == "--serve_root" && i + 1 < args.size then
      serveRoot := some (System.FilePath.mk args[i + 1]!); i := i + 2
    else if a.startsWith "--serve_root=" then
      serveRoot := some (System.FilePath.mk (strDrop a 13)); i := i + 1
    else if a == "--serve_after_exit" || a == "--serve_after_close" then
      serveAfterExit := true; i := i + 1
    else if a == "--no_browser" || a == "--kill_exit" || a == "--verbose" then
      i := i + 1
    else if !a.startsWith "-" && targetFile.isEmpty then
      targetFile := a; i := i + 1
    else
      i := i + 1

  let root ← match serveRoot with
    | some r => pure r
    | none =>
      if !targetFile.isEmpty then pure (System.FilePath.mk (pathDirname targetFile))
      else IO.currentDir

  let st : EmrunState := {
    serveRoot := root
    serveAfterExit := serveAfterExit
    pageLoaded := ← IO.mkRef false
    exitCode := ← IO.mkRef none
    nextOutSeq := ← IO.mkRef 0
    pendingOut := ← IO.mkRef {}
    serverRef := ← IO.mkRef none
  }

  let addr := Std.Net.SocketAddress.v4 { addr := parseIPv4 hostname, port := port }
  let urlFile := if targetFile.isEmpty then "" else pathBasename targetFile
  IO.eprintln s!"Now listening at http://{hostname}:{port}/{urlFile}"

  Std.Async.Async.block do
    let handler : EmrunHandler := { state := st }
    let srv ← Std.Http.Server.serve addr handler
    st.serverRef.set (some srv)
    srv.waitShutdown

  match ← st.exitCode.get with
  | some c => return UInt32.ofNat (max 0 c).toNat
  | none => return 0

end LeanEmscripten.Tools
