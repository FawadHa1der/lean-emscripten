import Std.Data.HashMap
import Std.Data.HashSet
import LeanEmscripten.Utils
import LeanEmscripten.Encoding.Hash
import LeanEmscripten.Config
import LeanEmscripten.Process
import LeanEmscripten.Settings
import LeanEmscripten.Cmdline
import LeanEmscripten.Cache

namespace LeanEmscripten

/-- Metadata & build specification for an Emscripten port (mirrors `tools/ports/*.py`). -/
structure PortSpec where
  name         : String
  description  : String
  url          : String := ""
  sha512       : String := ""
  deps         : Array String := #[]
  optionKeys   : Array String := #[]
  cflags       : Array String := #[]
  libName      : String := ""
  headerOnly   : Bool := false
  jsLibs       : Array String := #[]
  deriving Repr, Inhabited

/-- Complete catalog of all 26 official upstream Emscripten ports. -/
def allOfficialPorts : Array PortSpec := #[
  { name := "zlib", description := "zlib compression library",
    url := "https://github.com/madler/zlib/archive/refs/tags/v1.3.1.tar.gz",
    libName := "libz.a", cflags := #["-sUSE_ZLIB=1"] },
  { name := "libpng", description := "libpng PNG image library",
    deps := #["zlib"], libName := "libpng.a", cflags := #["-sUSE_LIBPNG=1"] },
  { name := "libjpeg", description := "libjpeg JPEG image library",
    libName := "libjpeg.a", cflags := #["-sUSE_LIBJPEG=1"] },
  { name := "ogg", description := "Ogg media container library",
    libName := "libogg.a", cflags := #["-sUSE_OGG=1"] },
  { name := "vorbis", description := "Vorbis audio codec library",
    deps := #["ogg"], libName := "libvorbis.a", cflags := #["-sUSE_VORBIS=1"] },
  { name := "freetype", description := "FreeType font rendering engine",
    deps := #["zlib", "libpng"], libName := "libfreetype.a", cflags := #["-sUSE_FREETYPE=1"] },
  { name := "harfbuzz", description := "HarfBuzz text shaping library",
    deps := #["freetype"], libName := "libharfbuzz.a", cflags := #["-sUSE_HARFBUZZ=1"] },
  { name := "sdl2", description := "Simple DirectMedia Layer 2",
    libName := "libSDL2.a", cflags := #["-sUSE_SDL=2", "-D_REENTRANT"],
    jsLibs := #["libegl.js", "libwebgl.js", "libhtml5_webgl.js"] },
  { name := "sdl2_image", description := "SDL2 image loading library",
    deps := #["sdl2", "libpng", "libjpeg"], optionKeys := #["formats"],
    libName := "libSDL2_image.a", cflags := #["-sUSE_SDL_IMAGE=2"] },
  { name := "sdl2_mixer", description := "SDL2 multi-channel audio mixer",
    deps := #["sdl2", "ogg", "vorbis", "mpg123", "libmodplug"], optionKeys := #["formats"],
    libName := "libSDL2_mixer.a", cflags := #["-sUSE_SDL_MIXER=2"] },
  { name := "sdl2_ttf", description := "SDL2 TrueType font library",
    deps := #["sdl2", "freetype", "harfbuzz"],
    libName := "libSDL2_ttf.a", cflags := #["-sUSE_SDL_TTF=2"] },
  { name := "sdl2_net", description := "SDL2 networking library",
    deps := #["sdl2"], libName := "libSDL2_net.a", cflags := #["-sUSE_SDL_NET=2"] },
  { name := "sdl2_gfx", description := "SDL2 graphics primitives library",
    deps := #["sdl2"], libName := "libSDL2_gfx.a", cflags := #["-sUSE_SDL_GFX=2"] },
  { name := "sdl3", description := "Simple DirectMedia Layer 3",
    libName := "libSDL3.a", jsLibs := #["libegl.js", "libwebgl.js", "libhtml5_webgl.js"] },
  { name := "sdl3_ttf", description := "SDL3 TrueType font library",
    deps := #["sdl3", "freetype", "harfbuzz"], libName := "libSDL3_ttf.a" },
  { name := "bzip2", description := "bzip2 compression library",
    libName := "libbz2.a", cflags := #["-sUSE_BZIP2=1"] },
  { name := "bullet", description := "Bullet 3D physics engine",
    libName := "libbullet.a", cflags := #["-sUSE_BULLET=1"] },
  { name := "boost_headers", description := "Boost C++ header-only libraries",
    headerOnly := true, cflags := #["-sUSE_BOOST_HEADERS=1"] },
  { name := "giflib", description := "GIFLIB image library",
    libName := "libgiflib.a", cflags := #["-sUSE_GIFLIB=1"] },
  { name := "icu", description := "International Components for Unicode",
    libName := "libicuuc.a", cflags := #["-sUSE_ICU=1"] },
  { name := "libmodplug", description := "ModPlug tracker music library",
    libName := "libmodplug.a", cflags := #["-sUSE_MODPLUG=1"] },
  { name := "mpg123", description := "mpg123 MP3 decoder library",
    libName := "libmpg123.a", cflags := #["-sUSE_MPG123=1"] },
  { name := "regal", description := "Regal OpenGL emulation library",
    libName := "libregal.a", cflags := #["-sUSE_REGAL=1"] },
  { name := "sqlite3", description := "SQLite 3 embedded SQL database",
    libName := "libsqlite3.a", cflags := #["-sUSE_SQLITE3=1"] },
  { name := "cocos2d", description := "Cocos2d-x game engine",
    deps := #["libpng", "libjpeg", "zlib", "freetype"], libName := "libcocos2d.a" },
  { name := "emdawnwebgpu", description := "Dawn WebGPU C/C++ implementation",
    libName := "libemdawnwebgpu.a" }
]

def portsByName : Std.HashMap String PortSpec := Id.run do
  let mut m : Std.HashMap String PortSpec := {}
  for p in allOfficialPorts do
    m := m.insert p.name p
  return m

/-- Parsed `--use-port=name:k1=v1:k2=v2` request. -/
structure PortRequest where
  name    : String
  options : Std.HashMap String String := {}
  deriving Inhabited

/-- Parse a `--use-port=` specification string. -/
def parsePortSpec (raw : String) : PortRequest := Id.run do
  let parts := raw.splitOn ":"
  let name := parts.headD ""
  let mut opts : Std.HashMap String String := {}
  for kv in parts.tailD [] do
    match kv.splitOn "=" with
    | [k, v] => opts := opts.insert k v
    | [k] => opts := opts.insert k "true"
    | _ => pure ()
  return { name := name, options := opts }

/-- Parse `EMCC_LOCAL_PORTS` env var (`port1=/path1,port2=/path2`). -/
def parseLocalPortsEnv : IO (Std.HashMap String System.FilePath) := do
  let mut m : Std.HashMap String System.FilePath := {}
  match ← IO.getEnv "EMCC_LOCAL_PORTS" with
  | none => return m
  | some raw =>
    for item in raw.splitOn "," do
      let t := strTrim item
      match t.splitOn "=" with
      | [k, v] => m := m.insert (strTrim k) (System.FilePath.mk (strTrim v))
      | _ => pure ()
    return m

/-- Compute the active requested ports from Settings (`USE_ZLIB`, `USE_SDL`, etc.) and `--use-port`. -/
def getRequestedPorts (s : SettingsManager) (usePorts : Array String) : Array PortRequest := Id.run do
  let mut reqs : Array PortRequest := #[]
  let mut seen : Std.HashSet String := {}
  let add (nm : String) (reqs : Array PortRequest) (seen : Std.HashSet String) : Array PortRequest × Std.HashSet String :=
    if seen.contains nm then (reqs, seen) else (reqs.push { name := nm }, seen.insert nm)

  for raw in usePorts do
    let pr := parsePortSpec raw
    if !pr.name.isEmpty && !seen.contains pr.name then
      reqs := reqs.push pr
      seen := seen.insert pr.name

  let settingPortMap : Array (String × Int × String) := #[
    ("USE_ZLIB", 1, "zlib"),
    ("USE_BZIP2", 1, "bzip2"),
    ("USE_LIBJPEG", 1, "libjpeg"),
    ("USE_LIBPNG", 1, "libpng"),
    ("USE_OGG", 1, "ogg"),
    ("USE_VORBIS", 1, "vorbis"),
    ("USE_BULLET", 1, "bullet"),
    ("USE_FREETYPE", 1, "freetype"),
    ("USE_HARFBUZZ", 1, "harfbuzz"),
    ("USE_SDL", 2, "sdl2"),
    ("USE_SDL_IMAGE", 2, "sdl2_image"),
    ("USE_SDL_TTF", 2, "sdl2_ttf"),
    ("USE_SDL_NET", 2, "sdl2_net"),
    ("USE_SDL_MIXER", 2, "sdl2_mixer"),
    ("USE_SDL_GFX", 2, "sdl2_gfx"),
    ("USE_MPG123", 1, "mpg123"),
    ("USE_GIFLIB", 1, "giflib"),
    ("USE_MODPLUG", 1, "libmodplug"),
    ("USE_REGAL", 1, "regal"),
    ("USE_BOOST_HEADERS", 1, "boost_headers"),
    ("USE_ICU", 1, "icu"),
    ("USE_SQLITE3", 1, "sqlite3")
  ]
  for (sk, expected, pName) in settingPortMap do
    if s.getInt sk == expected then
      let (r', s') := add pName reqs seen
      reqs := r'; seen := s'
  return reqs

/-- Topologically resolve all transitive port dependencies (dependencies before dependents). -/
def resolvePortOrder (reqs : Array PortRequest) : Array PortSpec := Id.run do
  let mut visited : Std.HashSet String := {}
  let mut out : Array PortSpec := #[]
  let mut stack : Array (String × Bool) := reqs.reverse.map fun r => (r.name, false)
  while !stack.isEmpty do
    let (nm, isPost) := stack.back!
    stack := stack.pop
    if isPost then
      if let some sp := portsByName.get? nm then
        if !out.any (fun p => p.name == nm) then
          out := out.push sp
    else if !visited.contains nm then
      visited := visited.insert nm
      stack := stack.push (nm, true)
      if let some sp := portsByName.get? nm then
        for d in sp.deps.reverse do
          if !visited.contains d then
            stack := stack.push (d, false)
  return out

/-- Fetch and SHA-512 verify a port archive into `<cache>/ports/<name>` if not already unpacked. -/
def retrievePort (cfg : Config) (cache : Cache) (spec : PortSpec) : IO System.FilePath := do
  let localPorts ← parseLocalPortsEnv
  if let some lp := localPorts.get? spec.name then
    return lp
  let portDir := cache.rootDir / "ports" / spec.name
  if ← portDir.pathExists then return portDir
  if spec.url.isEmpty then
    throw (IO.userError s!"port '{spec.name}' has no local cache or download URL (set EMCC_LOCAL_PORTS={spec.name}=/path)")
  safeEnsureDirs (cache.rootDir / "ports")
  let archiveExt := if spec.url.endsWith ".zip" then ".zip" else ".tar.gz"
  let archivePath := cache.rootDir / "ports" / (spec.name ++ archiveExt)
  if !(← isRegularFile archivePath) then
    checkCall cfg "curl" #["-fsSL", "-o", archivePath.toString, spec.url]
  if !spec.sha512.isEmpty then
    let data ← IO.FS.readBinFile archivePath
    let actual := Encoding.sha512Hex data
    if actual.toLower != spec.sha512.toLower then
      throw (IO.userError s!"port '{spec.name}' SHA-512 mismatch: expected {spec.sha512}, got {actual}")
  safeEnsureDirs portDir
  if archiveExt == ".zip" then
    checkCall cfg "unzip" #["-q", "-o", archivePath.toString, "-d", portDir.toString]
  else
    checkCall cfg "tar" #["-xzf", archivePath.toString, "-C", portDir.toString, "--strip-components=1"]
  return portDir

/-- Print `--show-ports` catalog to stdout. -/
def showPorts : IO Unit := do
  IO.println "Available ports:"
  for p in allOfficialPorts do
    let depNote := if p.deps.isEmpty then "" else s!" (deps: {", ".intercalate p.deps.toList})"
    IO.println s!"    {p.name} ({p.description}){depNote}"

/-- Clear `<cache>/ports` and port libraries (`--clear-ports`). -/
def clearPorts (cache : Cache) : IO Unit := do
  cache.lock.withLock do
    removeRecursive (cache.rootDir / "ports")
    removeRecursive (cache.rootDir / "ports-builds")

/-- Add compile flags for all active ports (`-I<sysroot>/include/<port>`, etc.). -/
def portsAddCflags (cache : Cache) (s : SettingsManager) (usePorts : Array String) : Array String := Id.run do
  let reqs := getRequestedPorts s usePorts
  let ordered := resolvePortOrder reqs
  let mut flags : Array String := #[]
  for p in ordered do
    let incDir := cache.getIncludeDir / p.name
    flags := flags.push ("-I" ++ incDir.toString)
    if p.name == "sdl2" then
      flags := flags.push ("-I" ++ (cache.getIncludeDir / "SDL2").toString)
    else if p.name == "sdl3" then
      flags := flags.push ("-I" ++ (cache.getIncludeDir / "SDL3").toString)
    else if p.name == "freetype" then
      flags := flags.push ("-I" ++ (cache.getIncludeDir / "freetype2").toString)
  return flags

/-- Collect port library paths (`.a`) to pass to `wasm-ld` for active ports. -/
def portsGetLibs (cache : Cache) (s : SettingsManager) (opts : EmccOptions) (usePorts : Array String) : IO (Array String) := do
  let reqs := getRequestedPorts s usePorts
  let ordered := resolvePortOrder reqs
  let mut libs : Array String := #[]
  for p in ordered do
    if !p.headerOnly && !p.libName.isEmpty then
      let libPath := cache.getLibName s opts p.libName
      if ← isRegularFile libPath then
        libs := libs.push libPath.toString
  return libs

/-- Apply port linker setup (`JS_LIBRARIES` additions, etc.) to `SettingsManager`. -/
def portsLinkerSetup (s : SettingsManager) (usePorts : Array String) : SettingsManager := Id.run do
  let reqs := getRequestedPorts s usePorts
  let ordered := resolvePortOrder reqs
  let mut cur := s
  let mut jsLibs := cur.getList "JS_LIBRARIES"
  for p in ordered do
    for jl in p.jsLibs do
      if !jsLibs.contains jl then jsLibs := jsLibs.push jl
  cur := cur.setRaw "JS_LIBRARIES" (.list jsLibs)
  return cur

end LeanEmscripten
