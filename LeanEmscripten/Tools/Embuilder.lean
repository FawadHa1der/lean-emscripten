import LeanEmscripten.Utils
import LeanEmscripten.Config
import LeanEmscripten.Settings
import LeanEmscripten.Cmdline
import LeanEmscripten.Cache
import LeanEmscripten.SystemLibs
import LeanEmscripten.Ports

namespace LeanEmscripten.Tools

/-- Wildcard matcher (`*`, `?`) for `embuilder` target globs (total, proved terminating). -/
private def globMatchTarget (pat text : String) : Bool :=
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

/--
`embuilder` — build or clear Emscripten system libraries, sysroot headers, and ports
100% natively in Pure Lean 4 + LLVM `clang`/`llvm-ar` (port of `embuilder.py`).
-/
def runEmbuilder (cfg0 : Config) (args : Array String) : IO UInt32 := do
  if args.isEmpty || args.contains "-h" || args.contains "--help" then
    IO.println "usage: embuilder [--lto[=thin]] [--pic] [--wasm64] [-f|--force] [-v] (build|clear|rebuild) TARGET..."
    IO.println "Meta-targets: SYSTEM, USER, MINIMAL, MINIMAL_PIC, ALL, sysroot"
    return 0

  let mut cfg := cfg0
  let mut opts : EmccOptions := {}
  let mut force := false
  let mut pic := false
  let mut wasm64 := false
  let mut positional : Array String := #[]

  for a in args do
    if a == "--lto" || a == "--lto=full" then opts := { opts with lto := some "full" }
    else if a == "--lto=thin" then opts := { opts with lto := some "thin" }
    else if a == "--pic" then pic := true
    else if a == "--wasm64" then wasm64 := true
    else if a == "-f" || a == "--force" then force := true
    else if a == "-v" || a == "--verbose" then cfg := { cfg with verbose := true }
    else if !a.startsWith "-" then positional := positional.push a

  if positional.size < 2 then
    IO.eprintln "embuilder: error: expected operation (build|clear|rebuild) and at least one target"
    return 1

  let op := positional[0]!
  if op == "build" || op == "rebuild" then
    cfg.checkEmscriptenAssetsVersion
  let targets := positional.extract 1 positional.size
  let cache ← Cache.create cfg
  let mut s ← SettingsManager.load cfg.emscriptenRoot
  if s.getStr "SUPPORT_LONGJMP" == "1" || s.getStr "SUPPORT_LONGJMP" == "true" then
    s := s.setRaw "SUPPORT_LONGJMP" (.str "emscripten")
  if pic then
    s := s.setRaw "MAIN_MODULE" (.int 1) |>.setRaw "RELOCATABLE" (.int 1)
  if wasm64 then
    s := s.setRaw "MEMORY64" (.int 1)

  let usable := getUsableSystemLibraries s
  let allLibNames := usable.toList.toArray.map (·.1) |>.qsort (· < ·)
  let minimalLibs : Array String := #["libnoexit", "libc", "libmalloc", "libemcc", "libclang_rt.builtins", "libstubs", "crt1", "crt1_reactor"]

  -- Expand meta-targets and glob patterns
  let mut resolvedTargets : Array String := #[]
  for t in targets do
    match t with
    | "SYSTEM" => resolvedTargets := resolvedTargets ++ allLibNames
    | "MINIMAL" | "MINIMAL_PIC" => resolvedTargets := resolvedTargets ++ minimalLibs
    | "USER" => resolvedTargets := resolvedTargets ++ (allOfficialPorts.map (·.name))
    | "ALL" => resolvedTargets := resolvedTargets ++ #["sysroot"] ++ allLibNames
    | "sysroot" => resolvedTargets := resolvedTargets.push "sysroot"
    | other =>
      if other.contains '*' || other.contains '?' then
        for ln in allLibNames do
          if globMatchTarget other ln then resolvedTargets := resolvedTargets.push ln
      else
        resolvedTargets := resolvedTargets.push other

  resolvedTargets := dedupPreserveOrder resolvedTargets

  let localPorts ← parseLocalPortsEnv
  for tgt in resolvedTargets do
    if tgt == "sysroot" then
      if op == "clear" || op == "rebuild" then
        removeRecursive (cache.getPath "sysroot_install.stamp")
        removeRecursive cache.getIncludeDir
      if op == "build" || op == "rebuild" then
        ensureSysroot cfg cache
        IO.eprintln "embuilder:INFO: built sysroot"
    else if let some spec := usable.get? tgt then
      let libPath := cache.getLibName s opts spec.fileName
      if op == "clear" || op == "rebuild" then
        removeRecursive libPath
      if op == "build" || op == "rebuild" then
        let outP ← buildSystemLib cfg cache s opts spec (force || op == "rebuild")
        IO.eprintln s!"embuilder:INFO: built {tgt} -> {outP}"
    else if let some pSpec := lookupPortSpec tgt localPorts then
      if op == "clear" || op == "rebuild" then
        removeRecursive (cache.rootDir / "ports" / pSpec.name)
        removeRecursive (cache.rootDir / "ports-builds" / pSpec.name)
        if !pSpec.libName.isEmpty then
          removeRecursive (cache.getLibName s opts pSpec.libName)
      if op == "build" || op == "rebuild" then
        ensureSysroot cfg cache
        let ordered := resolvePortOrder #[{ name := pSpec.name }] localPorts
        for depSpec in ordered do
          let outOpt ← buildPort cfg cache s opts depSpec (force || op == "rebuild")
          match outOpt with
          | some libP => IO.eprintln s!"embuilder:INFO: built port {depSpec.name} -> {libP}"
          | none => IO.eprintln s!"embuilder:INFO: installed port headers for {depSpec.name}"
    else
      -- Parse Emscripten library variant suffixes (e.g. `libc++-mt-legacyexcept`, `libc-mt-debug`, `libmimalloc-mt`, `libemcc-legacysjlj-mt`)
      let stem := if tgt.endsWith ".a" || tgt.endsWith ".o" then strDropEnd tgt 2 else tgt
      let parts := stem.splitOn "-"
      let mut sVar := s
      if stem.startsWith "libemmalloc" then
        let mKind :=
          if parts.contains "memvalidate" && parts.contains "verbose" then "emmalloc-memvalidate-verbose"
          else if parts.contains "memvalidate" then "emmalloc-memvalidate"
          else if parts.contains "verbose" then "emmalloc-verbose"
          else "emmalloc"
        sVar := sVar.setRaw "MALLOC" (.str mKind)
      else if stem.startsWith "libdlmalloc" then
        sVar := sVar.setRaw "MALLOC" (.str "dlmalloc")
      else if stem.startsWith "libmimalloc" then
        sVar := sVar.setRaw "MALLOC" (.str "mimalloc")
      if parts.contains "mt" then
        sVar := sVar.setRaw "PTHREADS" (.int 1) |>.setRaw "SHARED_MEMORY" (.int 1)
      else if parts.contains "ww" then
        sVar := sVar.setRaw "PTHREADS" (.int 0) |>.setRaw "SHARED_MEMORY" (.int 1)
      else
        sVar := sVar.setRaw "PTHREADS" (.int 0) |>.setRaw "SHARED_MEMORY" (.int 0)
      sVar := sVar.setRaw "ASSERTIONS" (.int (if parts.contains "debug" then 1 else 0))
      sVar := sVar.setRaw "EXCEPTION_STACK_TRACES" (.int 0)
      if parts.contains "legacyexcept" then
        sVar := sVar.setRaw "WASM_EXCEPTIONS" (.int 1) |>.setRaw "WASM_LEGACY_EXCEPTIONS" (.int 1)
      else if parts.contains "wasmexcept" then
        sVar := sVar.setRaw "WASM_EXCEPTIONS" (.int 1) |>.setRaw "WASM_LEGACY_EXCEPTIONS" (.int 0)
      else if parts.contains "noexcept" then
        sVar := sVar.setRaw "WASM_EXCEPTIONS" (.int 0) |>.setRaw "DISABLE_EXCEPTION_CATCHING" (.int 1)
      else if stem.startsWith "libc++" then
        sVar := sVar.setRaw "WASM_EXCEPTIONS" (.int 0) |>.setRaw "DISABLE_EXCEPTION_CATCHING" (.int 0)
      if parts.contains "legacysjlj" then
        sVar := sVar.setRaw "SUPPORT_LONGJMP" (.str "wasm") |>.setRaw "WASM_LEGACY_EXCEPTIONS" (.int 1)
      else if parts.contains "wasmsjlj" then
        sVar := sVar.setRaw "SUPPORT_LONGJMP" (.str "wasm") |>.setRaw "WASM_LEGACY_EXCEPTIONS" (.int 0)
      sVar := sVar.setRaw "USE_ASAN" (.int (if parts.contains "asan" then 1 else 0))
      sVar := sVar.setRaw "USE_RTTI" (.int (if parts.contains "rtti" then 1 else 0))
      sVar := sVar.setRaw "EMSCRIPTEN_TRACING" (.int (if parts.contains "tracing" then 1 else 0))
      sVar := sVar.setRaw "CASE_INSENSITIVE_FS" (.int (if parts.contains "icase" then 1 else 0))
      sVar := sVar.setRaw "LEGACY_GL_EMULATION" (.int (if parts.contains "emu" then 1 else 0))
      sVar := sVar.setRaw "MAX_WEBGL_VERSION" (.int (if parts.contains "webgl2" then 2 else 1))
      sVar := sVar.setRaw "OFFSCREEN_FRAMEBUFFER" (.int (if parts.contains "ofb" then 1 else 0))
      sVar := sVar.setRaw "FULL_ES3" (.int (if parts.contains "full_es3" then 1 else 0))
      sVar := sVar.setRaw "GL_ENABLE_GET_PROC_ADDRESS" (.int (if parts.contains "getprocaddr" then 1 else 0))
      sVar := sVar.setRaw "ALLOW_MEMORY_GROWTH" (.int (if parts.contains "memgrow" then 1 else 0))
      sVar := sVar.setRaw "PURE_WASI" (.int (if parts.contains "pure" then 1 else 0))
      if parts.contains "nocatch" then
        sVar := sVar.setRaw "DISABLE_EXCEPTION_CATCHING" (.int 1)
      let varUsable := getUsableSystemLibraries sVar
      match varUsable.toList.find? (fun p => unsuffixed p.2.fileName == stem || p.2.fileName == tgt) with
      | some (_, spec) =>
        let libPath := cache.getLibName sVar opts spec.fileName
        if op == "clear" || op == "rebuild" then removeRecursive libPath
        if op == "build" || op == "rebuild" then
          let outP ← buildSystemLib cfg cache sVar opts spec (force || op == "rebuild")
          IO.eprintln s!"embuilder:INFO: built {tgt} -> {outP}"
      | none =>
        IO.eprintln s!"embuilder: error: unknown target '{tgt}'"
        return 1

  return 0

end LeanEmscripten.Tools
