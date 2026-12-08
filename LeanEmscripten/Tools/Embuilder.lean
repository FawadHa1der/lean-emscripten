import LeanEmscripten.Utils
import LeanEmscripten.Config
import LeanEmscripten.Settings
import LeanEmscripten.Cmdline
import LeanEmscripten.Cache
import LeanEmscripten.SystemLibs
import LeanEmscripten.Ports

namespace LeanEmscripten.Tools

/-- Wildcard matcher (`*`, `?`) for `embuilder` target globs. -/
private partial def globMatchTarget (pat text : String) : Bool :=
  let ps := pat.toList.toArray
  let ts := text.toList.toArray
  let rec go (pi ti : Nat) : Bool :=
    if pi >= ps.size then ti >= ts.size
    else if ps[pi]! == '*' then
      if go (pi + 1) ti then true
      else if ti < ts.size then go pi (ti + 1) else false
    else if ti < ts.size && (ps[pi]! == '?' || ps[pi]! == ts[ti]!) then
      go (pi + 1) (ti + 1)
    else false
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
      -- Try matching by resolved filename (e.g. `libc-mt-debug` or `libdlmalloc`)
      match usable.toList.find? (fun p => unsuffixed p.2.fileName == tgt || p.2.fileName == tgt) with
      | some (_, spec) =>
        let libPath := cache.getLibName s opts spec.fileName
        if op == "clear" || op == "rebuild" then removeRecursive libPath
        if op == "build" || op == "rebuild" then
          let outP ← buildSystemLib cfg cache s opts spec (force || op == "rebuild")
          IO.eprintln s!"embuilder:INFO: built {tgt} -> {outP}"
      | none =>
        IO.eprintln s!"embuilder: error: unknown target '{tgt}'"
        return 1

  return 0

end LeanEmscripten.Tools
