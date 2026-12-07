import LeanEmscripten

open LeanEmscripten

def main (args : List String) : IO UInt32 := do
  let (toolName, restArgs) ← match args with
    | a :: rest =>
      if a.startsWith "--lean-tool=" then
        pure (strDrop a 12, rest)
      else
        let appPath ← IO.appPath
        pure (pathBasename appPath.toString, args)
    | [] =>
      let appPath ← IO.appPath
      pure (pathBasename appPath.toString, [])
  let cfg ← Config.load
  let argArr := restArgs.toArray
  try
    match toolName with
    | "emcc" | "lean-emscripten" => Driver.runEmcc cfg argArr false
    | "em++" => Driver.runEmcc cfg argArr true
    | "file_packager" => Tools.runFilePackagerCli cfg argArr
    | _ =>
      match restArgs with
      | ["--version"] =>
        IO.println (versionString toolName)
        return 0
      | _ =>
        IO.println s!"lean-emscripten {emscriptenVersion} (tool={toolName}, llvm={cfg.llvmRoot})"
        return 0
  catch e =>
    IO.eprintln s!"{toolName}: error: {e}"
    return 1
