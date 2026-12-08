import LeanEmscripten

open LeanEmscripten

/-- Multicall dispatcher for all 22 Emscripten CLI tools (100% Pure Lean 4 + LLVM backend only). -/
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
    | "em++"                     => Driver.runEmcc cfg argArr true
    | "emar"                     => Tools.runEmar cfg argArr
    | "emranlib"                 => Tools.runEmranlib cfg argArr
    | "emnm"                     => Tools.runEmnm cfg argArr
    | "emdwp"                    => Tools.runEmdwp cfg argArr
    | "emstrip"                  => Tools.runEmstrip cfg argArr
    | "emsize"                   => Tools.runEmsize cfg argArr
    | "em-config"                => Tools.runEmConfig cfg argArr
    | "emscan-deps"              => Tools.runEmscanDeps cfg argArr
    | "emconfigure"              => Tools.runEmconfigure cfg argArr
    | "emmake"                   => Tools.runEmmake cfg argArr
    | "emcmake"                  => Tools.runEmcmake cfg argArr
    | "embuilder"                => Tools.runEmbuilder cfg argArr
    | "file_packager"            => Tools.runFilePackagerCli cfg argArr
    | "wasm-sourcemap"           => Tools.runWasmSourceMap cfg argArr
    | "emsymbolizer"             => Tools.runEmSymbolizer cfg argArr
    | "webidl_binder"            => Tools.runWebIdlBinder cfg argArr
    | "emrun"                    => Tools.runEmrun cfg argArr
    | "emprofile"                => Tools.runEmProfile cfg argArr
    | "empath-split"             => Tools.runEmpathSplit cfg argArr
    | "gen_struct_info"          => Tools.runGenStructInfo cfg argArr
    | "emcoverage"               => Tools.runEmCoverage cfg argArr
    | other =>
      IO.eprintln s!"lean-emscripten: error: unknown tool '{other}'"
      return 1
  catch e =>
    IO.eprintln s!"{toolName}: error: {e}"
    return 1
