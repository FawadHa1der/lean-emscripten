namespace LeanEmscripten

def emscriptenVersionMajor : Nat := 7
def emscriptenVersionMinor : Nat := 0
def emscriptenVersionTiny  : Nat := 3

def emscriptenVersion : String :=
  s!"{emscriptenVersionMajor}.{emscriptenVersionMinor}.{emscriptenVersionTiny}"

def expectedLlvmVersion : Nat := 24
def expectedBinaryenVersion : Nat := 133
def minNodeVersion : Nat × Nat × Nat := (18, 3, 0)

def versionString (toolName : String := "emcc") : String :=
  s!"{toolName} (Emscripten gcc/clang-like replacement + linker emulating GNU ld, Lean 4 port) {emscriptenVersion}"

end LeanEmscripten
