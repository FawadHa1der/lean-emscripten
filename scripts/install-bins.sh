#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BIN_TARGET="$ROOT_DIR/.lake/build/bin/lean-emscripten"
BIN_DIR="$ROOT_DIR/bin"

if [ ! -x "$BIN_TARGET" ]; then
  echo "error: $BIN_TARGET not found; run 'lake build' first" >&2
  exit 1
fi

mkdir -p "$BIN_DIR"

TOOLS=(
  emcc
  em++
  emar
  emranlib
  emnm
  emdwp
  emstrip
  emsize
  em-config
  emconfigure
  emmake
  emcmake
  embuilder
  emscan-deps
  emsymbolizer
  file_packager
  wasm-sourcemap
  webidl_binder
  emrun
  emprofile
  empath-split
  gen_struct_info
  emcoverage
)

for tool in "${TOOLS[@]}"; do
  rm -f "$BIN_DIR/$tool"
  cat > "$BIN_DIR/$tool" <<EOF
#!/bin/sh
DIR=\$(CDPATH= cd -- "\${0%/*}" && pwd)
exec "\$DIR/../.lake/build/bin/lean-emscripten" --lean-tool=${tool} "\$@"
EOF
  chmod +x "$BIN_DIR/$tool"
done

echo "Installed ${#TOOLS[@]} Emscripten Lean 4 tools in $BIN_DIR"
