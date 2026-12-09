#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BIN_TARGET="$ROOT_DIR/.lake/build/bin/lean-emscripten"
BIN_DIR="$ROOT_DIR/bin"
GEN_WINDOWS=0
STANDALONE=0

while [ $# -gt 0 ]; do
  case "$1" in
    --windows)
      GEN_WINDOWS=1
      shift
      ;;
    --standalone)
      STANDALONE=1
      shift
      ;;
    --bin-dir)
      BIN_DIR="$2"
      shift 2
      ;;
    --bin-target)
      BIN_TARGET="$2"
      shift 2
      ;;
    *)
      echo "usage: $0 [--windows] [--standalone] [--bin-dir DIR] [--bin-target EXE]" >&2
      exit 1
      ;;
  esac
done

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

POSIX_EXE='$DIR/../.lake/build/bin/lean-emscripten'
WIN_EXE='%~dp0..\.lake\build\bin\lean-emscripten.exe'
if [ "$STANDALONE" -eq 1 ]; then
  POSIX_EXE='$DIR/lean-emscripten'
  WIN_EXE='%~dp0lean-emscripten.exe'
fi

for tool in "${TOOLS[@]}"; do
  rm -f "$BIN_DIR/$tool"
  cat > "$BIN_DIR/$tool" <<EOF
#!/bin/sh
DIR=\$(CDPATH= cd -- "\${0%/*}" && pwd)
exec "${POSIX_EXE}" --lean-tool=${tool} "\$@"
EOF
  chmod +x "$BIN_DIR/$tool"

  if [ "$GEN_WINDOWS" -eq 1 ]; then
    rm -f "$BIN_DIR/${tool}.cmd"
    printf '@echo off\r\n"%s" --lean-tool=%s %%*\r\n' "${WIN_EXE}" "${tool}" > "$BIN_DIR/${tool}.cmd"
  fi
done

if [ "$GEN_WINDOWS" -eq 1 ]; then
  echo "Installed ${#TOOLS[@]} POSIX + ${#TOOLS[@]} Windows (.cmd) Emscripten Lean 4 tools in $BIN_DIR"
else
  echo "Installed ${#TOOLS[@]} Emscripten Lean 4 tools in $BIN_DIR"
fi
