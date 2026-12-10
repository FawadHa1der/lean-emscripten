#!/usr/bin/env bash
# =============================================================================
# Bundle a 100% standalone, zero-emsdk `lean-emscripten` distribution prefix.
#
# Output layout (<prefix>, default ./dist):
#   bin/lean-emscripten      — native Pure Lean 4 binary
#   bin/<23 tools>           — POSIX sh wrappers
#   bin/<23 tools>.cmd       — Windows cmd.exe wrappers
#   cmake/                   — self-contained Emscripten CMake toolchain modules
#   share/emscripten/
#     src/                   — settings.js, runtime JS, src/lib/*.js, closure-externs/
#     system/                — musl libc, libc++, libc++abi, libunwind, compiler-rt, headers
#     html/                  — shell.html, shell_minimal_runtime.html
#     cmake/                 — CMake toolchain modules
#     tools/native_sigs.py   — signature data table (parsed in Pure Lean)
#     tools/ports/<p>/*.h    — non-Python port config headers (zero .py scripts!)
#
# Usage:
#   bash scripts/bundle-dist.sh [PREFIX] [--with-cache] [--emscripten-assets DIR]
# =============================================================================
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PREFIX="$ROOT_DIR/dist"
ASSETS_SRC="${EMSCRIPTEN_ROOT:-/home/antigravity/.emsdk/upstream/emscripten}"
WITH_CACHE=0

while [ $# -gt 0 ]; do
  case "$1" in
    --with-cache)
      WITH_CACHE=1
      shift
      ;;
    --emscripten-assets)
      ASSETS_SRC="$2"
      shift 2
      ;;
    --help|-h)
      echo "usage: $0 [PREFIX] [--with-cache] [--emscripten-assets DIR]"
      exit 0
      ;;
    *)
      PREFIX="$1"
      shift
      ;;
  esac
done

BIN_SRC="$ROOT_DIR/.lake/build/bin/lean-emscripten"
if [ ! -x "$BIN_SRC" ]; then
  echo "error: $BIN_SRC not found; run 'lake build lean-emscripten' first" >&2
  exit 1
fi
if [ ! -d "$ASSETS_SRC/src" ] || [ ! -d "$ASSETS_SRC/system" ]; then
  echo "error: Emscripten runtime assets (src/, system/) not found at $ASSETS_SRC" >&2
  exit 1
fi

echo "Bundling standalone lean-emscripten distribution into $PREFIX ..."
rm -rf "$PREFIX"
mkdir -p "$PREFIX/bin" "$PREFIX/cmake" "$PREFIX/share/emscripten/tools/ports"

# 1. Native Lean binary + all 23 POSIX and Windows (.cmd) wrappers
cp -f "$BIN_SRC" "$PREFIX/bin/lean-emscripten"
chmod +x "$PREFIX/bin/lean-emscripten"
bash "$ROOT_DIR/scripts/install-bins.sh" \
  --standalone \
  --windows \
  --bin-dir "$PREFIX/bin" \
  --bin-target "$PREFIX/bin/lean-emscripten"

# 2. Self-contained CMake toolchain modules
cp -a "$ROOT_DIR/cmake/." "$PREFIX/cmake/"
mkdir -p "$PREFIX/share/emscripten/cmake"
cp -a "$ROOT_DIR/cmake/." "$PREFIX/share/emscripten/cmake/"

# 3. Runtime JS, C/C++ standard library sources, HTML shells, version marker, and data tables (ZERO Python scripts!)
cp -a "$ASSETS_SRC/src" "$PREFIX/share/emscripten/src"
cp -a "$ASSETS_SRC/system" "$PREFIX/share/emscripten/system"
cp -a "$ASSETS_SRC/html" "$PREFIX/share/emscripten/html"
if [ -f "$ASSETS_SRC/emscripten-version.txt" ]; then
  cp -f "$ASSETS_SRC/emscripten-version.txt" "$PREFIX/share/emscripten/emscripten-version.txt"
fi
if [ -f "$ASSETS_SRC/media/powered_by_logo_shell.png" ]; then
  mkdir -p "$PREFIX/share/emscripten/media"
  cp -f "$ASSETS_SRC/media/powered_by_logo_shell.png" "$PREFIX/share/emscripten/media/powered_by_logo_shell.png"
fi
if [ -f "$ASSETS_SRC/tools/native_sigs.py" ]; then
  cp -f "$ASSETS_SRC/tools/native_sigs.py" "$PREFIX/share/emscripten/tools/native_sigs.py"
fi

# Copy only non-Python port header/config assets (jconfig.h, pnglibconf.h, zconf.h, etc.)
if [ -d "$ASSETS_SRC/tools/ports" ]; then
  while IFS= read -r rel; do
    dest="$PREFIX/share/emscripten/tools/ports/$rel"
    mkdir -p "$(dirname "$dest")"
    cp -f "$ASSETS_SRC/tools/ports/$rel" "$dest"
  done < <(cd "$ASSETS_SRC/tools/ports" && find . -type f ! -name '*.py' ! -path '*/__pycache__/*' | sed 's|^\./||')
fi

# Optional: copy prebuilt sysroot cache for instant cold-start compilation
if [ "$WITH_CACHE" -eq 1 ] && [ -d "$ASSETS_SRC/cache/sysroot" ]; then
  mkdir -p "$PREFIX/share/emscripten/cache"
  cp -a "$ASSETS_SRC/cache/sysroot" "$PREFIX/share/emscripten/cache/sysroot"
  if [ -f "$ASSETS_SRC/cache/sysroot_install.stamp" ]; then
    cp -f "$ASSETS_SRC/cache/sysroot_install.stamp" "$PREFIX/share/emscripten/cache/sysroot_install.stamp"
  fi
fi

echo "Standalone distribution ready at $PREFIX"
echo "  Binary + wrappers: $PREFIX/bin (23 POSIX + 23 Windows .cmd)"
echo "  Runtime assets:    $PREFIX/share/emscripten"
echo "  CMake toolchain:   $PREFIX/cmake/Modules/Platform/Emscripten.cmake"
