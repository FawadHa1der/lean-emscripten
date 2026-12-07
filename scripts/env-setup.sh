#!/usr/bin/env bash
set -euo pipefail

LEAN_TOOLCHAIN="${LEAN_TOOLCHAIN:-leanprover/lean4:v4.36.0}"
EMSDK_VERSION="${EMSDK_VERSION:-7.0.3}"
EMSDK_DIR="${EMSDK_DIR:-$HOME/.emsdk}"

# 1. Strip non-interactive early-return guard from ~/.bashrc so BASH_ENV exports apply.
if [ -f "$HOME/.bashrc" ]; then
  sed -i '/case \$- in/,/esac/d' "$HOME/.bashrc" 2>/dev/null || true
else
  touch "$HOME/.bashrc"
fi

add_bashrc_line() {
  local line="$1"
  grep -qxF "$line" "$HOME/.bashrc" || echo "$line" >> "$HOME/.bashrc"
}

# 2. Install system packages needed for Lean and WebAssembly/Emscripten development.
MISSING_PKGS=()
for pkg in lld wabt libuv1-dev ccache pkg-config; do
  if ! dpkg-query -W -f='${Status}' "$pkg" 2>/dev/null | grep -q "install ok installed"; then
    MISSING_PKGS+=("$pkg")
  fi
done
if [ "${#MISSING_PKGS[@]}" -gt 0 ]; then
  sudo DEBIAN_FRONTEND=noninteractive apt-get update -qq
  sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -qq "${MISSING_PKGS[@]}"
fi

# 3. Install elan and the pinned Lean 4 toolchain.
if [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain "$LEAN_TOOLCHAIN"
fi
export PATH="$HOME/.elan/bin:$PATH"
if ! elan toolchain list | grep -qF "${LEAN_TOOLCHAIN#leanprover/lean4:}"; then
  elan toolchain install "$LEAN_TOOLCHAIN"
fi
elan default "$LEAN_TOOLCHAIN" >/dev/null

# 4. Install upstream emsdk (LLVM/Clang + wasm-ld + Binaryen + Emscripten reference).
if [ ! -d "$EMSDK_DIR/.git" ]; then
  git clone --depth 1 https://github.com/emscripten-core/emsdk.git "$EMSDK_DIR"
fi
if [ ! -x "$EMSDK_DIR/upstream/emscripten/emcc" ]; then
  "$EMSDK_DIR/emsdk" install "$EMSDK_VERSION"
  "$EMSDK_DIR/emsdk" activate "$EMSDK_VERSION"
fi

EMSDK_NODE_BIN="$(ls -1 "$EMSDK_DIR"/node/*/bin/node 2>/dev/null | head -n 1 || true)"

# 5. Persist environment exports idempotently in ~/.bashrc.
add_bashrc_line 'export PATH="$HOME/.elan/bin:$HOME/.emsdk:$HOME/.emsdk/upstream/emscripten:$PATH"'
add_bashrc_line 'export EMSDK="$HOME/.emsdk"'
add_bashrc_line 'export EMSCRIPTEN_ROOT="$HOME/.emsdk/upstream/emscripten"'
add_bashrc_line 'export EM_LLVM_ROOT="$HOME/.emsdk/upstream/bin"'
add_bashrc_line 'export EM_BINARYEN_ROOT="$HOME/.emsdk/upstream"'
if [ -n "$EMSDK_NODE_BIN" ]; then
  add_bashrc_line "export EMSDK_NODE=\"$EMSDK_NODE_BIN\""
fi

echo "Environment ready:"
echo "  lean:     $(lean --version)"
echo "  lake:     $(lake --version)"
echo "  emcc:     $("$EMSDK_DIR/upstream/emscripten/emcc" --version | head -n 1)"
echo "  clang:    $("$EMSDK_DIR/upstream/bin/clang" --version | head -n 1)"
echo "  wasm-opt: $("$EMSDK_DIR/upstream/bin/wasm-opt" --version | head -n 1)"
