#!/bin/bash
set -eu
cd "$(dirname "$0")"
packages=${MATHLIB_PACKAGES:-"$PWD/../arklib-handoff/ArkLib/.lake/packages"}
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
test -f "$packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
export LEAN_PATH="$packages/mathlib/.lake/build/lib/lean"
for d in "$packages"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
"$lean" --version
"$lean" -j2 -DwarningAsError=true "${1:-Covariance.lean}"
