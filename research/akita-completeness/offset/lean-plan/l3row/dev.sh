#!/bin/bash
# Development helper: `./dev.sh prelude` compiles the copied blocks to /tmp/l3row/L3RowPrelude.olean;
# `./dev.sh <name>` compiles <name>.lean against the prelude and the earlier parts named in its
# `import` lines, writing /tmp/l3row/<name>.olean.
set -u
cd "$(dirname "$0")"
out=/tmp/l3row
mkdir -p "$out"
packages=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
export LEAN_PATH="$out:$packages/mathlib/.lake/build/lib/lean"
for d in "$packages"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
start=$(date +%s)
if [ "$1" = prelude ]; then
  ./build.sh prelude > "$out/L3RowPrelude.lean"
  (cd "$out" && "$lean" -j2 -DwarningAsError=true -o "$out/L3RowPrelude.olean" L3RowPrelude.lean)
else
  "$lean" -j2 -DwarningAsError=true -o "$out/$1.olean" "$1.lean"
fi
echo "exit $?, wall $(( $(date +%s) - start )) s"
