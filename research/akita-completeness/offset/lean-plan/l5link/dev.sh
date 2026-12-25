#!/bin/bash
# Development helper. `bash dev.sh prelude` compiles the restated blocks to
# /tmp/l5link/L5Prelude.olean; `bash dev.sh partN_name` compiles that part against the prelude and
# the parts before it, writing /tmp/l5link/<part>.olean.
set -u
cd "$(dirname "$0")"
out=/tmp/l5link
mkdir -p "$out"
packages=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
export LEAN_PATH="$out:$packages/mathlib/.lake/build/lib/lean"
for d in "$packages"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
start=$(date +%s)
if [ "$1" = prelude ]; then
  bash build.sh prelude > "$out/L5Prelude.lean" || exit 1
  (cd "$out" && "$lean" -j2 -DwarningAsError=true -o "$out/L5Prelude.olean" L5Prelude.lean)
else
  prev=L5Prelude
  for p in part[1-8]*.lean; do
    name=${p%.lean}
    [ "$name" = "$1" ] && break
    prev=$name
  done
  { printf 'import %s\n\nopen Finset\nopen scoped Classical\n\nnoncomputable section\n\n' "$prev"
    cat "$1.lean"; printf '\nend\n'; } > "$out/$1.lean"
  (cd "$out" && "$lean" -j2 -DwarningAsError=true -o "$out/$1.olean" "$1.lean")
fi
echo "exit $?, wall $(( $(date +%s) - start )) s"
