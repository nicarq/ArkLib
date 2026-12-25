#!/bin/bash
# devcheck.sh <Name>: compiles dev/<Name>.lean to dev/<Name>.olean against the earlier dev files.
set -u
cd "$(dirname "$0")/dev"
packages=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
LEAN_PATH="$PWD:$packages/mathlib/.lake/build/lib/lean"
for d in "$packages"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
export LEAN_PATH
"$lean" -j2 -DwarningAsError=true -o "$1.olean" "$1.lean"
echo "exit $?"
