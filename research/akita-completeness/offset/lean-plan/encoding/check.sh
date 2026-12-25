#!/bin/bash
# Builds a prefix of the parts into a scratch file and checks it. FAST=1 skips the long kernel
# evaluation and allows warnings; it is for editing only.
set -u
cd "$(dirname "$0")"
OUT="$PWD/Scratch.lean" bash build.sh "${1:-99}"
packages=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages
start=$(date +%s)
if [ "${FAST:-0}" = 1 ]; then
  python3 -I - <<'PY'
s = open('Scratch.lean').read()
a = "theorem Fsum_eq : Fsum (2 ^ 203) (2 ^ 1421) 513 31 7 = FsumVal := by decide +kernel"
assert s.count(a) == 1
open('Scratch.lean', 'w').write(s.replace(a, a.replace("decide +kernel", "sorry")))
PY
  export LEAN_PATH="$packages/mathlib/.lake/build/lib/lean"
  for d in "$packages"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
  "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" -j2 Scratch.lean 2>&1 | grep -v "declaration uses 'sorry'" | head -${2:-60}
else
  cd ../../..
  MATHLIB_PACKAGES=$packages bash lean-check.sh offset/lean-plan/encoding/Scratch.lean 2>&1 | head -${2:-60}
fi
echo "exit ${PIPESTATUS[0]} wall $(( $(date +%s) - start )) s"
