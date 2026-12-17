#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
cache=${AKITA_SOURCE_CACHE:-"$here/../aligned/tmp/proof-libraries"}
packages=${MATHLIB_PACKAGES:-"$here/../../../.lake/packages"}
if [[ ! -d "$packages" && -z "${MATHLIB_PACKAGES:-}" ]]; then
    packages="$here/../../arklib-handoff/ArkLib/.lake/packages"
fi
packages=$(cd "$packages" && pwd)
test -f "$packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
"$lean" --version | grep -F 'version 4.36.0,'
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-reach.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B "$here/prepare.py" "$work" "$cache" "$@"
cd "$work"
export LEAN_PATH="$PWD:$packages/mathlib/.lake/build/lib/lean"
for path in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$path"
done
bash "$here/../integrated/build.sh" "$lean" > integrated.log || { cat integrated.log; exit 1; }
for src in Aligned Envelope OAI/Combinatorics/Ryser/Probability/Finite \
    OAI/Combinatorics/Ryser/Probability/Product PaperLib/Probability/Concentration/Cantelli \
    Retained Packing Quadratic Average Selection Reach Sweep; do
    nice -n 14 "$lean" -j2 -DwarningAsError=true -o "$src.olean" "$src.lean" > "$src.out" || {
        cat "$src.out"
        exit 1
    }
done
diff -u "$here/axioms.log" Sweep.out
python3 -B "$here/checks.py" --audit Sweep.lean Sweep.out
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/../aligned/squares.cpp" -o squares
./squares > tails
python3 -B "$here/../integrated/prices.py" tails > prices.jsonl
diff -u "$here/../integrated/prices.jsonl" prices.jsonl
python3 -B "$here/../integrated/tests.py" tails -q
python3 -B "$here/checks.py" --records > six.tsv
diff -u "$here/six.tsv" six.tsv
python3 -B "$here/checks.py" --signed tails > signed.tsv
diff -u "$here/signed.tsv" signed.tsv
python3 -B "$here/checks.py" -v
