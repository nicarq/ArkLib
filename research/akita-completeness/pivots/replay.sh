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
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-windows.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B "$here/../reach/prepare.py" "$work" "$cache" "$@"
cd "$work"
export LEAN_PATH="$PWD:$packages/mathlib/.lake/build/lib/lean"
for path in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$path"
done
cp "$here"/*.lean .
for src in OAI/Combinatorics/BalancedRyser/Probability/ConditionalMGFStep \
    OAI/Combinatorics/Ryser/Probability/Finite OAI/Combinatorics/Ryser/Probability/Product \
    Price FiniteInput Staircase Aligned Retained Grid Pivots Windows Fresh Compression Pair Moments Admission Audit; do
    nice -n 14 "$lean" -j2 -DwarningAsError=true -o "$src.olean" "$src.lean" > "$src.out" || {
        cat "$src.out"
        exit 1
    }
done
diff -u "$here/axioms.log" Audit.out
python3 -B "$here/verify.py"
python3 -B "$here/pair_checks.py"
python3 -B "$here/windows.py" > windows
python3 -B "$here/../reference/model.py"
c++ -I. -O3 -std=c++17 -Wall -Wextra -Werror "$here/exercise.cpp" -o exercise
nice -n 13 ./exercise > fixtures.log
diff -u "$here/fixtures.log" fixtures.log
cat fixtures.log
