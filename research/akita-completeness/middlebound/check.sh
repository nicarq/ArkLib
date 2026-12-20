#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$here/.." && pwd)
packages=$(cd "${MATHLIB_PACKAGES:-$src/../../.lake/packages}" && pwd)
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
python_command=${PYTHON:-python3}
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-middle.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"

"$lean" --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$work"
for dir in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
for item in harmonics/Harmonic middlebound/Avoidance middlebound/Middle middlebound/Audit; do
    name=${item##*/}
    cp "$src/$item.lean" .
    if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom)([^[:alnum:]_]|$)' "$name.lean"; then
        exit 1
    fi
    nice -n 15 "$lean" -j2 -DautoImplicit=false -DwarningAsError=true -o "$name.olean" \
        "$name.lean" > "$name.out" || { cat "$name.out"; exit 1; }
    echo "Checked $name"
done
diff -u "$here/axioms.log" Audit.out
test "$(grep -c 'depends on axioms' Audit.out)" -eq 16
test "$(grep -h '^theorem ' Avoidance.lean Middle.lean | wc -l | tr -d ' ')" -eq 11
"${CXX:-c++}" -std=c++20 -O3 -Wall -Wextra -Werror "$here/pairs.cpp" -o pairs

nice -n 15 "$python_command" -B "$here/envelopes.py" > envelopes.log
nice -n 15 "$python_command" -B "$here/crosscheck.py" "$work/pairs" > control.log
nice -n 15 "$python_command" -B "$here/replay.py" "$work/pairs" > replay.log
for item in envelopes control replay; do
    diff -u "$here/$item.log" "$item.log"
    echo "Matched $item.log"
done
if [ "$#" -eq 1 ]; then
    "$python_command" -B "$here/records.py" "$1" selected.bin.xz > sources.log
    diff -u "$here/sources.log" sources.log
    cmp "$here/selected.bin.xz" selected.bin.xz
    echo "Matched staged inputs"
fi
