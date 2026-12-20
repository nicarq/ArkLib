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
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-frequencies.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"

"$lean" --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$work"
for dir in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
for item in frequencies/Chord frequencies/Audit; do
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
test "$(grep -c 'depends on axioms' Audit.out)" -eq 4
test "$(grep -h '^theorem ' Chord.lean | wc -l | tr -d ' ')" -eq 4

"${CXX:-c++}" -std=c++17 -pthread -O3 -Wall -Wextra -Werror "$here/mass.cpp" -o mass
for stage in controls spectrum; do
    nice -n 15 "$python_command" -B "$here/$stage.py" > "$work/$stage.log"
    diff -u "$here/$stage.log" "$work/$stage.log"
    echo "Matched $stage.log"
done

cd "$src/columnlaw/sparse"
nice -n 15 "$python_command" -B "$here/prices.py" > "$work/prices.log"
diff -u "$here/prices.log" "$work/prices.log"
echo "Matched prices.log"
