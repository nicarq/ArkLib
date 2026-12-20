#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$here/.." && pwd)
packages=$(cd "${MATHLIB_PACKAGES:-$src/../../.lake/packages}" && pwd)
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-pointcost.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$here"
for test in all_openings opening_controls projected_slots projected_controls empty_slot; do
    nice -n 15 "${PYTHON:-python3}" -B "$test.py" "$src" > "$work/$test.log"
    diff -u "$test.log" "$work/$test.log"
    echo "Matched $test.log"
done
"${CXX:-c++}" -std=c++17 -O2 -I"$src" -Wall -Wextra -Werror point.cpp -o "$work/point"
cd "$work"
"${PYTHON:-python3}" -B -c 'from pathlib import Path; Path("points").write_bytes(bytes(100*4*4))'
nice -n 15 ./point > point.log
diff -u "$here/point.log" point.log
echo 'Matched the two binary energy changes in point.log'

"$lean" --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$work"
for dir in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
for item in pointcost/PooledOpenings pointcost/Audit; do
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
test "$(grep -c 'depends on axioms' Audit.out)" -eq 6
test "$(grep -h '^theorem ' PooledOpenings.lean | wc -l | tr -d ' ')" -eq 6
