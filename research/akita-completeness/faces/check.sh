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
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-faces.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"

"$lean" --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$work"
for dir in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
for item in residualrank/Derivative faces/Directions faces/Audit; do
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
test "$(grep -c 'depends on axioms' Audit.out)" -eq 7
test "$(grep -h '^theorem ' Directions.lean | wc -l | tr -d ' ')" -eq 7

case $# in
    0)
        "${CXX:-c++}" -std=c++17 -pthread -O3 -Wall -Wextra -Werror "$here/faces.cpp" -o faces
        nice -n 15 ./faces > "$work/faces.log"
        diff -u "$here/faces.log" "$work/faces.log"
        echo "Matched all five face counts"
        ;;
    1)
        test "$1" = "--from-counts"
        echo "Using recorded face counts"
        ;;
    *) exit 2 ;;
esac

for stage in controls bounds; do
    nice -n 15 "$python_command" -B "$here/$stage.py" > "$work/$stage.log"
    diff -u "$here/$stage.log" "$work/$stage.log"
    echo "Matched $stage.log"
done

cd "$src/columnlaw/sparse"
nice -n 15 "$python_command" -B "$here/price.py" > "$work/price.log"
diff -u "$here/price.log" "$work/price.log"
echo "Matched price.log"
