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
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-row.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"

"$lean" --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$work"
for dir in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
for item in sharedtail/SharedTail freshrow/FreshRow freshrow/Audit; do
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
test "$(grep -c 'depends on axioms' Audit.out)" -eq 15
test "$(grep -h '^theorem ' FreshRow.lean | wc -l | tr -d ' ')" -eq 14

cd "$src/columnlaw/sparse"
for item in bounds controls; do
    nice -n 15 "$python_command" -B "$here/$item.py" > "$work/$item.log"
    diff -u "$here/$item.log" "$work/$item.log"
    echo "Matched $item.log"
done
