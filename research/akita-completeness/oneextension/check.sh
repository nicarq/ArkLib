#!/bin/bash
set -euo pipefail
umask 077
unset PYTHONOPTIMIZE
ulimit -c 0
here=$(cd "$(dirname "$0")" && pwd)
export SRC=$(cd "${SRC:-$here/..}" && pwd)
export FEW=$(cd "${FEW:-$SRC/fewlanes}" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-one.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export TARIFF="$work/tariff.json"
cd "$SRC/columnlaw/sparse"
nice -n 15 "${PYTHON:-python3}" -B "$SRC/lowcost/tariffs.py" "$TARIFF" > "$work/tariffs.log"
diff -u "$SRC/lowcost/tariffs.log" "$work/tariffs.log"
for file in spectrum_one incidence_one prices_one combine controls_one; do
    nice -n 15 "${PYTHON:-python3}" -B "$here/$file.py" > "$work/$file.log"
    diff -u "$here/$file.log" "$work/$file.log"
    echo "Matched $file.log"
done
cd "$work"
packages=$(cd "${MATHLIB_PACKAGES:-$SRC/../../.lake/packages}" && pwd)
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
"$lean" --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$work"
for dir in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
for file in SortedCap SortedCapAudit; do
    cp "$here/$file.lean" .
    if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom)([^[:alnum:]_]|$)' "$file.lean"; then
        exit 1
    fi
    nice -n 14 "$lean" -j2 -DautoImplicit=false -DwarningAsError=true -o "$file.olean" "$file.lean" > "$file.out" || { cat "$file.out"; exit 1; }
    echo "Checked $file"
done
diff -u "$here/axioms.log" SortedCapAudit.out
test "$(grep -c 'depends on axioms' SortedCapAudit.out)" -eq 4
test "$(grep -c '^theorem ' SortedCap.lean)" -eq 4
echo 'Matched all four axiom reports'
