#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
export SRC=$(cd "${SRC:-$here/..}" && pwd)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-sparse.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
cd "$SRC/columnlaw/sparse"
export TARIFF="$scratch/prices.json"
nice -n 15 "${PYTHON:-python3}" -B "$SRC/lowcost/tariffs.py" "$TARIFF" > "$scratch/tariff.log"
diff -u "$SRC/lowcost/tariffs.log" "$scratch/tariff.log"
for file in sources controls replay; do
    nice -n 15 "${PYTHON:-python3}" -B "$here/$file.py" | diff -u "$here/$file.log" -
    echo "Matched $file.log"
done
cd "$scratch"
packages=$(cd "${MATHLIB_PACKAGES:-$SRC/../../.lake/packages}" && pwd)
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
"$lean" --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$scratch"
for dir in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
for file in SingleSide SingleSideAudit; do
    cp "$here/$file.lean" .
    if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom)([^[:alnum:]_]|$)' "$file.lean"; then
        exit 1
    fi
    nice -n 14 "$lean" -j2 -DautoImplicit=false -DwarningAsError=true -o "$file.olean" "$file.lean" > "$file.out" || { cat "$file.out"; exit 1; }
    echo "Checked $file"
done
diff -u "$here/axioms.log" SingleSideAudit.out
test "$(grep -c 'depends on axioms' SingleSideAudit.out)" -eq 6
test "$(grep -c '^theorem ' SingleSide.lean)" -eq 6
echo 'Matched all six axiom reports'
