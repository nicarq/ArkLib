#!/bin/bash
set -euo pipefail
umask 077
unset PYTHONOPTIMIZE
ulimit -c 0
here=$(cd "$(dirname "$0")" && pwd)
export SRC=$(cd "${SRC:-$here/..}" && pwd)
export FEW=$(cd "${FEW:-$SRC/fewlanes}" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-two.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export TARIFF="$work/prices.json"
"${PYTHON:-python3}" -B "$here/controls_two.py" > "$work/controls_two.log"
diff -u "$here/controls_two.log" "$work/controls_two.log"
cd "$SRC/columnlaw/sparse"
nice -n 15 "${PYTHON:-python3}" -B "$SRC/lowcost/tariffs.py" "$TARIFF" > "$work/tariff.log"
diff -u "$SRC/lowcost/tariffs.log" "$work/tariff.log"
nice -n 15 "${PYTHON:-python3}" -B "$here/prices_two.py" > "$work/prices_two.log"
diff -u "$here/prices_two.log" "$work/prices_two.log"
"${PYTHON:-python3}" -B "$here/combine.py" > "$work/combine.log"
diff -u "$here/combine.log" "$work/combine.log"
echo "Matched the slope counts, controls, incidences and original tariff prices"
cd "$work"
packages=$(cd "${MATHLIB_PACKAGES:-$SRC/../../.lake/packages}" && pwd)
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
"$lean" --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$work"
for dir in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
for file in LanePair LanePairAudit; do
    cp "$here/$file.lean" .
    if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom)([^[:alnum:]_]|$)' "$file.lean"; then
        exit 1
    fi
    nice -n 14 "$lean" -j2 -DautoImplicit=false -DwarningAsError=true -o "$file.olean" "$file.lean" > "$file.out" || { cat "$file.out"; exit 1; }
    echo "Checked $file"
done
diff -u "$here/axioms.log" LanePairAudit.out
test "$(grep -c 'depends on axioms' LanePairAudit.out)" -eq 5
test "$(grep -c '^theorem ' LanePair.lean)" -eq 5
echo 'Matched all five axiom reports'
