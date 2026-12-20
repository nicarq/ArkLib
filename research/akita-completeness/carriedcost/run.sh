#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-carriedcost.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$root/columnlaw/sparse"
nice -n 15 "${PYTHON:-python3}" -B "$root/lowcost/tariffs.py" "$work/prices.json" > "$work/tariffs.log"
diff -u "$root/lowcost/tariffs.log" "$work/tariffs.log"
echo "Matched the original response tariff"
export PYTHONPATH="$root/fullcost:$root"
nice -n 15 "${PYTHON:-python3}" -B "$here/verify.py" "$work/prices.json" > "$work/verify.log"
diff -u "$here/verify.log" "$work/verify.log"
echo "Matched all eight price pairs and the reverse integrations"
scratch="$work"
cd "$scratch"
packages=$(cd "${MATHLIB_PACKAGES:-$here/../../../.lake/packages}" && pwd)
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
"$lean" --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$scratch"
for dir in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
for file in CarryEnergy CarryEnergyAudit; do
    cp "$here/$file.lean" .
    if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom)([^[:alnum:]_]|$)' "$file.lean"; then
        exit 1
    fi
    nice -n 14 "$lean" -j2 -DautoImplicit=false -DwarningAsError=true -o "$file.olean" "$file.lean" > "$file.out" || { cat "$file.out"; exit 1; }
    echo "Checked $file"
done
diff -u "$here/carry_axioms.log" CarryEnergyAudit.out
test "$(grep -c 'depends on axioms' CarryEnergyAudit.out)" -eq 5
test "$(grep -c '^theorem ' CarryEnergy.lean)" -eq 5
echo 'Matched all five axiom reports'
