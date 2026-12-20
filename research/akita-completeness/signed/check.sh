#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-signed.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$here/../columnlaw/sparse"
nice -n 15 "${PYTHON:-python3}" -B "$here/../lowcost/tariffs.py" "$work/prices.json" > "$work/tariffs.log"
diff -u "$here/../lowcost/tariffs.log" "$work/tariffs.log"
echo 'Matched the original response tariff'
cd "$here"
for stage in repair taps witness replay; do
    nice -n 15 "${PYTHON:-python3}" -B "$here/$stage.py" > "$work/$stage.log"
    diff -u "$here/$stage.log" "$work/$stage.log"
    echo "Matched $stage.log"
done
"${CXX:-c++}" -I "$here/.." -std=c++17 -O2 probes.cpp -o "$work/probes"
"$work/probes" > "$work/probes.log"
diff -u "$here/probes.log" "$work/probes.log"
echo 'Matched probes.log'
cd "$here/../columnlaw/sparse"
for stage in quote control; do
    nice -n 15 "${PYTHON:-python3}" -B "$here/$stage.py" "$work/prices.json" > "$work/$stage.log"
    diff -u "$here/$stage.log" "$work/$stage.log"
    echo "Matched $stage.log"
done
cd "$work"
packages=$(cd "${MATHLIB_PACKAGES:-$here/../../../.lake/packages}" && pwd)
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
"$lean" --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$work"
for dir in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
cp "$here/../jointcost/Majorization.lean" "$here/../jointcost/Tariff.lean" .
cp "$here"/Image*.lean .
for file in Majorization Tariff ImageTariff ImageAcceptance ImageAudit; do
    if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom)([^[:alnum:]_]|$)' "$file.lean"; then
        exit 1
    fi
    nice -n 14 "$lean" -j2 -DautoImplicit=false -DwarningAsError=true -o "$file.olean" "$file.lean" > "$file.out" || { cat "$file.out"; exit 1; }
    echo "Checked $file"
done
cat ImageAudit.out > axioms.log
diff -u "$here/axioms.log" axioms.log
test "$(grep -c 'depends on axioms' axioms.log)" -eq 4
test "$(grep -hE '^(theorem|noncomputable def) ' ImageTariff.lean | wc -l | tr -d ' ')" -eq 4
echo 'Matched all four axiom reports'
