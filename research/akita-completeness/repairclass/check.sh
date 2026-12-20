#!/bin/bash
set -euo pipefail
umask 077
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
ulimit -c 0
for proof in compare replay
do
  "${PYTHON:-python3}" -B "$proof.py" | diff -u "$proof.log" -
done
echo "Verified full-output comparison bounds and controls"

bash check_opening.sh
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-repairclass.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
cd "$here/../columnlaw/sparse"
nice -n 15 "${PYTHON:-python3}" -B "$here/../lowcost/tariffs.py" "$scratch/prices.json" > "$scratch/tariffs.log"
diff -u "$here/../lowcost/tariffs.log" "$scratch/tariffs.log"
echo 'Matched the original response tariff'
for name in reserve reserve_control; do
    nice -n 15 "${PYTHON:-python3}" -B "$here/$name.py" "$scratch/prices.json" > "$scratch/$name.log"
    diff -u "$here/$name.log" "$scratch/$name.log"
    echo "Matched $name.log"
done
cd "$scratch"
packages=$(cd "${MATHLIB_PACKAGES:-$here/../../../.lake/packages}" && pwd)
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
"$lean" --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$scratch"
for dir in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
for file in Reserve ReserveAudit; do
    cp "$here/$file.lean" .
    if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom)([^[:alnum:]_]|$)' "$file.lean"; then
        exit 1
    fi
    nice -n 14 "$lean" -j2 -DautoImplicit=false -DwarningAsError=true -o "$file.olean" "$file.lean" > "$file.out" || { cat "$file.out"; exit 1; }
    echo "Checked $file"
done
diff -u "$here/reserve_axioms.log" ReserveAudit.out
test "$(grep -c 'depends on axioms' ReserveAudit.out)" -eq 4
test "$(grep -c '^theorem ' Reserve.lean)" -eq 4
echo 'Matched all four axiom reports'
