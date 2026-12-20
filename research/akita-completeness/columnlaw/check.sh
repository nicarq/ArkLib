#!/bin/bash
set -euo pipefail
umask 077
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")/.."
python_command=${PYTHON:-python3}
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-columns.XXXXXXXX")
trap 'rm -rf "$work"' EXIT

check_log() {
    "$python_command" -B "$1.py" > "$work/out"
    diff -u "$1.log" "$work/out"
    echo "Matched $1.log"
}

bash columnlaw/budget/lean/check-lean.sh
bash l4scope/planes/check-lean.sh
for check in directl3/spectral score/controls l4scope/planes/charge l4scope/planes/checks \
    columnlaw/rowhash/counts columnlaw/respcol/rows columnlaw/respcol/columns \
    columnlaw/respcol/family columnlaw/respcol/average columnlaw/eqweights/fullsize; do
    check_log "$check"
done
"$python_command" -B columnlaw/exact/lowfourth.py > "$work/mod4"
"$python_command" -B columnlaw/exact/lowfourth8.py > "$work/mod8"
"$python_command" -B columnlaw/exact/charge.py --saved --ideal > "$work/table.tsv"
diff -u columnlaw/exact/table.tsv "$work/table.tsv"
awk -F '\t' 'NR>1 {n++; pass+=($7=="yes")} END {print pass " of " n " entries clear 1492 ppm"}' "$work/table.tsv"
