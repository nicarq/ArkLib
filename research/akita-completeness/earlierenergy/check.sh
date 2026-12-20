#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-earlierenergy.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$here"
for stage in middle_grid old_cells dense_e1 replay; do
    nice -n 15 "${PYTHON:-python3}" -B "$stage.py" "$work/$stage.tsv" > "$work/$stage.log"
    diff -u "$stage.log" "$work/$stage.log"
    echo "Matched $stage.log"
done
diff -u table.tsv "$work/old_cells.tsv"
diff -u dense.tsv "$work/dense_e1.tsv"
echo 'Matched both grids of 481 probabilities'
