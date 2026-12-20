#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-highcost.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$here/../columnlaw/sparse"
nice -n 15 "${PYTHON:-python3}" -B "$here/../lowcost/tariffs.py" "$work/prices.json" > "$work/tariffs.log"
diff -u "$here/../lowcost/tariffs.log" "$work/tariffs.log"
echo 'Matched the original response tariff'
for stage in high combined low_checks sharper control; do
    nice -n 15 "${PYTHON:-python3}" -B "$here/$stage.py" "$work/prices.json" > "$work/$stage.log"
    diff -u "$here/$stage.log" "$work/$stage.log"
    echo "Matched $stage.log"
done
