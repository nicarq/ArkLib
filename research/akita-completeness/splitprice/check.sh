#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
export SRC=$(cd "${SRC:-$here/..}" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/splitprice.XXXXXXXX")
trap 'rm -f "$work"/{tariff.log,prices.json,split.log,control.log}; rmdir "$work"' EXIT
export TARIFF="$work/prices.json"
cd "$SRC/columnlaw/sparse"
"${PYTHON:-python3}" -B "$SRC/lowcost/tariffs.py" "$TARIFF" > "$work/tariff.log"
diff -u "$SRC/lowcost/tariffs.log" "$work/tariff.log"
for script in split control; do
    "${PYTHON:-python3}" -B "$here/$script.py" > "$work/$script.log"
    diff -u "$here/$script.log" "$work/$script.log"
    echo "Matched $script.log"
done
