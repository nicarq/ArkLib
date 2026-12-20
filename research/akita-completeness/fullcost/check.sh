#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-fullcost.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$src/../columnlaw/sparse"
nice -n 15 "${PYTHON:-python3}" -B "$src/../lowcost/tariffs.py" "$work/prices.json" > "$work/tariffs.log"
diff -u "$src/../lowcost/tariffs.log" "$work/tariffs.log"
echo "Matched the original response tariff"
for item in placements independent price; do
    nice -n 15 "${PYTHON:-python3}" -B "$src/$item.py" "$work/prices.json" > "$work/$item.log"
    diff -u "$src/$item.log" "$work/$item.log"
    echo "Matched $item.log"
done
