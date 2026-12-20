#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-middlepartial.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$root/columnlaw/sparse"
"${PYTHON:-python3}" -B "$root/lowcost/tariffs.py" "$work/prices.json" > "$work/tariffs.log"
diff -u "$root/lowcost/tariffs.log" "$work/tariffs.log"
echo "Matched the fixed 73,231-byte tariff"
cd "$here"
export PYTHONPATH="$root/middlecost:$root/mixedcost:$root/highcost:$root/lowcost"
for file in exact thresholds controls; do
    nice -n 15 "${PYTHON:-python3}" -B "$file.py" "$work/prices.json" > "$work/$file.log"
    diff -u "$file.log" "$work/$file.log"
    echo "Matched $file.log"
done
