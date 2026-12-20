#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-lowcost.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$src/../columnlaw/sparse"
for item in tariffs source_controls binary_low tailsingle low_charge low_controls; do
    nice -n 15 "${PYTHON:-python3}" -B "$src/$item.py" "$work/prices.json" > "$work/$item.log"
    diff -u "$src/$item.log" "$work/$item.log"
    echo "Matched $item.log"
done
