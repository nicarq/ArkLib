#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
export SRC=$(cd "${SRC:-$here/..}" && pwd)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-wide.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
cd "$SRC/columnlaw/sparse"
export TARIFF="$scratch/tariff.json"
nice -n 15 "${PYTHON:-python3}" -B "$SRC/lowcost/tariffs.py" "$TARIFF" > "$scratch/tariffs.log"
diff -u "$SRC/lowcost/tariffs.log" "$scratch/tariffs.log"
for file in rank check16 cycle53 width88 joint wider wide_control; do
    nice -n 15 "${PYTHON:-python3}" -B "$here/$file.py" > "$scratch/$file.log"
    diff -u "$here/$file.log" "$scratch/$file.log"
    echo "Matched $file.log"
done
