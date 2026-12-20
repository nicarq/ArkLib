#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
export SRC=$(cd "${SRC:-$here/..}" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-fiveactive.XXXXXXXX")
trap 'rm "$work/prices.json" "$work/tariff.log" "$work/audit.log" 2>/dev/null || true; rmdir "$work"' EXIT
export TARIFF="$work/prices.json"
cd "$SRC/columnlaw/sparse"
nice -n 15 "${PYTHON:-python3}" -B "$SRC/lowcost/tariffs.py" "$TARIFF" > "$work/tariff.log"
diff -u "$SRC/lowcost/tariffs.log" "$work/tariff.log"
nice -n 15 "${PYTHON:-python3}" -B "$here/audit.py" > "$work/audit.log"
diff -u "$here/audit.log" "$work/audit.log"
echo "Matched all prices, projections, signs, placements and reverse integrations"
