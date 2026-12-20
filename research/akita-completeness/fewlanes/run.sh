#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
export SRC=$(cd "${SRC:-$here/..}" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-lanes.XXXXXXXX")
trap 'rm -f "$work/prices.json" "$work/tariff.log" "$work/replay.log" "$work/lane_tests.log" "$work/rank_two.log"; rmdir "$work"' EXIT
export TARIFF="$work/prices.json"
"${PYTHON:-python3}" -B "$here/lane_tests.py" > "$work/lane_tests.log"
diff -u "$here/lane_tests.log" "$work/lane_tests.log"
"${PYTHON:-python3}" -B "$here/rank_two.py" > "$work/rank_two.log"
diff -u "$here/rank_two.log" "$work/rank_two.log"
cd "$SRC/columnlaw/sparse"
nice -n 15 "${PYTHON:-python3}" -B "$SRC/lowcost/tariffs.py" "$TARIFF" > "$work/tariff.log"
diff -u "$SRC/lowcost/tariffs.log" "$work/tariff.log"
nice -n 15 "${PYTHON:-python3}" -B "$here/replay.py" > "$work/replay.log"
diff -u "$here/replay.log" "$work/replay.log"
echo "Matched all rates, moment bounds, placements and reverse integrations"
