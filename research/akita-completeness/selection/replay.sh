#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
bash extension/replay.sh
for unit in law reached distances tail; do
  echo "Checking selection/$unit.json"
  python3 -B "selection/$unit.py" | diff -u "selection/$unit.json" -
done
python3 -B selection/test_selection.py
bash lean-check.sh selection/Selected.lean
echo "PASS. Selection and conditional transition checks."
