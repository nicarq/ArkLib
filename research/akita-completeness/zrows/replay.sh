#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
bash seven/replay.sh
python3 -B zrows/rank_grid.py | diff -u zrows/rank.json -
python3 -B zrows/repair.py | diff -u zrows/repaired.json -
python3 -B zrows/eight.py | diff -u zrows/bounds.json -
python3 -B zrows/test_edges.py
bash lean-check.sh zrows/Edges.lean
echo 'PASS. Row-8 seed correction, edge images, partial-opening and energy checks.'
