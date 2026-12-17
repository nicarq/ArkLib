#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
bash rank/replay.sh
echo "Checking placement/bounds.json"
python3 -B placement/certificate.py | diff -u placement/bounds.json -
python3 -B placement/test_placement.py
bash lean-check.sh placement/Placement.lean
echo "PASS. Placement, shared prefix, conditional rank and compression counts."
