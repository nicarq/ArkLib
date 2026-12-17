#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
bash joint/replay.sh
echo "Checking rank/bounds.json"
python3 -B rank/check.py | diff -u rank/bounds.json -
python3 -B rank/support_only.py | diff -u rank/support_only.json -
python3 -B rank/test_rank.py
bash lean-check.sh rank/Rank.lean
echo "PASS. Reduced randomness, signed supports and repeated rows."
