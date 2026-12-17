#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
bash trio/replay.sh
python3 -B nine/four.py | diff -u nine/bounds.json -
python3 -B nine/reference.py | diff -u nine/reference.json -
python3 -B nine/test_four.py
bash lean-check.sh nine/Suffix.lean
echo 'PASS. Four-row comparison, suffix leakage and residual model arithmetic.'
