#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
bash nine/replay.sh
python3 -B seven/geometry.py | diff -u seven/geometry.json -
python3 -B seven/six.py | diff -u seven/bounds.json -
python3 -B seven/reference.py | diff -u seven/reference.json -
python3 -B seven/test_rows.py
bash lean-check.sh seven/Response.lean
echo 'PASS. Response digits, shared formal products, six-row energy arithmetic.'
