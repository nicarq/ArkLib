#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
if [[ "$#" == 0 ]]; then
    bash zrows/replay.sh
elif [[ "$#" != 1 || "$1" != --local ]]; then
    exit 2
fi
python3 -B midrows/locations.py | diff -u midrows/layout.json -
python3 -B midrows/isolation.py | diff -u midrows/isolation.json -
python3 -B midrows/joint.py | diff -u midrows/bounds.json -
python3 -B midrows/test_nine.py
bash lean-check.sh midrows/Three.lean
echo 'PASS. Slice observations, projected rank counts, digit carries and nine-row energy arithmetic.'
