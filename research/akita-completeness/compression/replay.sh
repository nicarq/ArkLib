#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
bash selection/replay.sh
echo "Comparing nonzero compression replays and setup projections."
python3 -B compression/reconstruct.py | diff -u compression/trace.json -
python3 -B compression/conditions.py | diff -u compression/bounds.json -
python3 -B compression/test_compression.py
bash lean-check.sh compression/Decouple.lean
echo "PASS. Shared setup, adaptive images and compression."
