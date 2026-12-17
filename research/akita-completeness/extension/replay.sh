#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
shasum -a 256 -c refs/sha256.txt
shasum -a 256 -c witness/inputs.sha256
rustc --version
python3 --version
python3 -B independent/audit.py | diff -u independent/verified.json -
echo "PASS. Independent Rust replay and L4 moment inequalities."
python3 -B extension/bounds.py | diff -u extension/results.json -
python3 -B extension/occupied.py | diff -u extension/occupied.json -
echo "PASS. Rank, energy, exposure and retry bounds."
python3 -B extension/test_extension.py
bash lean-check.sh extension/Projection.lean
echo "PASS. Local extension checks."
