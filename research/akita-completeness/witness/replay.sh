#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
shasum -a 256 -c witness/inputs.sha256
shasum -a 256 -c refs/sha256.txt
python3 --version
for unit in history residue prefix mass; do
  echo "Checking witness/$unit.json"
  python3 -B "witness/$unit.py" | diff -u "witness/$unit.json" -
done
python3 -B witness/test_witness.py
bash lean-check.sh witness/Transfer.lean
echo "PASS. All local witness checks replayed."
