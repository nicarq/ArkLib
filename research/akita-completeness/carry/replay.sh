#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
bash compression/replay.sh
for module in bounds aligned blocks; do
    echo "Checking carry/$module.json"
    python3 -B "carry/$module.py" | diff -u "carry/$module.json" -
done
python3 -B carry/test_carry.py
bash lean-check.sh carry/Local.lean
echo "PASS. Local observations, early retries and energy certificates."
