#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
shasum -a 256 -c witness/inputs.sha256
shasum -a 256 -c refs/sha256.txt
python3 --version
python3 -B reachability/forward.py --export | diff -u reachability/coins.json -
for unit in forward check rare; do
  echo "Checking reachability/$unit.json"
  python3 -B "reachability/$unit.py" | diff -u "reachability/$unit.json" -
done
python3 -B reachability/test_reach.py
bash lean-check.sh reachability/Exhaustion.lean
echo "PASS. Paper-model replay and sparse-class inequalities."
