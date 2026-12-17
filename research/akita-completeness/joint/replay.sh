#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
bash carry/replay.sh
for unit in rows admission tails; do
    echo "Checking joint/$unit.json"
    python3 -B "joint/$unit.py" | diff -u "joint/$unit.json" -
done
python3 -B joint/test_joint.py
bash lean-check.sh joint/Joint.lean
echo "PASS. Multirow certificates and finite energy inequalities."
