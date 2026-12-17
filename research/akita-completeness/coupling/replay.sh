#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
if [[ "$#" == 0 ]]; then
    bash rawjoint/replay.sh
elif [[ "$#" != 1 || "$1" != --local ]]; then
    exit 2
fi
for name in moments fold prefix_budget spectrum_bound harmonic partial budget; do
    echo "Checking coupling/$name.json"
    python3 -B "coupling/$name.py" | diff -u "coupling/$name.json" -
done
python3 -B coupling/test_joint.py
python3 -B coupling/test_rows.py
bash lean-check.sh coupling/Coupling.lean
echo 'PASS. Shared masks, rejection and selection, two partials, weighted rank, and both budget calculations.'
