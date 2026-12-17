#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
if [[ "$#" == 0 ]]; then
    bash high/replay.sh
elif [[ "$#" != 1 || "$1" != --local ]]; then
    exit 2
fi
python3 -B rawjoint/layout_check.py | diff -u rawjoint/layout.json -
for name in spectrum trace planes realized selected; do
    python3 -B "rawjoint/$name.py" | diff -u "rawjoint/$name.json" -
done
python3 -B rawjoint/ten_joint.py | diff -u rawjoint/ten.json -
for name in trace planes realized selected; do
    python3 -B "rawjoint/test_$name.py"
done
bash lean-check.sh rawjoint/Raw.lean
echo 'PASS. Setup and mask counts, sign moments, three replays, two-plane envelopes and ten-row coefficients.'
