#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
if [[ "$#" == 0 ]]; then
    bash row4/replay.sh
elif [[ "$#" != 1 || "$1" != --local ]]; then
    exit 2
fi
python3 -B high/rounding.py | diff -u high/bounds.json -
for name in prefix walk walsh; do
    python3 -B "high/$name.py" | diff -u "high/$name.json" -
done
python3 -B high/test_high.py
bash lean-check.sh high/High.lean
echo 'PASS. Rounding, sign counts, shared-tape prefix, synthetic control, dictionary and finite lemmas.'
