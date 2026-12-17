#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
if [[ "$#" == 0 ]]; then
    bash midrows/replay.sh
elif [[ "$#" != 1 || "$1" != --local ]]; then
    exit 2
fi
python3 -B row4/address.py | diff -u row4/layout.json -
python3 -B row4/windows.py | diff -u row4/windows.json -
python3 -B row4/ten.py | diff -u row4/bounds.json -
python3 -B row4/test_ten.py
bash lean-check.sh row4/Four.lean
echo 'PASS. Opening addresses, projection counts, windows, ten-row comparison and finite lemmas.'
