#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
if [[ $# == 0 ]]; then
  bash coupling/replay.sh
elif [[ $# != 1 || "$1" != --local ]]; then
  exit 2
fi
for pair in faces:faces pricing:grid universal:universal directions:directions; do
  name="${pair%%:*}"
  output="${pair##*:}"
  echo "Checking fullrank/$output.json"
  python3 -B "fullrank/$name.py" | diff -u "fullrank/$output.json" -
done
bash fullrank/directions.sh | diff -u fullrank/directions.log -
python3 -B fullrank/test_fullrank.py
bash lean-check.sh fullrank/Envelope.lean
echo 'PASS. Joint image and endpoint calculations, quotient windows, filtered binary suffix and retry envelope.'
