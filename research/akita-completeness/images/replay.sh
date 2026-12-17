#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
bash single/replay.sh
for stage in rank mixing joint anchor sparse; do
  python3 -B "images/$stage.py" | diff -u "images/$stage.json" -
done
python3 -B images/test_images.py
bash lean-check.sh images/Images.lean
echo 'PASS. Image, partial-opening, sparse and conditional joint certificates.'
