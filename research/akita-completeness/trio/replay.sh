#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
bash images/replay.sh
python3 -B trio/certificate.py | diff -u trio/bounds.json -
python3 -B trio/response.py | diff -u trio/response.json -
python3 -B trio/residual.py | diff -u trio/residual.json -
python3 -B trio/combined.py | diff -u trio/combined.json -
python3 -B trio/test_trio.py
bash lean-check.sh trio/Trio.lean
echo 'PASS. Three-row images, partials and response under shared setup.'
