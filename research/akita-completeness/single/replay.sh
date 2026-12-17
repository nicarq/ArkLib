#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
bash placement/replay.sh
python3 -B single/proof.py | diff -u single/bounds.json -
python3 -B single/mixed.py | diff -u single/mixed.json -
python3 -B single/admission.py | diff -u single/admission.json -
python3 -B single/fixtures.py | diff -u single/fixtures.json -
python3 -B single/test_single.py
bash lean-check.sh single/Single.lean
echo 'PASS. Single-row low-plane concentration and conditional L4 admission.'
