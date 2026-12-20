#!/bin/bash
set -euo pipefail
umask 077
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
for proof in opening opening_control
do
  "${PYTHON:-python3}" -B "$proof.py" | diff -u "$proof.log" -
done
echo "Verified block 15 without a column activity test"
