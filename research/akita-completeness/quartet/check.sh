#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
export PYTHON="${PYTHON:-python3}"
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != --kernel ) ]]; then
    echo 'Usage: bash check.sh [--kernel]' >&2
    exit 2
fi
shasum -a 256 -c Statement.sha256
(cd .. && shasum -a 256 -c refs/sha256.txt)
bash ../pairedlanes/check.sh
"$PYTHON" -B replay.py | diff -u replay.log -
cat replay.log
"$PYTHON" -B tariff.py --lean | diff -u pool/modules/TariffInputs.lean -
"$PYTHON" -B tariff.py 3115572 3024570 3024525 2908442 2908398 | diff -u tariff.log -
cat tariff.log
"$PYTHON" -B controls.py
"$PYTHON" -B judge.py --optimal "$@"
