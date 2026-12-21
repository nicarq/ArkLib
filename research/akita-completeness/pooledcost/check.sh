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
"$PYTHON" -B ../leanpool/experiment.py
"$PYTHON" -B controls.py
"$PYTHON" -B judge.py --optimal "$@"
