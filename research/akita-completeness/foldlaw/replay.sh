#!/bin/bash
set -euo pipefail
umask 077
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
bash check-lean.sh
{
    python3 -B coverage.py
    python3 -B controls.py
    python3 -B tails.py
} | diff -u checks.log -
echo "Matched the response coverage, controls and probability bounds."
