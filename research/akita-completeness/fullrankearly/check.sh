#!/bin/bash
set -euo pipefail
umask 077
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
"${PYTHON:-python3}" -B check.py "$@" | diff -u check.log -
