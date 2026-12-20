#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-lateone.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export PYTHONPATH="$PWD/../projections:$PWD/../deficient"
for step in rankone controls joint nearfull extra_controls twosigns twosigns_controls topplane topplane_controls paths sequential transfer basis basis_control gap; do
    nice -n 15 "${PYTHON:-python3}" -B "$step.py" > "$work/$step.log"
    diff -u "$step.log" "$work/$step.log"
    echo "Matched $step.log"
done
