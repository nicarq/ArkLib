#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/check-lean.sh"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-quotient-mix.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
(
    cd "$scratch"
    for step in bounds controls; do
        python3 -B "$here/$step.py" >"$step.log"
        diff -u "$here/$step.log" "$step.log"
        cat "$step.log"
    done
    bash "$here/history.sh" >history.log
    diff -u "$here/history.log" history.log
    cat history.log
)
bash "$here/../pairedlaw/replay.sh"
echo "Matched the quotient, shared setup, adaptive leakage and L3 ceilings."
