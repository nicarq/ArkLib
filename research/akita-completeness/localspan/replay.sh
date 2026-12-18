#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
if [[ $# -gt 1 || ( $# -eq 1 && "${1:-}" != "--local" ) ]]; then
    echo "Usage: bash localspan/replay.sh [--local]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/check-lean.sh"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-local-span.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
(
    cd "$scratch"
    for step in limits families controls signed patterns; do
        python3 -B "$here/$step.py" >"$step.log"
        diff -u "$here/$step.log" "$step.log"
        cat "$step.log"
    done
    c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/../columns/signs.cpp" -o signs
    ./signs >signs.txt
    python3 -B "$here/../slices/hits.py" >hits.log
    diff -u "$here/../slices/hits.log" hits.log
    python3 -B "$here/../freeimage/rejection.py" >rejection.log
    diff -u "$here/../freeimage/rejection.log" rejection.log
    grep 'price inequalities' rejection.log
    python3 -B "$here/ceilings.py" >ceilings.log
    diff -u "$here/ceilings.log" ceilings.log
    cat ceilings.log
    bash "$here/history.sh" >history.log
    diff -u "$here/history.log" history.log
    cat history.log
)
if [[ $# -eq 0 ]]; then
    bash "$here/../quotientmix/replay.sh"
fi
echo "Matched the local span, full outputs, dependent digits and L3 ceilings."
