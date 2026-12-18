#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
if [[ $# -gt 1 || ( $# -eq 1 && "${1:-}" != "--local" ) ]]; then
    echo "Usage: bash eleven/replay.sh [--local]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/check-lean.sh"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-eleven.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
(
    cd "$scratch"
    c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/selectors.cpp" -o selectors
    ./selectors >selectors.log
    diff -u "$here/selectors.log" selectors.log
    cat selectors.log
    for step in geometry account audit quotient coordinates; do
        python3 -B "$here/$step.py" >"$step.log"
        diff -u "$here/$step.log" "$step.log"
        cat "$step.log"
    done
    bash "$here/history.sh" >history.log
    diff -u "$here/history.log" history.log
    cat history.log
)
if [[ $# -eq 0 ]]; then
    bash "$here/../localspan/replay.sh"
fi
echo "Matched the eleven shifts, compression switch and correction tests."
