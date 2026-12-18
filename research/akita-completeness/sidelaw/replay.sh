#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
if [[ $# -gt 1 || ( $# -eq 1 && "${1:-}" != "--local" ) ]]; then
    echo "Usage: bash sidelaw/replay.sh [--local]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/check-lean.sh"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-sidelaw.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
(
    cd "$scratch"
    c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/rank.cpp" -o rank
    c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/transpose.cpp" -o transpose
    for step in placement controls counts cost; do
        python3 -B "$here/$step.py" >"$step.log"
        diff -u "$here/$step.log" "$step.log"
        cat "$step.log"
    done
    for name in complete partial; do
        diff -u "$here/$name.txt" "$name.txt"
    done
    python3 -B "$here/../reference/stage.py" >stage.log
    diff -u "$here/../reference/stage.log" stage.log
    c++ -std=c++17 -O3 -Wall -Wextra -Werror -I. "$here/physical.cpp" -o physical
    ./physical >physical.log
    diff -u "$here/physical.log" physical.log
    cat physical.log
)
if [[ $# -eq 0 ]]; then
    bash "$here/../eleven/replay.sh"
fi
echo "Matched the nonperiodic input tests, counts and L3 prices."
