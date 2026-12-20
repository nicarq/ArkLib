#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-eighth.XXXXXXXX")
trap 'rm -rf "$work"' EXIT

case $# in
    0)
        for step in eighth independent; do
            "${CXX:-c++}" -std=c++17 -O3 -pthread -Wall -Wextra -Werror "$step.cpp" -o "$work/$step"
            nice -n 15 "$work/$step" > "$work/$step.log"
            diff -u eighth.log "$work/$step.log"
            echo "Matched the three counts from $step"
        done
        ;;
    1)
        test "$1" = "--from-counts"
        echo "Using the three stored counts"
        ;;
    *) exit 2 ;;
esac
"${PYTHON:-python3}" -B cost.py > "$work/cost.log"
diff -u cost.log "$work/cost.log"
echo "Matched cost.log"
