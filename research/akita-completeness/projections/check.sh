#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-projections.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export PYTHONPATH="$PWD/../deficient"
for stage in graph_check minimum equal successor support_control; do
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$stage.cpp" -o "$work/$stage"
    nice -n 15 "$work/$stage" > "$work/$stage.log"
    diff -u "$stage.log" "$work/$stage.log"
    echo "Matched $stage.log"
done
for stage in groups strips singleton larger edge reverse_controls; do
    nice -n 15 "${PYTHON:-python3}" -B "$stage.py" > "$work/$stage.log"
    diff -u "$stage.log" "$work/$stage.log"
    echo "Matched $stage.log"
done
