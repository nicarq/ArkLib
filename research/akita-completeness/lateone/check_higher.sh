#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
research=${RESEARCH:-"$PWD/.."}
export PYTHONPATH="$research/lateone:$research/projections:$research/deficient"
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-higher.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
for stage in circuits circuit_control; do
    nice -n 15 "${PYTHON:-python3}" -B "$stage.py" > "$work/$stage.log"
    diff -u "$stage.log" "$work/$stage.log"
    echo "Matched $stage.log"
done
for stage in smaller smaller_control; do
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$stage.cpp" -o "$work/$stage"
    nice -n 15 "$work/$stage" > "$work/$stage.log"
    diff -u "$stage.log" "$work/$stage.log"
    echo "Matched $stage.log"
done
