#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
src=$PWD
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-modulation.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
for item in aliases cutoff; do
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror -pthread "$item.cpp" -o "$work/$item"
done
cd "$work"
for item in controls verify; do
    nice -n 16 "${PYTHON:-python3}" -u -B "$src/$item.py" > "$item.log"
    diff -u "$src/$item.log" "$item.log"
    echo "Matched $item.log"
done
