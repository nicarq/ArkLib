#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-fourmoves.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
for stage in fourmoves_control fourmoves; do
    nice -n 16 "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$stage.cpp" -o "$work/$stage"
    nice -n 16 "$work/$stage" > "$work/$stage.log"
    diff -u "$stage.log" "$work/$stage.log"
    echo "Matched $stage.log"
done
