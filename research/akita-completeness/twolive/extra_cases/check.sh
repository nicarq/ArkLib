#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export LC_ALL=C
cd "$(dirname "$0")"
src=$PWD
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-extended.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
for stage in seven seven_control six six_control; do
    nice -n 14 "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$src/$stage.cpp" -o "$stage"
    nice -n 14 "./$stage" details > "$stage.all"
    sort "$stage.all" > "$stage.sorted"
done
cmp seven.all "$src/seven.log"
cmp seven.sorted seven_control.sorted
grep '^count' six.all > six.log
cmp six.log "$src/six.log"
cmp six.sorted six_control.sorted
echo 'Matched all size-seven and size-six profiles'
bash "$src/five/check.sh" "$work/six.all"
