#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
src=$PWD
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-five.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cp "${1:-../six.all}" "$work/six.all"
mkdir "$work/five"
cd "$work/five"
for stage in classify growth lower; do
    nice -n 14 "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$src/$stage.cpp" -o "$stage"
done
nice -n 14 ./classify < ../six.all > classify.data 2> classify.log
for variant in 2 1 0; do
    nice -n 14 ./growth "$variant" < classify.data
done > growth.log
nice -n 14 python3 -B "$src/remaining.py" > remaining.data 2> remaining.log
nice -n 14 ./lower < remaining.data > lower.log
for stage in classify growth remaining lower; do
    diff -u "$src/$stage.log" "$stage.log"
    echo "Matched $stage.log"
done
