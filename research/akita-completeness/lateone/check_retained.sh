#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-retained.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
for test in retained retained_control
do
  "${CXX:-c++}" -std=c++17 -Wall -Wextra -Werror -O3 "$test.cpp" -o "$work/$test"
  nice -n 15 "$work/$test" > "$work/$test.log"
  diff -u "$test.log" "$work/$test.log"
  echo "Verified $test"
done
unset PYTHONOPTIMIZE
"${PYTHON:-python3}" -B check_retained_prices.py
