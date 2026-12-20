#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
for file in body body_control point15 point15_control tail29 tail29_control wide29 wide29_control rows; do
    "${PYTHON:-python3}" -B "$file.py" | diff -u "$file.log" -
    echo "Matched $file.log"
done
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-sixteen.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
"${CXX:-c++}" -std=c++17 -Wall -Wextra -Werror -O3 sixteen.cpp -o "$scratch/sixteen"
"$scratch/sixteen" | diff -u sixteen.log -
echo "Matched sixteen.log"
"${PYTHON:-python3}" -B sixteen_control.py | diff -u sixteen_control.log -
echo "Matched sixteen_control.log"
