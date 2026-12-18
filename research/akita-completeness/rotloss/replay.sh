#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-rotation.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
bash "$here/check-lean.sh"
for file in layout averages controls; do
    nice -n 14 python3 -B "$here/$file.py" >"$file.log"
    diff -u "$here/$file.log" "$file.log"
    cat "$file.log"
done
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/../columns/signs.cpp" -o signs
nice -n 14 ./signs >signs.txt
nice -n 14 python3 -B "$here/../slices/hits.py" >hits.log
diff -u "$here/../slices/hits.log" hits.log
for sd in 64 56 48 44; do
    nice -n 14 python3 -B "$here/integrate.py" "$sd"
done >prices.log
diff -u "$here/prices.log" prices.log
cat prices.log
echo "Matched site means and all four integrated price bounds."
