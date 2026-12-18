#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-energy.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
bash "$here/check-lean.sh"
for name in cell_moments periodic stress; do
    nice -n 14 python3 -B "$here/$name.py" >"$name.log"
    diff -u "$here/$name.log" "$name.log"
    cat "$name.log"
done
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/../columns/signs.cpp" -o signs
nice -n 14 ./signs >signs.txt
nice -n 14 python3 -B "$here/../slices/hits.py" >hits.log
diff -u "$here/../slices/hits.log" hits.log
for plan in full front; do
    nice -n 14 python3 -B "$here/bound.py" "$plan" >"$plan.log"
    diff -u "$here/$plan.log" "$plan.log"
    cat "$plan.log"
done
echo "Matched both price tables and all L3 bounds."
