#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-shiftprice.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
bash "$here/check-lean.sh"
for name in front carried_modes mask_cross controls; do
    nice -n 14 python3 -B "$here/$name.py" >"$name.log"
    diff -u "$here/$name.log" "$name.log"
    cat "$name.log"
done
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/../columns/signs.cpp" -o signs
nice -n 14 ./signs >signs.txt
nice -n 14 python3 -B "$here/../slices/hits.py" >hits.log
diff -u "$here/../slices/hits.log" hits.log
nice -n 14 python3 -B "$here/prices.py" >prices.log
diff -u "$here/prices.log" prices.log
cat prices.log
echo "Matched the three joint L3 bounds and the coarser checks."
