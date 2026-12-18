#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-partialrank.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
bash "$here/check-lean.sh"
for name in bounds controls; do
    nice -n 14 python3 -B "$here/$name.py" >"$name.log"
    diff -u "$here/$name.log" "$name.log"
    cat "$name.log"
done
for name in front carried_modes mask_cross; do
    nice -n 14 python3 -B "$here/../shiftprice/$name.py" >"$name.log"
    diff -u "$here/../shiftprice/$name.log" "$name.log"
done
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/../columns/signs.cpp" -o signs
nice -n 14 ./signs >signs.txt
nice -n 14 python3 -B "$here/../slices/hits.py" >hits.log
diff -u "$here/../slices/hits.log" hits.log
nice -n 14 python3 -B "$here/estimate.py" >estimate.log
diff -u "$here/estimate.log" estimate.log
cat estimate.log
bash "$here/history.sh" >history.log
diff -u "$here/history.log" history.log
cat history.log
echo "Matched the L3 estimates, rank tests and dense example."
