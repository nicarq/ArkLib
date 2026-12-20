#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$here/.." && pwd)
cd "$here"
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-deficient.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
python_command=${PYTHON:-python3}
for cpp in "$src/monomial/packing.cpp" raw_mates.cpp; do
    "${CXX:-c++}" -std=c++17 -O2 -Wall -Wextra -Werror -I"$src" "$cpp" -o "$work/$(basename "$cpp" .cpp)"
done
"$work/packing" > "$work/packing.log"
diff -u "$src/monomial/packing.log" "$work/packing.log"
"$work/raw_mates" | "$python_command" -B raw_mates.py > "$work/raw_mates.log"
diff -u raw_mates.log "$work/raw_mates.log"
echo "Verified both component projections for all 128 inputs"
for item in endpoint halves one_sign check seven_check independent \
    cube_forward factor monomial_graph interior_projection full_sign \
    disjoint_lifts two_short two_groups thin eight_more three_short layout_controls; do
    nice -n 15 "$python_command" -B "$item.py" > "$work/$item.log"
    diff -u "$item.log" "$work/$item.log"
    echo "Matched $item.log"
done
cd "$src/columnlaw/sparse"
nice -n 15 "$python_command" -B "$here/factor_verify.py" > "$work/factor_verify.log"
diff -u "$here/factor_verify.log" "$work/factor_verify.log"
echo "Matched factor_verify.log"
