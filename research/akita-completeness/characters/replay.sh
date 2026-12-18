#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-characters.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
bash "$here/check-lean.sh"
for file in row_selection late_rank digit_law controls; do
    nice -n 14 python3 -B "$here/$file.py" >"$file.log"
    diff -u "$here/$file.log" "$file.log"
    cat "$file.log"
done
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/../columns/signs.cpp" -o signs
nice -n 14 ./signs >signs.txt
nice -n 14 python3 -B "$here/../slices/hits.py" >hits.log
diff -u "$here/../slices/hits.log" hits.log
nice -n 14 python3 -B "$here/prefix_cost.py" >prefix_cost.log
diff -u "$here/prefix_cost.log" prefix_cost.log
cat prefix_cost.log
echo "Matched the mixed moments, exceptions and prefix costs."
