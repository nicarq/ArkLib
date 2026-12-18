#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-shortspan.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
bash "$here/check-lean.sh"
for file in openings mode_bounds controls; do
    nice -n 14 python3 -B "$here/$file.py" >"$file.log"
    diff -u "$here/$file.log" "$file.log"
    cat "$file.log"
done
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/../columns/signs.cpp" -o signs
nice -n 14 ./signs >signs.txt
nice -n 14 python3 -B "$here/../slices/hits.py" >hits.log
diff -u "$here/../slices/hits.log" hits.log
nice -n 14 python3 -B "$here/allowances.py" >allowances.log
diff -u "$here/allowances.log" allowances.log
cat allowances.log
echo "Matched the opening, frequency and price calculations."
