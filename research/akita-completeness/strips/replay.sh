#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-strips.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
bash "$here/check-lean.sh"
for item in layout groups bounds; do
    nice -n 14 python3 -B "$here/$item.py" >"$item.log"
    diff -u "$here/$item.log" "$item.log"
    cat "$item.log"
done
bash "$here/history.sh" >history.log
diff -u "$here/history.log" history.log
cat history.log
nice -n 14 python3 -B "$here/polynomials.py" opposite/residual >polynomials.log
diff -u "$here/polynomials.log" polynomials.log
cat polynomials.log
echo "Matched the sign, ordered and grouped checks."
