#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-residual.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
bash "$here/check-lean.sh"
for item in joint occupied bridge aligned bounds late; do
    nice -n 14 python3 -B "$here/$item.py" >"$item.log"
    diff -u "$here/$item.log" "$item.log"
    cat "$item.log"
done
bash "$here/history.sh" >history.log
diff -u "$here/history.log" history.log
cat history.log
nice -n 14 python3 -B "$here/subsets.py" >subsets.log
diff -u "$here/subsets.log" subsets.log
cat subsets.log
echo "Matched the linear identities, occupied columns, pivot and probability checks."
