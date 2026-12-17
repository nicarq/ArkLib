#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-planes.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
bash "$here/check-lean.sh"
for item in bands upper independent transfer later; do
    nice -n 14 python3 -B "$here/$item.py" >"$item.log"
    diff -u "$here/$item.log" "$item.log"
    cat "$item.log"
done
diff -u "$here/boxes.tsv" boxes.tsv
bash "$here/history.sh" >history.log
diff -u "$here/history.log" history.log
cat history.log
echo "Matched the rank, digit and history checks."
