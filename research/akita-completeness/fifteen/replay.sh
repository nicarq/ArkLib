#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-fifteen.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
bash "$here/check-lean.sh"
for name in bounds controls; do
    nice -n 14 python3 -B "$here/$name.py" >"$name.log"
    diff -u "$here/$name.log" "$name.log"
    cat "$name.log"
done
bash "$here/histories.sh" >reconstruction.log 2>&1 || { tail -25 reconstruction.log; exit 1; }
diff -u "$here/cases.tsv" cases.tsv
cat cases.tsv
echo "Matched the block 15 calculations and all thirteen histories."
