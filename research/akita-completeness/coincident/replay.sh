#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-coincident.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
bash "$here/check-lean.sh"
for item in addresses activation independent; do
    nice -n 14 python3 -B "$here/$item.py" >"$item.log"
    diff -u "$here/$item.log" "$item.log"
    cat "$item.log"
done
diff -u "$here/ranks.tsv" ranks.tsv
bash "$here/lift.sh" >lift.log
diff -u "$here/lift.log" lift.log
cat lift.log
echo "Matched all overlap and activation checks."
