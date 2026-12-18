#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-response.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
bash "$here/check-lean.sh"
for test_name in layout controls prices; do
    nice -n 14 python3 -B "$here/$test_name.py" >"$test_name.log"
    diff -u "$here/$test_name.log" "$test_name.log"
    cat "$test_name.log"
done
bash "$here/history.sh" >history.log
diff -u "$here/history.log" history.log
cat history.log
echo "Matched three root reconstructions, ordinary product dimensions and all L3 price calculations."
