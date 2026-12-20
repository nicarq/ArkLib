#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
for file in layout bounds controls; do
    "${PYTHON:-python3}" -B "$file.py" | diff -u "$file.log" -
    echo "Matched $file.log"
done
cd "$here/../columnlaw/sparse"
"${PYTHON:-python3}" -B "$here/price.py" | diff -u "$here/price.log" -
echo "Matched price.log"
