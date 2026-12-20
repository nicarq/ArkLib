#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
for file in body body_control point15 point15_control tail29 tail29_control wide29 wide29_control; do
    "${PYTHON:-python3}" -B "$file.py" | diff -u "$file.log" -
    echo "Matched $file.log"
done
