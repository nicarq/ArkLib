#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-jointline.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
for item in blocks controls; do
    nice -n 15 "${PYTHON:-python3}" -B "$item.py" > "$scratch/$item.log"
    diff -u "$item.log" "$scratch/$item.log"
    echo "Matched $item.log"
done
