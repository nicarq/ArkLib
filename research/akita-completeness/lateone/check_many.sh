#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
research=${RESEARCH:-"$PWD/.."}
export PYTHONPATH="$research/lateone:$research/projections:$research/deficient"
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-multibasis.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
for stage in multibasis sixprojected multibasis_control; do
    nice -n 15 "${PYTHON:-python3}" -B "$stage.py" > "$work/$stage.log"
    diff -u "$stage.log" "$work/$stage.log"
    echo "Matched $stage.log"
done
"${CXX:-c++}" -I "$research/projections" -std=c++17 -O3 -Wall -Wextra -Werror lower.cpp -o "$work/lower"
nice -n 15 "$work/lower" > "$work/lower.log"
diff -u lower.log "$work/lower.log"
echo "Matched lower.log"
