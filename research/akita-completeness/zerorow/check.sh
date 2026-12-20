#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
root=${SRC:-$(dirname "$here")}
if command -v rustup >/dev/null && compiler=$(rustup which rustc 2>/dev/null); then
    export PATH="$(dirname "$compiler"):$PATH"
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/zero.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export TMPDIR="$work"
cd "$root/columnlaw/sparse"
"${PYTHON:-python3}" -B "$root/lowcost/tariffs.py" "$work/prices.json" | diff -u "$root/lowcost/tariffs.log" -
"${PYTHON:-python3}" -B "$here/replay.py" "$root" "$work/prices.json" | diff -u "$here/replay.log" -
echo 'Matched the original tariff, both coefficient replays and energy cutoffs'
