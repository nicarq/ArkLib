#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
here=$PWD
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-dense.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
"${CXX:-c++}" -std=c++17 -Wall -Wextra -Werror -O3 hall_control.cpp -o "$work/hall"
nice -n 14 "$work/hall" > "$work/hall_control.log"
diff -u hall_control.log "$work/hall_control.log"
echo 'Matched exterior sweeps of 466 and 104858 rank patterns'
nice -n 14 "${PYTHON:-python3}" -B dense.py > "$work/dense.log"
diff -u dense.log "$work/dense.log"
echo 'Matched all 28 cases over eleven phases'
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
"$lean" --version | grep -F 'version 4.36.0,'
cp Dense.lean DenseAudit.lean "$work"
cd "$work"
export LEAN_PATH=$work
for file in Dense DenseAudit; do
    if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' "$file.lean"; then
        exit 1
    fi
    nice -n 14 "$lean" -j2 -DautoImplicit=false -DwarningAsError=true -o "$file.olean" "$file.lean" > "$file.out" || { cat "$file.out"; exit 1; }
done
diff -u "$here/dense_axioms.log" DenseAudit.out
test "$(grep -c '^theorem ' Dense.lean)" -eq 13
test "$(grep -c '^.AkitaDense.*axioms' DenseAudit.out)" -eq 13
echo 'Matched thirteen Lean axiom reports'
