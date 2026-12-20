#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-twolive.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
for stage in anchors cohort classes classes_control; do
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$stage.cpp" -o "$work/$stage"
    nice -n 15 "$work/$stage" > "$work/$stage.log"
    diff -u "$stage.log" "$work/$stage.log"
    echo "Matched $stage.log"
done
nice -n 15 "$work/cohort" plain > "$work/cohort_plain.log"
diff -u cohort_plain.log "$work/cohort_plain.log"
echo 'Matched cohort_plain.log'
LC_ALL=C sort "$work/classes.log" > "$work/forward"
LC_ALL=C sort "$work/classes_control.log" > "$work/reverse"
diff -u "$work/forward" "$work/reverse"
echo 'Matched all projective classes and counts'
for stage in verify_anchors verify_cohort; do
    nice -n 15 "${PYTHON:-python3}" -B "$stage.py" > "$work/$stage.log"
    diff -u "$stage.log" "$work/$stage.log"
    echo "Matched $stage.log"
done
here=$PWD
PYTHONPATH="../deficient" nice -n 15 "${PYTHON:-python3}" -B sibling.py > "$work/sibling.log"
diff -u sibling.log "$work/sibling.log"
echo 'Matched sibling.log'
cd "$work"
packages=$(cd "${MATHLIB_PACKAGES:-$here/../../../.lake/packages}" && pwd)
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
"$lean" --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$work"
for dir in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
cp "$here/../residualrank/Derivative.lean" "$here"/Two*.lean .
for file in Derivative TwoChanges TwoAudit; do
    if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom)([^[:alnum:]_]|$)' "$file.lean"; then
        exit 1
    fi
    nice -n 14 "$lean" -j2 -DautoImplicit=false -DwarningAsError=true -o "$file.olean" "$file.lean" > "$file.out" || { cat "$file.out"; exit 1; }
    echo "Checked $file"
done
diff -u "$here/axioms.log" TwoAudit.out
test "$(grep -c 'depends on axioms' TwoAudit.out)" -eq 9
test "$(grep -c '^theorem ' TwoChanges.lean)" -eq 9
echo 'Matched all nine axiom reports'
