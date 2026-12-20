#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-interiors.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
for name in controls smallfields quotient_checks two starting cube_bound cube_three wrap_bound; do
    nice -n 15 "${PYTHON:-python3}" -B "$name.py" > "$scratch/$name.log"
    diff -u "$name.log" "$scratch/$name.log"
    echo "Matched $name.log"
done
nice -n 15 "${PYTHON:-python3}" -B rank_tests.py ../faces/faces.log > "$scratch/rank_tests.log"
diff -u rank_tests.log "$scratch/rank_tests.log"
echo "Matched rank_tests.log"
test "$(wc -l < direct.log)" -eq 14
for name in hist direct; do
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$name.cpp" -o "$scratch/$name"
    nice -n 15 "$scratch/$name" > "$scratch/$name.log"
    diff -u direct.log "$scratch/$name.log"
    echo "Matched 14 counts from $name"
done
(
    cd ../columnlaw/sparse
    nice -n 15 "${PYTHON:-python3}" -B ../../interiors/price.py > "$scratch/price.log"
)
diff -u price.log "$scratch/price.log"
echo "Matched price.log"
here=$PWD
cd "$scratch"
packages=$(cd "${MATHLIB_PACKAGES:-$here/../../../.lake/packages}" && pwd)
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
"$lean" --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$scratch"
for dir in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
for file in Ends EndsAudit; do
    cp "$here/$file.lean" .
    if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom)([^[:alnum:]_]|$)' "$file.lean"; then
        exit 1
    fi
    nice -n 14 "$lean" -j2 -DautoImplicit=false -DwarningAsError=true -o "$file.olean" "$file.lean" > "$file.out" || { cat "$file.out"; exit 1; }
    echo "Checked $file"
done
diff -u "$here/ends_axioms.log" EndsAudit.out
test "$(grep -c 'depends on axioms' EndsAudit.out)" -eq 3
test "$(grep -c '^theorem ' Ends.lean)" -eq 3
echo 'Matched all three axiom reports'
