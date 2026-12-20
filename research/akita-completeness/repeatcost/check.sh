#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
for file in tables cover controls; do
    "${PYTHON:-python3}" -B "$file.py" | diff -u "$file.log" -
    echo "Matched $file.log"
done
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-signeddigits.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
packages=$(cd "${MATHLIB_PACKAGES:-$here/../../../.lake/packages}" && pwd)
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
"$lean" --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$scratch"
for dir in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dir"
done
for file in SignedDigits SignedDigitsAudit; do
    cp "$here/$file.lean" .
    if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom)([^[:alnum:]_]|$)' "$file.lean"; then
        exit 1
    fi
    nice -n 14 "$lean" -j2 -DautoImplicit=false -DwarningAsError=true -o "$file.olean" "$file.lean" > "$file.out" || { cat "$file.out"; exit 1; }
    echo "Checked $file"
done
diff -u "$here/digits_axioms.log" SignedDigitsAudit.out
test "$(grep -c 'depends on axioms' SignedDigitsAudit.out)" -eq 4
test "$(grep -c '^theorem ' SignedDigits.lean)" -eq 4
echo 'Matched all four axiom reports'
