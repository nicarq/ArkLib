#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
packages=${MATHLIB_PACKAGES:-"$here/../../../.lake/packages"}
if [[ ! -d "$packages" && -z "${MATHLIB_PACKAGES:-}" ]]; then
    packages="$here/../../arklib-handoff/ArkLib/.lake/packages"
fi
packages=$(cd "$packages" && pwd)
test -f "$packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
lean=${LEAN_EXE:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
"$lean" --version | grep -F 'version 4.36.0,'
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-exterior.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
export LEAN_PATH="$PWD:$packages/mathlib/.lake/build/lib/lean"
for path in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$path"
done
cp "$here"/*.lean .
for src in Rotation Residual Tail AlignedTail AuditExterior; do
    nice -n 14 "$lean" -j2 -DwarningAsError=true -o "$src.olean" "$src.lean" > "$src.out" || {
        cat "$src.out"
        exit 1
    }
done
diff -u "$here/axioms.log" AuditExterior.out
ref="$here/../reference"
nice -n 14 python3 -B "$here/rotation.py" >rotation.txt
diff -u "$here/rotation.txt" rotation.txt
nice -n 14 python3 -B "$here/cost.py" >cost.tsv
diff -u "$here/cost.tsv" cost.tsv
nice -n 14 python3 -B "$here/patterns.py" >patterns.tsv
diff -u "$here/patterns.tsv" patterns.tsv
nice -n 14 python3 -B "$here/verify.py"
python3 -B "$ref/stage.py" >stage.log
diff -u "$ref/stage.log" stage.log
head -1 stage.log
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. -I"$ref/../pivots" "$ref/profiles.cpp" -o profiles
nice -n 14 ./profiles
cp root original.root
for n in 6 56; do
    cp "scatter$n.root" root
    nice -n 14 ./profiles "scatter$n"
done
mv original.root root
nice -n 14 python3 -B "$here/profiles.py" >results.tsv
diff -u "$here/results.tsv" results.tsv
cat cost.tsv patterns.tsv results.tsv
echo "Matched all eleven input digests and both sets of residual calculations."
