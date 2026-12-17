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
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-reference.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
export LEAN_PATH="$PWD:$packages/mathlib/.lake/build/lib/lean"
for path in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$path"
done
cp "$here"/*.lean .
for src in Reference Pairs Product Transfer Audit; do
    nice -n 14 "$lean" -j2 -DwarningAsError=true -o "$src.olean" "$src.lean" > "$src.out" || {
        cat "$src.out"
        exit 1
    }
done
diff -u "$here/axioms.log" Audit.out
echo "Checked 17 Lean declarations and matched their axiom lists."
python3 -B "$here/stage.py" >stage.log
diff -u "$here/stage.log" stage.log
head -1 stage.log
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. -I"$here/../pivots" "$here/profiles.cpp" -o profiles
nice -n 14 ./profiles
cp root original.root
for n in 6 56; do
    cp "scatter$n.root" root
    nice -n 14 ./profiles "scatter$n"
done
mv original.root root
nice -n 14 python3 -B "$here/minors.py"
nice -n 14 python3 -B "$here/prices.py" >prices.txt
diff -u "$here/prices.txt" prices.txt
nice -n 14 python3 -B "$here/report.py" >results.tsv
cmp "$here/profiles.json" profiles.json
diff -u "$here/results.tsv" results.tsv
nice -n 14 python3 -B "$here/long.py" >long.tsv
diff -u "$here/long.tsv" long.tsv
nice -n 14 python3 -B "$here/thresholds.py" >thresholds.tsv
diff -u "$here/thresholds.tsv" thresholds.tsv
nice -n 14 python3 -B "$here/holder.py" >holder.tsv
diff -u "$here/holder.tsv" holder.tsv
nice -n 14 python3 -B "$here/transfer.py" >transfer.tsv
diff -u "$here/transfer.tsv" transfer.tsv
cat results.tsv long.tsv thresholds.tsv holder.tsv transfer.tsv
python3 -B "$here/checks.py"
