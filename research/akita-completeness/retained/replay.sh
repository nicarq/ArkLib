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
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-retained.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
export LEAN_PATH="$PWD:$packages/mathlib/.lake/build/lib/lean"
for path in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$path"
done
cp "$here"/*.lean .
cp "$here"/../exterior/{Rotation,Residual}.lean .
cp "$here/../columns/Charges.lean" .
for src in Rotation Residual Charges RowSpace ChargesBySource Setup Audit; do
    nice -n 14 "$lean" -j2 -DwarningAsError=true -o "$src.olean" "$src.lean" >"$src.out" || {
        cat "$src.out"
        exit 1
    }
done
diff -u "$here/axioms.log" Audit.out
echo "Matched eighteen Lean axiom lists."
nice -n 14 python3 -B "$here/charges.py" >bounds.tsv
diff -u "$here/bounds.tsv" bounds.tsv
cat bounds.tsv
python3 -B "$here/layout.py" >layout.txt
diff -u "$here/layout.txt" layout.txt
nice -n 14 python3 -B "$here/verify.py"
cp "$here/../digits/record.hpp" digit_record.hpp
ref="$here/../reference"
python3 -B "$ref/stage.py" >stage.log
diff -u "$ref/stage.log" stage.log
head -1 stage.log
python3 -B - "$ref/profiles.cpp" <<'PY'
from pathlib import Path
import sys
source = Path(sys.argv[1]).read_text()
for s,t in [('#include "assembly.hpp"','#include "record.hpp"'),
            ('if(original)certify(p,name);','    if (original) saveSource(p,name);')]:
    assert source.count(s)==1
    source = source.replace(s,s+"\n"+t)
Path('probe.cpp').write_text(source)
PY
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. -I"$here/../excess" -I"$here/../pivots" probe.cpp -o profiles
nice -n 14 ./profiles
cp root original.root
for n in 6 56; do
    cp "scatter$n.root" root
    nice -n 14 ./profiles "scatter$n"
done
mv original.root root
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$here/../excess/basis.cpp" -o basis
for source in *.source; do
    nice -n 14 ./basis "$source" >"${source%.source}.basis"
done
nice -n 14 python3 -B "$here/cases.py" choices.tsv >results.tsv
diff -u "$here/choices.tsv" choices.tsv
cat choices.tsv
diff -u "$here/results.tsv" results.tsv
cat results.tsv
echo "Matched all eleven input hashes, both plans and every eligible image count."
