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
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-columns.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
export LEAN_PATH="$PWD:$packages/mathlib/.lake/build/lib/lean"
for path in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$path"
done
cp "$here"/*.lean .
cp "$here"/../exterior/{Rotation,Residual}.lean .
for src in Rotation Residual Charges Signed AuditColumns; do
    nice -n 14 "$lean" -j2 -DwarningAsError=true -o "$src.olean" "$src.lean" >"$src.out" || {
        cat "$src.out"
        exit 1
    }
done
diff -u "$here/axioms.log" AuditColumns.out
echo "Matched all twelve Lean axiom lists."
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$here/signs.cpp" -o signs
nice -n 14 ./signs >signs.txt
shasum -a 256 --check "$here/signs.sha256"
nice -n 14 python3 -B "$here/energy.py" >table.txt
diff -u "$here/table.txt" table.txt
nice -n 14 python3 -B "$here/budget.py" >budget.tsv
diff -u "$here/budget.tsv" budget.tsv
cat budget.tsv
nice -n 14 python3 -B "$here/verify.py"
ref="$here/../reference"
python3 -B "$ref/stage.py" >stage.log
diff -u "$ref/stage.log" stage.log
head -1 stage.log
python3 -B - "$ref/profiles.cpp" <<'PY'
from pathlib import Path
import sys
source = Path(sys.argv[1]).read_text()
for s,t in [('#include "assembly.hpp"','#include "record.hpp"'),
            ('if(original)certify(p,name);','    if (original) recordDigits(p,name);')]:
    assert source.count(s)==1
    source = source.replace(s,s+"\n"+t)
Path('probe.cpp').write_text(source)
PY
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. -I"$here/../digits" -I"$here/../pivots" probe.cpp -o profiles
nice -n 14 ./profiles
cp root original.root
for n in 6 56; do
    cp "scatter$n.root" root
    nice -n 14 ./profiles "scatter$n"
done
mv original.root root
nice -n 14 python3 -B "$here/results.py" >results.tsv
diff -u "$here/results.tsv" results.tsv
cat results.tsv
echo "Matched eleven physical witness hashes, both residual tests and the scalar price table."
