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
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-harmonics.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
export LEAN_PATH="$PWD:$packages/mathlib/.lake/build/lib/lean"
for path in "$packages"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$path"
done
cp "$here/../digits/record.hpp" digit_record.hpp
ref="$here/../reference"
python3 -B "$ref/stage.py" >stage.log
diff -u "$ref/stage.log" stage.log
head -1 stage.log
python3 -B - "$ref/profiles.cpp" <<'PY'
from pathlib import Path
import sys
source = Path(sys.argv[1]).read_text()
for s,t in [('#include "assembly.hpp"','#include "windows.hpp"'),
            ('if(original)certify(p,name);','    if (original) saveWindows(p,name);')]:
    assert source.count(s)==1
    source = source.replace(s,s+"\n"+t)
Path('probe.cpp').write_text(source)
PY
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. -I"$here/../shifts" -I"$here/../excess" -I"$here/../pivots" probe.cpp -o profiles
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
python3 -B - <<'PY'
from pathlib import Path
p=Path('model/moving/points.hpp')
s=p.read_text()
assert s.count("entries.size()==56")==1
p.write_text(s.replace("entries.size()==56","(entries.size()==8||entries.size()==1)"))
s=Path("probe.cpp").read_text()
assert s.count('name=="scatter6"||name=="scatter56"')==1
Path('target.cpp').write_text(s.replace('name=="scatter6"||name=="scatter56"','name=="scatterRankOne"||name=="scatterEdge"'))
Path("scatterRankOne.root").write_text("".join(f"{i} 0 1\n" for i in (11,58,104,151,197,244,337,663)))
Path("scatterEdge.root").write_text("802 0 1\n")
PY
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. -I"$here/../shifts" -I"$here/../excess" -I"$here/../pivots" target.cpp -o target
cp root original.root
for name in scatterRankOne scatterEdge; do
    cp "$name.root" root
    nice -n 14 ./target "$name"
    nice -n 14 ./basis "$name.source" > "$name.basis"
done
mv original.root root
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$here/../residue/rotations.cpp" -o rotations
for source in *.source; do
    name=${source%.source}
    mode=raw
    case "$name" in
        field|scatter6|scatter56|constant|alternating) mode=residue ;;
    esac
    nice -n 14 ./rotations "$name" "$mode" >"$name.bounds"
done
nice -n 14 python3 -B "$here/../powers/constants.py"
sed -e '/^int main(/,$d' -e 's/template<bool Low>/template<bool Low, int Cut=3>/' \
    -e 's/Low?16:3/Low?16:Cut/' "$here/../residue/rotations.cpp" >rotations.hpp
c++ -std=c++17 -O3 -Wall -Wextra -Werror -I. "$here/../powers/spectral.cpp" -o spectral
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/../powers/parity.cpp" -o parity
for name in scatter6 dense scatter56 field constant alternating; do
    nice -n 14 ./spectral "$name" "$here/../powers/fees.txt" >"$name.mid"
    nice -n 14 ./parity "$name" >"$name.par"
    echo "Checked both planes of $name."
done
{ echo '#include <cmath>'; sed '/^I momentPair/,$d' "$here/../powers/spectral.cpp"; } >first.hpp
c++ -O3 -Wall -Wextra -Werror -std=c++17 -I. "$here/traces.cpp" -o traces
c++ -O3 -Wall -Wextra -Werror -std=c++17 -I. "$here/phase.cpp" -o phase
for source in *.source; do
    name=${source%.source}
    nice -n 14 ./traces "$name" >"$name.trace"
done
for name in scatter6 dense field scatter56 constant alternating; do
    nice -n 14 ./phase "$name" "$here/../powers/fees.txt" >"$name.harm"
    echo "Checked the harmonic tables of $name."
done
nice -n 14 python3 -B "$here/policies.py" >results.tsv
diff -u "$here/results.tsv" results.tsv
cut -f1-10 results.tsv
diff -u "$here/six.tsv" six.tsv
cut -f1-5 six.tsv
cp "$here"/*.lean .
for src in Harmonic TraceCost SixColumns AuditHarmonic; do
    nice -n 14 "$lean" -j2 -DwarningAsError=true -o "$src.olean" "$src.lean" >"$src.out" || {
        cat "$src.out"
        exit 1
    }
done
diff -u "$here/axioms.log" AuditHarmonic.out
echo "Matched all local axiom lists."
nice -n 14 python3 -B "$here/accuracy.py"
nice -n 14 python3 -B "$here/review_harmonic.py"
echo "Matched both bounds for 13 prefixes and checked both sets of 6,656 prices."
