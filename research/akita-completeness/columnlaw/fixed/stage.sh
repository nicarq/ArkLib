#!/bin/bash
# Stage the 13 saved inputs of variance/README.md with their .free, .bin and
# per-column source files. Usage: bash stage.sh <new directory> <directory staged by
# slices/reconstruct.sh and directl3/check-prices.sh>, which supplies levels.txt and inputs.json.
# Follows variance/replay.sh up to the profiles step, then slices/reconstruct.sh.
set -euo pipefail
umask 077
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
A=$(cd "$here/../.." && pwd)
mkdir "$1"
cd "$1"
flags=(-O3 -std=c++17 -Wall -Wextra -Werror -I.)
cp "$A/digits/record.hpp" digit_record.hpp
python3 -B "$A/reference/stage.py" >stage.log
diff -u "$A/reference/stage.log" stage.log
python3 -B - "$A/reference/profiles.cpp" <<'PY'
from pathlib import Path
import sys
source = Path(sys.argv[1]).read_text()
for s,t in [('#include "assembly.hpp"','#include "windows.hpp"'),
            ('if(original)certify(p,name);','    if (original) saveWindows(p,name);')]:
    assert source.count(s)==1
    source = source.replace(s,s+"\n"+t)
Path('probe.cpp').write_text(source)
PY
inc=(-I"$A/shifts" -I"$A/excess" -I"$A/pivots")
c++ "${flags[@]}" "${inc[@]}" probe.cpp -o profiles
./profiles
cp root original.root
for n in 6 56; do
    cp "scatter$n.root" root
    ./profiles "scatter$n"
done
mv original.root root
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
c++ "${flags[@]}" "${inc[@]}" target.cpp -o target
cp root original.root
for name in scatterRankOne scatterEdge; do
    cp "$name.root" root
    ./target "$name"
done
mv original.root root
sed -e '/^int main(/,$d' -e 's/template<bool Low>/template<bool Low, int Cut=3>/' \
    -e 's/Low?16:3/Low?16:Cut/' "$A/residue/rotations.cpp" >rotations.hpp
{ echo '#include <cmath>'; sed '/^I momentPair/,$d' "$A/powers/spectral.cpp"; } >first.hpp
sed '/^int main(/,$d' "$A/reference/profiles.cpp" >profiles.hpp
sed '/^int mass(/,$d' "$A/powers/parity.cpp" >pairs.hpp
for source in excess/basis residue/rotations harmonics/phase harmonics/traces powers/parity score/triples; do
    c++ "${flags[@]}" "$A/$source.cpp" -o "$(basename "$source")"
done
c++ "${flags[@]}" "$A/slices/differences.cpp" -o differences
c++ "${flags[@]}" "$A/directl3/second.cpp" -o second
cp "$2/levels.txt" "$2/inputs.json" .
for name in signed dense single left right zero scatter6 scatter56 constant alternating field scatterRankOne scatterEdge; do
    ./differences "$name.source" >"$name.min"
    ./basis "$name.source" >"$name.basis"
    ./rotations "$name" raw >"$name.bounds"
    ./traces "$name" >"$name.trace"
    ./phase "$name" "$A/powers/fees.txt" >"$name.harm"
    ./triples "$name" >"$name.trip"
    ./parity "$name" >"$name.par"
    ./second "$name.source" "$A/powers/fees.txt" >"$name.second"
    echo "staged $name"
done
