#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
shifts="$here/../shifts"
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-overlap.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
bash "$here/check-lean.sh"
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$here/../columns/signs.cpp" -o signs
nice -n 14 ./signs >signs.txt
nice -n 14 python3 -B "$here/scalar.py" signs.txt >steps.txt
diff -u "$here/steps.txt" steps.txt
nice -n 14 python3 -B "$here/budget_check.py" >budget.log
diff -u "$here/budget.log" budget.log
cat budget.log
nice -n 14 python3 -B "$here/marginals.py" >marginals.log
diff -u "$here/marginals.log" marginals.log
cat marginals.log
nice -n 14 python3 -B "$here/partitions.py" >partitions.log
diff -u "$here/partitions.log" partitions.log
cat partitions.log
nice -n 14 python3 -B "$here/controls.py" >controls.log
diff -u "$here/controls.log" controls.log
cat controls.log
cp "$shifts/../digits/record.hpp" digit_record.hpp
ref="$shifts/../reference"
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
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. -I"$shifts" -I"$shifts/../excess" -I"$shifts/../pivots" probe.cpp -o profiles
nice -n 14 ./profiles
cp root original.root
for n in 6 56; do
    cp "scatter$n.root" root
    nice -n 14 ./profiles "scatter$n"
done
mv original.root root
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$shifts/../excess/basis.cpp" -o basis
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
c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. -I"$shifts" -I"$shifts/../excess" -I"$shifts/../pivots" target.cpp -o target
cp root original.root
for name in scatterRankOne scatterEdge; do
    cp "$name.root" root
    nice -n 14 ./target "$name"
    nice -n 14 ./basis "$name.source" > "$name.basis"
done
mv original.root root
nice -n 14 python3 -B "$here/probe.py" >cases.tsv
diff -u "$here/cases.tsv" cases.tsv
cat cases.tsv
echo "Matched the scalar table, budgets, checks and all thirteen histories."
