#!/bin/bash
# Build the L2 prefix of one root family and the certificate inputs that
# directl3/check-prices.sh builds for the six saved prefixes.
# Usage: bash run.sh STAGED WORK FAMILY [SEED]
#   STAGED  a directory prepared by slices/reconstruct.sh (tools, levels.txt, separate/)
#   WORK    output directory; NAME.source, NAME.images and the tool outputs land here
#   SEED    0 reuses the reference setup, masks and point; k>0 uses moving/root.py seed k
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
staged=$(cd "$1" && pwd)
mkdir -p "$2"
work=$(cd "$2" && pwd)
family=$3
seed=${4:-0}
name="${family}_s${seed}"
flags=(-O3 -std=c++17 -Wall -Wextra -Werror -I.)

shared() {
    test -e "$2" || ln -s "$1" "$2" 2>/dev/null || test -e "$2"
}
for tool in basis rotations phase traces parity triples differences second; do
    shared "$staged/$tool" "$work/$tool"
done
shared "$staged/levels.txt" "$work/levels.txt"
shared "$root/digits/record.hpp" "$work/digit_record.hpp"

dir="$work/$name"
rm -rf "$dir"
mkdir "$dir"
cd "$dir"
for f in after assembly.hpp before windows tools.hpp; do cp "$staged/separate/$f" .; done
cp -R "$staged/separate/model" model
python3 -B "$here/families.py" "$family" >root
count=$(wc -l <root | tr -d ' ')
sed -e 's/abs(a.s)==1/(a.s!=0\&\&-64<=a.s\&\&a.s<=63)/' \
    -e "s/entries.size()==56/entries.size()==$count/" \
    "$root/moving/points.hpp" >model/moving/points.hpp
grep -q "entries.size()==$count" model/moving/points.hpp
if [[ "$seed" == 0 ]]; then
    for f in fixture masks points; do cp "$staged/separate/$f" .; done
else
    python3 -B - "$root/moving" "$seed" <<'PY'
import sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
from root import stream, challenges, tape
k = int(sys.argv[2])
for name, fn in (("points", stream), ("masks", challenges), ("fixture", tape)):
    Path(name).write_bytes(fn(k))
PY
fi
c++ "${flags[@]}" -I.. -I"$root/excess" "$root/score/prefix.cpp" -o prefix
start=$SECONDS
./prefix "../$name"
echo "$name prefix seconds $((SECONDS-start)) root entries $count"
rm -f fixture root prefix

cd "$work"
./differences "$name.source" >"$name.min"
./basis "$name.source" >"$name.basis"
./rotations "$name" raw >"$name.bounds"
./traces "$name" >"$name.trace"
./phase "$name" "$root/powers/fees.txt" >"$name.harm"
./triples "$name" >"$name.trip"
./parity "$name" >"$name.par"
./second "$name.source" "$root/powers/fees.txt" >"$name.second"
echo "$name done in $((SECONDS-start)) seconds"
