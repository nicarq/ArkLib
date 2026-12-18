#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-score.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
bash "$here/check-lean.sh"
for file in tariff controls; do
    nice -n 14 python3 -B "$here/$file.py" >"$file.log"
    diff -u "$here/$file.log" "$file.log"
    cat "$file.log"
done
root="$here/.."
cp "$root/digits/record.hpp" digit_record.hpp
sed -e '/^int main(/,$d' -e 's/template<bool Low>/template<bool Low, int Cut=3>/' \
    -e 's/Low?16:3/Low?16:Cut/' "$root/residue/rotations.cpp" >rotations.hpp
{ echo '#include <cmath>'; sed '/^I momentPair/,$d' "$root/powers/spectral.cpp"; } >first.hpp
sed '/^int main(/,$d' "$here/triples.cpp" >distance.hpp
flags=(-O3 -std=c++17 -Wall -Wextra -Werror -I.)
for source in excess/basis residue/rotations harmonics/phase harmonics/traces \
        powers/spectral powers/parity score/triples; do
    c++ "${flags[@]}" "$root/$source.cpp" -o "$(basename "$source")"
done
c++ "${flags[@]}" "$here/compare.cpp" -o compare-distances
./compare-distances
for name in separate two repeat; do
    mkdir "$name"
    (
        cd "$name"
        python3 -B "$root/reference/stage.py" >stage.log
        diff -u "$root/reference/stage.log" stage.log
        python3 -B "$root/response/fixture.py" "$name"
        c++ "${flags[@]}" -I.. -I"$root/excess" "$here/prefix.cpp" -o prefix
        nice -n 14 ./prefix "../$name"
    )
    nice -n 14 ./basis "$name.source" >"$name.basis"
    nice -n 14 ./rotations "$name" raw >"$name.bounds"
    nice -n 14 ./traces "$name" >"$name.trace"
    nice -n 14 ./phase "$name" "$root/powers/fees.txt" >"$name.harm"
    nice -n 14 ./triples "$name" >"$name.trip"
    nice -n 14 ./parity "$name" >"$name.par"
    nice -n 14 ./spectral "$name" "$root/powers/fees.txt" >"$name.mid"
    echo "Rebuilt the prefix and seven supporting tables for $name."
done
nice -n 14 python3 -B "$here/examples.py" >examples.log
diff -u "$here/examples.log" examples.log
grep -E 'previous harmonic policy|maximum cell' examples.log
echo "Matched three root reconstructions and preselection bounds."
