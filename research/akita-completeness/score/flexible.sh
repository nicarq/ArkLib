#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-flexible.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
root="$here/.."
cp "$root/digits/record.hpp" digit_record.hpp
sed -e '/^int main(/,$d' -e 's/template<bool Low>/template<bool Low, int Cut=3>/' \
    -e 's/Low?16:3/Low?16:Cut/' "$root/residue/rotations.cpp" >rotations.hpp
{ echo '#include <cmath>'; sed '/^I momentPair/,$d' "$root/powers/spectral.cpp"; } >first.hpp

flags=(-O3 -std=c++17 -Wall -Wextra -Werror -I.)
python3 -B "$root/reference/stage.py" >stage.log
diff -u "$root/reference/stage.log" stage.log
sed '/^int main(/,$d' "$root/reference/profiles.cpp" >profiles.hpp
for source in excess/basis residue/rotations harmonics/phase harmonics/traces powers/parity score/triples; do
    c++ "${flags[@]}" "$root/$source.cpp" -o "$(basename "$source")"
done
c++ "${flags[@]}" -I"$root/pivots" -I"$root/excess" "$here/repeated.cpp" -o repeated
nice -n 14 ./repeated
for name in constant alternating field; do
    nice -n 14 ./basis "$name.source" >"$name.basis"
    nice -n 14 ./rotations "$name" raw >"$name.bounds"
    nice -n 14 ./traces "$name" >"$name.trace"
    nice -n 14 ./phase "$name" "$root/powers/fees.txt" >"$name.harm"
    nice -n 14 ./triples "$name" >"$name.trip"
    nice -n 14 ./parity "$name" >"$name.par"
    echo "Rebuilt $name and checked rotations."
done
nice -n 14 python3 -B "$here/flexible.py" >flexible.log
diff -u "$here/flexible.log" flexible.log
cat flexible.log
echo "Matched the three earlier inputs with exceptional columns."
