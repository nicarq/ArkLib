#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
here=$(cd "$(dirname "$0")" && pwd)
root="$here/.."
cp "$root/digits/record.hpp" digit_record.hpp
sed -e '/^int main(/,$d' -e 's/template<bool Low>/template<bool Low, int Cut=3>/' \
    -e 's/Low?16:3/Low?16:Cut/' "$root/residue/rotations.cpp" >rotations.hpp
{ echo '#include <cmath>'; sed '/^I momentPair/,$d' "$root/powers/spectral.cpp"; } >first.hpp
flags=(-O3 -std=c++17 -Wall -Wextra -Werror -I.)
for source in excess/basis residue/rotations harmonics/phase harmonics/traces; do
    c++ "${flags[@]}" "$root/$source.cpp" -o "$(basename "$source")"
done
mkdir fixture56
(
    cd fixture56
    python3 -B "$root/reference/stage.py" >stage.log
    diff -u "$root/reference/stage.log" stage.log
    python3 -B "$here/rank_fixture.py"
    c++ "${flags[@]}" -I.. -I"$root/excess" "$root/score/prefix.cpp" -o prefix
    nice -n 14 ./prefix ../rank56
)
nice -n 14 ./basis rank56.source >rank56.basis
nice -n 14 ./rotations rank56 raw >rank56.bounds
nice -n 14 ./traces rank56 >rank56.trace
nice -n 14 ./phase rank56 "$root/powers/fees.txt" >rank56.harm
shasum -a 256 rank56.{source,basis,bounds,trace,harm,images}
