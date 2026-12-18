#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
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
c++ "${flags[@]}" -I"$root/pivots" -I"$root/excess" "$root/score/repeated.cpp" -o repeated
nice -n 14 ./repeated
sed '/^int mass(/,$d' "$root/powers/parity.cpp" >pairs.hpp
c++ "${flags[@]}" "$here/differences.cpp" -o differences
for name in separate two repeat constant alternating field; do
    case "$name" in
        separate|two|repeat)
            mkdir "$name"
            (
                cd "$name"
                python3 -B "$root/reference/stage.py" >stage.log
                diff -u "$root/reference/stage.log" stage.log
                python3 -B "$root/response/fixture.py" "$name"
                c++ "${flags[@]}" -I.. -I"$root/excess" "$root/score/prefix.cpp" -o prefix
                nice -n 14 ./prefix "../$name"
            )
            ;;
    esac
    nice -n 14 ./differences "$name.source" >"$name.min"
    nice -n 14 ./basis "$name.source" >"$name.basis"
    nice -n 14 ./rotations "$name" raw >"$name.bounds"
    nice -n 14 ./traces "$name" >"$name.trace"
    nice -n 14 ./phase "$name" "$root/powers/fees.txt" >"$name.harm"
    nice -n 14 ./triples "$name" >"$name.trip"
    nice -n 14 ./parity "$name" >"$name.par"
    echo "Rebuilt $name and checked rotations."
done
c++ "${flags[@]}" "$root/columns/signs.cpp" -o signs
nice -n 14 ./signs >signs.txt
nice -n 14 python3 -B "$here/hits.py" >hits.log
diff -u "$here/hits.log" hits.log
