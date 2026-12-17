#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/akita-families.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
ref="$here/../reference"
python3 -B "$ref/stage.py" >stage.log
diff -u "$ref/stage.log" stage.log
head -1 stage.log
sed '/^int main(/,$d' "$ref/profiles.cpp" >profiles.hpp
for tool in generate rank preserve; do
    c++ -O3 -std=c++17 -Wall -Wextra -Werror -I. "$here/$tool.cpp" -o "$tool"
done
printf 'case\tindependent\tlinked\tdirections\tshifts\tdeficit_rank\tscalar_rank\n' >ranks.tsv
for name in field constant alternating; do
    nice -n 14 ./generate "$name"
    nice -n 14 ./preserve "$name"
    cmp "$name.source" "$name.verified"
    nice -n 14 ./rank "$name" >>ranks.tsv
done
shasum -a 256 --check "$here/directions.sha256"
diff -u "$here/ranks.tsv" ranks.tsv
cat ranks.tsv
nice -n 14 python3 -B "$ref/minors.py"
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$here/../excess/basis.cpp" -o basis
for name in field constant alternating; do
    nice -n 14 ./basis "$name.source" >"$name.basis"
done
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$here/../residue/rotations.cpp" -o rotations
for source in *.source; do
    name=${source%.source}
    nice -n 14 ./rotations "$name" residue >"$name.bounds"
done
nice -n 14 python3 -B "$here/../powers/constants.py"
sed -e '/^int main(/,$d' -e 's/template<bool Low>/template<bool Low, int Cut=3>/' \
    -e 's/Low?16:3/Low?16:Cut/' "$here/../residue/rotations.cpp" >rotations.hpp
c++ -std=c++17 -O3 -Wall -Wextra -Werror -I. "$here/../powers/spectral.cpp" -o spectral
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$here/../powers/parity.cpp" -o parity
for name in field constant alternating; do
    nice -n 14 ./spectral "$name" "$here/../powers/fees.txt" >"$name.mid"
    nice -n 14 ./parity "$name" >"$name.par"
    echo "Checked both planes of $name."
done
{ echo '#include <cmath>'; sed '/^I momentPair/,$d' "$here/../powers/spectral.cpp"; } >first.hpp
c++ -O3 -Wall -Wextra -Werror -std=c++17 -I. "$here/../harmonics/traces.cpp" -o traces
c++ -O3 -Wall -Wextra -Werror -std=c++17 -I. "$here/../harmonics/phase.cpp" -o phase
for source in *.source; do
    name=${source%.source}
    nice -n 14 ./traces "$name" >"$name.trace"
done
for name in field constant alternating; do
    nice -n 14 ./phase "$name" "$here/../powers/fees.txt" >"$name.harm"
    echo "Checked the harmonic tables of $name."
done
nice -n 14 python3 -B "$here/prices_all.py" >prices.tsv
diff -u "$here/prices.tsv" prices.tsv
nice -n 14 python3 -B "$here/marginals.py" >marginals.tsv
diff -u "$here/marginals.tsv" marginals.tsv
cat marginals.tsv
nice -n 14 python3 -B "$here/crosscheck.py"
echo 'Replayed the setup directions, ranks and prices for all three inputs.'
