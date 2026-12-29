set -eu
P=$(cd "$(dirname "$0")" && pwd)
cd "$P"
O="${1:?Pass the original model directory}"
export TMPDIR="$P/tmp"
mkdir -p tmp
cmp runs/random/proof cross/proof
cmp runs/random/commitment cross/commitment
cmp runs/random/tape.u32 cross/setup.u32
python3 -B model/original/roots.py --emit model/original/Roots.lean
cmp model/original/Roots.lean "$O/Roots.lean"
python3 -B sample.py "$O"
python3 -B points.py
python3 -B f_layout.py
clang++ -std=c++20 -O3 source.cpp -o source
./source random
python3 -B special-check.py
./source sparse
