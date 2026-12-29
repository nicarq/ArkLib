set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
research=$(cd "$here/../.." && pwd)
source_tree="${AKITA_SOURCE:-$HOME/.cargo/git/checkouts/akita-deccb47facf8d8da/999b59f}"
mkdir "${1:?Pass a new working directory}"
cd "$1"
root=$PWD
cp "$here"/*.{cpp,py} "$here/check.sh" "$here"/../paired/{driver.rs,env,build.sh,launch.sh,pin} .
mkdir -p tmp rust-old model/original
cp "$research/tables.py" model/
cp "$research/original/roots.py" model/original/
git -C "$source_tree" archive "$(cat pin)" | tar -xf - -C rust-old
cp driver.rs rust-old/crates/akita-pcs/examples/measure_opening.rs
unset PAIR_TAPE S11_DUMP
bash build.sh
bash launch.sh clean random
cp "$here/../paired/instrument.py" logger.py
python3 -I -B logger.py
bash build.sh
bash launch.sh logger random
ln -s runs/logger cross
cmp runs/clean/proof cross/proof
cmp runs/clean/commitment cross/commitment
git -C "$source_tree" archive "$(cat pin)" crates | tar -xf - -C rust-old
cp driver.rs rust-old/crates/akita-pcs/examples/measure_opening.rs
(cd rust-old && git apply --include='crates/akita-challenges/src/lib.rs' \
    --include='crates/akita-challenges/src/s11.rs' \
    --include='crates/akita-cpu-backend/src/opaque/fold.rs' \
    --include='crates/akita-cpu-backend/src/opaque/recursive/witness/recursive_kernels.rs' \
    --include='crates/akita-cpu-backend/src/opaque/witness_build/finalize.rs' \
    --include='crates/akita-cpu-backend/src/opaque/witness_build/prepared_openings.rs' \
    "$research/offset/swarm/s11-layout-premises/instrument.patch")
python3 -I -B instrument.py
bash build.sh
S11_DUMP="$root/runs/random" bash launch.sh random random
python3 -I -B special.py
bash build.sh
S11_DUMP="$root/runs/sparse" bash launch.sh sparse sparse
bash check.sh "$research/original"
