set -eu
P=$(cd "$(dirname "$0")" && pwd)
cd "$P"
. "$P/env"
test ! -e "$P/runs" && test ! -e "$P/rust-old" || { echo "Copy scripts and pin to a new empty work directory first" >&2; exit 2; }
mkdir -p "$P/rust-old" "$P/tmp"
A="${AKITA_SOURCE:-$HOME/.cargo/git/checkouts/akita-deccb47facf8d8da/999b59f}"
git -C "$A" archive "$(cat pin)" | tar -x -C "$P/rust-old"
cp driver.rs rust-old/crates/akita-pcs/examples/measure_opening.rs
bash build.sh >build.log 2>&1
bash launch.sh stock random
python3 -B instrument.py
bash build.sh >build3.log 2>&1
rustc -C opt-level=2 -C overflow-checks=y --edition=2024 delta.rs
bash run.sh
cp pairs.csv pinned-pairs.csv
cp deltas.csv pinned-deltas.csv
python3 -B iid.py >iid.log 2>&1
python3 -B audit.py
python3 -B controls.py
python3 -B summarize.py
python3 -B evidence.py
