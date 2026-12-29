set -eu
P=$(cd "$(dirname "$0")" && pwd)
. "$P/env"
mkdir -p "$TMPDIR"
cd "$P/rust-old"
cargo build --release --offline --locked -p akita-pcs --example measure_opening
