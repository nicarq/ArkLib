set -eu
P=$(cd "$(dirname "$0")" && pwd)
. "$P/env"
export RUN_FOLDER="$P/runs/$1"
export FPRIME_INPUT="$2" FPRIME_SEED="${3:-1}"
export HOME="$RUN_FOLDER/home" LOCALAPPDATA="$RUN_FOLDER/home"
mkdir -p "$HOME"
cd "$P/rust-old"
exec /usr/bin/time -l "$P/target/release/examples/measure_opening" >"$RUN_FOLDER/stdout" 2>"$RUN_FOLDER/stderr"
