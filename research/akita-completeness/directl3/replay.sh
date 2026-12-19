#!/bin/bash
set -euo pipefail
umask 077
ulimit -c 0
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
if [[ $# -gt 1 || ( $# -eq 1 && "${1:-}" != "--local" ) ]]; then
    echo "Usage: bash directl3/replay.sh [--local]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/check-lean.sh"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/akita-directl3.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
(
    cd "$scratch"
    bash "$here/../slices/reconstruct.sh"
    bash "$here/check-prices.sh"
)
if [[ $# -eq 0 ]]; then
    bash "$here/../blockcover/replay.sh"
fi
echo "Matched the direct L3 prices, column bounds and image comparisons."
