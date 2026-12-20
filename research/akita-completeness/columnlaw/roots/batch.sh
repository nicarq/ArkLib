#!/bin/bash
# Build many root families in parallel, then price them.
# Usage: bash batch.sh STAGED WORK JOBS SEED FAMILY...
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export BATCH_HERE=$here BATCH_STAGED=$1 BATCH_WORK=$2 BATCH_SEED=$4
jobs=$3
shift 4
mkdir -p "$BATCH_WORK/logs"
printf '%s\n' "$@" | xargs -n 1 -P "$jobs" bash -c '
    log="$BATCH_WORK/logs/${0}_s$BATCH_SEED.log"
    bash "$BATCH_HERE/run.sh" "$BATCH_STAGED" "$BATCH_WORK" "$0" "$BATCH_SEED" >"$log" 2>&1 ||
        echo "$0 seed $BATCH_SEED FAILED, see $log"'
cd "$BATCH_WORK"
for family in "$@"; do
    test -f "${family}_s$BATCH_SEED.second" && python3 -B "$here/charge.py" "${family}_s$BATCH_SEED"
done
