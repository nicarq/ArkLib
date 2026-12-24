#!/bin/bash
# Planner runs for completeness-v2 at revision 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719
# (../../pricing/planner-revision.txt). Usage: bash run.sh
B=/tmp/akita-w2/akita/target/release/examples/w2_probe
O=$(cd "$(dirname "$0")" && pwd)
run() { env W2_CAPMUL_4=$1 W2_CAPMUL_5=$2 W2_CAPMUL_T=$3 "$B" plan canonical > "$O/L4x$1_L5x$2_Tx$3.tsv" 2>&1; }
run 1 1 1 &
run 1 1.1 1 &
run 1.02 1 1 &
run 1.02 1.1 1 &
run 1 1.116 1 &
run 1.02 1.116 1 &
wait
