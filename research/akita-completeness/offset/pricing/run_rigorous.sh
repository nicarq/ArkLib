#!/bin/bash
# Usage: run_rigorous.sh ; reruns the rigorous planner variants, one log per variant.
B=/tmp/akita-w2/akita/target/release/examples/w2_probe
O=/tmp/akita-w2/runs
run() { name=$1; pv=$2; shift 2; ( env "$@" $B plan $pv > $O/$name.tsv 2>&1 ) & }
run canonical canonical W2_NONE=1
run disabled disabled W2_NONE=1
run disabled_packed disabled W2_PACKED=1
run disabled_packed_from3 disabled W2_PACKED=1 W2_FROM_LEVEL=3
run k10 canonical W2_K10=1
run k10_from3 canonical W2_K10=1 W2_FROM_LEVEL=3
run k9_from3 canonical W2_K9=1 W2_FROM_LEVEL=3
run k9 canonical W2_K9=1
run detonly_from3 disabled W2_PACKED=1 W2_DETONLY=1 W2_FROM_LEVEL=3
wait
