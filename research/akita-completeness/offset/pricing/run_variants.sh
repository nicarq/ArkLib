#!/bin/bash
# Usage: run_variants.sh ; runs planner variants in parallel, one log per variant.
B=/tmp/akita-w2/akita/target/release/examples/w2_probe
O=/tmp/akita-w2/runs
run() { name=$1; shift; ( env "$@" $B plan $PV > $O/$name.tsv 2>&1 ) & }
PV=canonical run canonical W2_NONE=1
PV=disabled run disabled W2_NONE=1
PV=disabled run disabled_packed W2_PACKED=1
PV=disabled run disabled_packed_detonly W2_PACKED=1 W2_DETONLY=1
PV=canonical run k10 W2_K10=1
PV=canonical run k10_detonly W2_K10=1 W2_DETONLY=1
wait
for f in 1.1 1.25 1.5 2 3; do
  PV=canonical run capmul_L4_$f W2_CAPMUL_4=$f
  PV=canonical run capmul_L5_$f W2_CAPMUL_5=$f
  PV=canonical run capmul_T_$f W2_CAPMUL_T=$f
  PV=canonical run capmul_all_$f W2_CAPMUL_4=$f W2_CAPMUL_5=$f W2_CAPMUL_T=$f
done
wait
