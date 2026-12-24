#!/bin/bash
# Planner runs for L4 cap raises on top of C* (L5 x4, T x1.3). Revision: ../../pricing/planner-revision.txt.
B=/tmp/akita-w2/akita/target/release/examples/w2_probe
O=$(dirname "$0")
for f in 1.02 1.5 2 2.5 3 4 5 6; do
  ( env W2_CAPMUL_4=$f W2_CAPMUL_5=4 W2_CAPMUL_T=1.3 $B plan canonical > $O/L4x${f}_L5x4_Tx1.3.tsv 2>&1 ) &
done
wait
