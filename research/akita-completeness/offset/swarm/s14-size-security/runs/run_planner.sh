#!/bin/bash
# Runs the published-row probe and the planner search in the pristine and patched worktrees with every W2 flag unset, then the C1 run.
B=/tmp/akita-swarm/s14-size-security
O=$B/out
for v in pristine patched; do
  (cd $B/$v && env -u W2_K10 -u W2_K9 -u W2_DETONLY -u W2_PACKED -u W2_GALOIS -u W2_FROM_LEVEL -u W2_CAPMUL_4 -u W2_CAPMUL_5 -u W2_CAPMUL_T $B/bin/w2_probe_$v published > $O/published_$v.tsv 2>&1; echo "published_$v exit=$?")
  (cd $B/$v && env -u W2_K10 -u W2_K9 -u W2_DETONLY -u W2_PACKED -u W2_GALOIS -u W2_FROM_LEVEL -u W2_CAPMUL_4 -u W2_CAPMUL_5 -u W2_CAPMUL_T $B/bin/w2_probe_$v plan canonical > $O/plan_$v.tsv 2>&1; echo "plan_$v exit=$?")
  (cd $B/$v && $B/bin/w2_probe_$v fixed > $O/fixed_$v.tsv 2>&1; echo "fixed_$v exit=$?")
done
(cd $B/patched && W2_CAPMUL_5=1.1 $B/bin/w2_probe_patched plan canonical > $O/plan_patched_C1.tsv 2>&1; echo "plan_patched_C1 exit=$?")
(cd $B/pristine && W2_CAPMUL_5=1.1 W2_K10=1 W2_K9=1 $B/bin/w2_probe_pristine plan canonical > $O/plan_pristine_envset.tsv 2>&1; echo "plan_pristine_envset exit=$?")
