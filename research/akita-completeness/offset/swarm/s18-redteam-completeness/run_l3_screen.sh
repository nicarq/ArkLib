#!/bin/sh
# L3 screen: chains stopped after L3. Seeds 101.. ; 12 threads.
set -u
i=101
for spec in zero const:-8 const:7 alt w1only w2only posrand rows:15 const:-4; do
  ./chain chain $spec 200000 $i 12 1 > logs/l3_$(echo $spec | tr ':' '_').log 2>&1; echo "$spec exit $?"
  i=$((i+1))
done
for spec in pm uniform mult_half lat16 posvar8 sparse; do
  ./chain chain $spec 40000 $i 12 1 > logs/l3_$spec.log 2>&1; echo "$spec exit $?"
  i=$((i+1))
done
