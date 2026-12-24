#!/bin/sh
# Final runs. One line per run in logs/run_final.out with the exit code. 12 threads; thread t of a run with
# seed s uses the generator seeded s*1000003 + t.
set -u
T=12
run() { name=$1; shift; ./chain "$@" > logs/$name.log 2>&1; echo "$name: ./chain $* -> exit $?"; }
run chain_m8        chain const:-8 1000000 1001 $T
run chain_zero      chain zero       200000 1002 $T
run chain_alt       chain alt        200000 1003 $T
run chain_p7        chain const:7    200000 1004 $T
run chain_w2only    chain w2only     200000 1005 $T
run l23_posvar8     chain posvar8    100000 1006 $T 1
run chain_pm        chain pm          20000 1007 $T
run chain_uniform   chain uniform     20000 1008 $T
run chain_lat16     chain lat16       20000 1009 $T
run chain_multhalf  chain mult_half   20000 1010 $T
run chain_sparse    chain sparse      20000 1011 $T
i=1020
for d in dense_s0 const_64 dig64_pt_zero digset_m16_0 single_one reach_v4_k32_per2; do
  run chain_dump_$d chain dump:/tmp/akita-w6/runs/dump_$d/dump/l3908608.i8 10000 $i $T
  i=$((i+1))
done
run s4_pos64   s4 pos:64  2000000 1101 $T
run s4_tone0   s4 tone:0   400000 1102 $T
run s4_tone5   s4 tone:5   400000 1103 $T
run s4_flat    s4 flat     400000 1104 $T
run sT_tone0   sT tone:0   400000 1111 $T
run sT_one0    sT one:0    400000 1112 $T
run sT_tone9   sT tone:9   400000 1113 $T
run sT_flat    sT flat     400000 1114 $T
