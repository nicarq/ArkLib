#!/bin/sh
# Reproduces every log in this directory. Work files go to $WORK (default /tmp/range_run).
# Needs python3 (stdlib only) and a C compiler; the C tools start 30 threads.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
WORK=${WORK:-/tmp/range_run}
CERT=$HERE/../../refs/cert_d128_w31_gamma13.json
mkdir -p "$WORK"
cd "$HERE"

python3 gen_inputs.py "$WORK/inputs" 8 > gen_inputs.log
python3 params.py "$WORK/params" > params.log
cc -O2 -ffp-model=strict -Wall -o "$WORK/tail" tail.c -lpthread -lm
cc -O2 -ffp-model=strict -Wall -o "$WORK/exact" exact.c -lpthread -lm

: > exact.log
: > bd.log
for i in 0 1 2 3 4 5 6 7; do
  printf 'sample %s: ' "$i" >> exact.log
  "$WORK/exact" l3 "$WORK/params/params_l3.txt" "$WORK/inputs/s3_$i.bin" >> exact.log
  printf 'sample %s: ' "$i" >> exact.log
  "$WORK/exact" l5 "$WORK/params/params_l5.txt" "$WORK/inputs/s5_$i.bin" 12 25 >> exact.log
  printf 'sample %s: ' "$i" >> bd.log
  "$WORK/tail" l3bound "$WORK/params/params_l3.txt" "$WORK/inputs/s3_$i.bin" >> bd.log
  printf 'sample %s: ' "$i" >> bd.log
  "$WORK/tail" l5bound "$WORK/params/params_l5.txt" "$WORK/inputs/s5_$i.bin" 12 25 >> bd.log
done

{
  "$WORK/tail" l3mc "$WORK/params/params_l3.txt" "$WORK/inputs/s3_0.bin" 30000 1
  "$WORK/tail" l5mc "$WORK/inputs/s5_0.bin" 600000 2
} > mc.log

python3 alpha.py 60 "$CERT" > alpha.log
python3 chain.py > chain.log
python3 chain.py 0.16 0.01 0.035  0.09 0.01 0.025  0.36 0.01 0.15 > chain_cases.log
