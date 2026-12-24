#!/bin/sh
# Monte Carlo runs of sim.py: 250 chains per job, 28 jobs in parallel. Output: out/<input>_<seed>.json
set -e
cd "$(dirname "$0")"
PY=${PY:-/tmp/refv2b-venv/bin/python}
mkdir -p out
jobs() {
  for d in dense_s0 const_64 dig64_pt_zero single_one digset_m16_0 reach_v4_k32_per2 zero; do
    n=8; [ "$d" = dense_s0 ] && n=32
    i=0; while [ $i -lt $n ]; do echo "dump:/tmp/akita-w6/runs/dump_$d/dump dump_$d $((1000 + i))"; i=$((i + 1)); done
  done
  for s in ext_m8 ext_p7 alt mult_half uniform equal_rand zero sparse; do
    n=8; [ "$s" = ext_m8 ] && n=32
    i=0; while [ $i -lt $n ]; do echo "syn:$s syn_$s $((2000 + i))"; i=$((i + 1)); done
  done
}
jobs | xargs -P 28 -L 1 sh -c 'VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 '"$PY"' -I sim.py "$0" 250 "$2" > out/"$1"_"$2".json'
