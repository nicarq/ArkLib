#!/bin/sh
# usage: run_seeds.sh SEED  -- analyze one extra random-seed dump
s=$1
cd "$(dirname "$0")"
VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 /tmp/refv2b-venv/bin/python -I analyze.py /tmp/akita-swarm/s11-dumps/seed$s > seeds/analyze.seed$s.log 2>&1
echo "seed$s exit=$? holds=$(grep -c ^HOLDS seeds/analyze.seed$s.log) fails=$(grep -c ^FAILS seeds/analyze.seed$s.log)"
