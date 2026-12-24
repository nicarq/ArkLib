#!/bin/bash
# Regenerate hr/params.txt, l3.log, l5.log, finish.log from source, then v2.log on top of them, and diff each against the stored copy.
set -u
R="$(cd "$(dirname "$0")" && pwd)"
D="$(dirname "$(dirname "$R")")"
export PYTHONDONTWRITEBYTECODE=1
cd "$R/hr"
t0=$(date +%s)
python3 -I mkparams.py > params.txt 2> mkparams.log; echo "mkparams exit $?"
cc -O2 -ffp-model=strict -o annealed annealed.c -lpthread -lm 2> cc.log; echo "cc exit $?"
./annealed l3 params.txt > l3.log; echo "l3 exit $?"
./annealed l5 params.txt > l5.log; echo "l5 exit $?"
python3 -I finish.py > finish.log; echo "finish exit $?"
t1=$(date +%s); echo "hr pipeline $((t1-t0)) s"
for f in params.txt mkparams.log l3.log l5.log finish.log; do
  if cmp -s "$f" "$D/hr/$f"; then echo "hr/$f IDENTICAL"; else echo "hr/$f DIFFERS"; fi
done
cd "$R/completeness-v2"
python3 -I v2.py > v2.log; echo "v2 exit $?"
t2=$(date +%s); echo "v2 $((t2-t1)) s"
if cmp -s v2.log "$D/completeness-v2/v2.log"; then echo "completeness-v2/v2.log IDENTICAL"; else echo "completeness-v2/v2.log DIFFERS"; fi
