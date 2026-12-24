#!/bin/bash
# Rerun the covariance and annulus scripts of archive B (read only) and diff each output against its stored result.
set -u
A=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-l3-column-marginal/research/akita-completeness
OUT="$(cd "$(dirname "$0")" && pwd)"
export PYTHONDONTWRITEBYTECODE=1
cd "$A"
shasum -a 256 -c refs/sha256.txt > "$OUT/sha256.log" 2>&1; echo "sha256 exit $?"
for pair in tables.py:tables.json moments.py:moments.json verify_moments.py:second-moments.txt fourier.py:fourier.json certificate.py:bounds.json crosscheck.py:crosscheck.json; do
  src=${pair%%:*}; dst=${pair##*:}
  start=$(date +%s)
  python3 -B "$src" > "$OUT/$dst" 2> "$OUT/$src.err"; rc=$?
  end=$(date +%s)
  if diff -q "results/$dst" "$OUT/$dst" > /dev/null; then same=IDENTICAL; else same=DIFFERS; fi
  echo "$src exit $rc, $((end-start)) s, output vs results/$dst: $same"
done
