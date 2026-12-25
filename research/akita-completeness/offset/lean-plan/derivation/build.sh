#!/bin/bash
# Assembles ../Derivation.lean. The model block is copied verbatim from ../Model.lean.
set -eu
cd "$(dirname "$0")"
model=../Model.lean
out=${1:-../Derivation.lean}
{
  cat part0_header.lean
  sed -n '13,1904p' "$model"
  printf '\n'
  sed -n '2524,2538p' "$model"
  printf '\n'
  for f in "${@:2}"; do cat "$f"; done
  if [ $# -lt 2 ]; then cat part1_tools.lean part2_transfer.lean part3_sampler.lean part4_c1.lean; fi
} > "$out"
