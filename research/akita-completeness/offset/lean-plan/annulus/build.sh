#!/bin/bash
# Assembles offset/lean-plan/Annulus.lean. The definitions of Model.lean and Terminal.lean are
# copied with identical text, because lean-check.sh checks single files.
set -eu
cd "$(dirname "$0")"
{
  cat part0_pool.lean
  printf '\n/-! ## 4. Definitions of `Model.lean`, lines 1360 to 1408, restated with identical text -/\n\n'
  sed -n '1360,1408p' ../Model.lean
  awk '/@@TERMINAL@@/ { system("sed -n 4122,4150p ../Terminal.lean"); next } { print }' part1_model.lean
} > ../Annulus.lean
