#!/bin/bash
# Assembles ../Model.lean. The Chain and Target blocks are copied verbatim from their files.
set -eu
cd "$(dirname "$0")"
chain=../../swarm/s15-lean-probability/Chain.lean
target=../Target.lean
{
  cat part0_header.lean
  sed -n '16,316p' "$chain"
  printf 'end Chain\n\n'
  printf 'namespace OffsetDigit\n\n'
  sed -n '19,26p' ../../lean/OffsetDigits.lean
  printf '\nend OffsetDigit\n\n'
  sed -n '14,74p' "$target"
  printf '\n'
  cat part1_toolkit.lean part2_spec.lean part3_c1.lean part4_rows.lean
} > ../Model.lean
