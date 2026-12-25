#!/bin/bash
# Assembles ../Colex.lean. The TopRows and Model blocks are copied verbatim from their files.
set -eu
cd "$(dirname "$0")"
top=../TopRows.lean
model=../Model.lean
sed -n '518p' "$top" | grep -q '^/-- A cylinder of the colex order'
sed -n '582p' "$top" | grep -q 'suppE fun A'
sed -n '1337p' "$model" | grep -q '^/-- Logical weights'
sed -n '1361p' "$model" | grep -q '^/-- The `m`-subsets'
sed -n '1380p' "$model" | grep -q '^def inRange31'
{
  cat part0_header.lean
  printf 'namespace TopRows\n\n'
  sed -n '518,582p' "$top"
  printf '\nend TopRows\n\n'
  printf 'namespace AkitaOffset\nnamespace C1\n\nsection\n\nopen scoped Classical\n\n'
  sed -n '1337,1338p' "$model"
  printf '\n'
  sed -n '1361,1380p' "$model"
  printf '\nend\n\nend C1\nend AkitaOffset\n\n'
  cat part1_order.lean part2_cylinders.lean part3_signs.lean part4a_counts.lean part4_table.lean part4b_counts.lean part5_axioms.lean
} > ../Colex.lean
