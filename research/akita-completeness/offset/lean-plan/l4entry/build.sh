#!/bin/bash
# Assembles ../L4Entry.lean. The OffsetDigit, Chain, Bernstein and C1 model blocks are copied
# verbatim from their files.
set -eu
cd "$(dirname "$0")"
chain=../../swarm/s15-lean-probability/Chain.lean
digits=../../lean/OffsetDigits.lean
bern=../Bernstein.lean
model=../Model.lean
{
  cat part0_header.lean
  sed -n '16,188p' "$digits"
  printf '\nend OffsetDigit\n\n'
  printf 'open scoped Classical\n\nnoncomputable section\n\n'
  sed -n '16,676p' "$chain"
  printf '\n'
  sed -n '231,237p' "$bern"
  printf '\nopen MeasureTheory ProbabilityTheory\n\n'
  sed -n '17,229p' "$bern"
  printf '\nnamespace Chain\n\n'
  sed -n '321,713p' "$bern"
  printf '\n'
  cat part1_tools.lean part2_quad.lean part3_cross.lean part4_norm.lean part5_digits.lean \
    part6_entry.lean part7_numbers.lean part8_core.lean
  printf '/-! ## The definitions of `Model.lean` that `C1.Row4in` reads, restated -/\n\n'
  printf 'namespace AkitaOffset\n\n'
  sed -n '398,400p' "$model"
  printf '\n'
  sed -n '1291,1507p' "$model"
  printf '\n'
  sed -n '1636,1666p' "$model"
  printf '\n'
  sed -n '1674,1702p' "$model"
  printf '\n'
  sed -n '1747,1755p' "$model"
  printf '\n'
  sed -n '1775,1800p' "$model"
  printf '\n'
  sed -n '1956,1957p' "$model"
  printf '\n'
  sed -n '1961,1962p' "$model"
  printf '\n'
  sed -n '2016,2020p' "$model"
  printf '\n'
  sed -n '2038,2042p' "$model"
  printf '\nend C1\n\nend AkitaOffset\n\n'
  cat "$@"
} > ../L4Entry.lean
