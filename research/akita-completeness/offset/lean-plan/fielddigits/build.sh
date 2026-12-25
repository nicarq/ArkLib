#!/bin/bash
# Assembles ../FieldDigits.lean. The restated definitions are copied verbatim from the checked
# files ../Bernstein.lean and ../Model.lean; tables.lean comes from gen.py.
set -eu
cd "$(dirname "$0")"
bern=../Bernstein.lean
model=../Model.lean
python3 -B gen.py > constants.log
{
  cat part0_header.lean
  sed -n '231,255p' "$bern"
  printf '\nend FinProb\n\nnamespace FinProb\n\n'
  sed -n '387,396p' "$bern"
  printf '\nend Uniform\n\n'
  sed -n '527,529p' "$bern"
  printf '\nend FinProb\n\nend Chain\n\n'
  sed -n '321,332p' "$model"
  printf '\nnamespace AkitaOffset\n\n'
  sed -n '398,400p' "$model"
  printf '\n'
  sed -n '1291,1318p' "$model"
  printf '\nend C1\n\nend AkitaOffset\n\n'
  cat part1_dp.lean
  cat tables.lean
  cat part2_laws.lean
} > ../FieldDigits.lean
