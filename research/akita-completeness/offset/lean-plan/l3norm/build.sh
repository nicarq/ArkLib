#!/bin/bash
# Assembles ../L3Norm.lean. The blocks of L4Entry.lean, FieldDigits.lean, Colex.lean and
# packenergy/part1_pack.lean are copied by line range; the first and last line of each range are
# tested so that a shifted source fails the build. `./build.sh prelude` writes only the copied
# blocks to stdout (used by dev.sh).
set -eu
cd "$(dirname "$0")"
l4=../L4Entry.lean
field=../FieldDigits.lean
colex=../Colex.lean
packp=../packenergy/part1_pack.lean
expect() { test "$(sed -n "$2p" "$1")" = "$3" || { echo "line $2 of $1 moved" >&2; exit 1; }; }
expect "$l4" 10 'open Finset'
expect "$l4" 3679 'end'
expect "$field" 123 'namespace FieldDigits'
expect "$field" 1071 'end FieldDigits'
expect "$colex" 24 'namespace TopRows'
expect "$colex" 92 'end TopRows'
expect "$colex" 130 'namespace ColexLaw'
expect "$colex" 966 'end ColexLaw'
expect "$packp" 1 'namespace AkitaOffset'
expect "$packp" 129 '  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]'
prelude() {
  cat part0_header.lean
  sed -n '10,3679p' "$l4"
  printf '\nopen scoped Classical\n\nnoncomputable section\n\n'
  sed -n '123,1071p' "$field"
  printf '\n'
  sed -n '1,129p' "$packp"
  printf '\nend C1\n\nend AkitaOffset\n\nend\n\n'
  sed -n '24,92p' "$colex"
  printf '\n'
  sed -n '130,966p' "$colex"
  printf '\n'
}
if [ "${1:-}" = prelude ]; then prelude; exit 0; fi
{
  prelude
  for f in part[1-9]*.lean; do
    grep -v '^import ' "$f"
    printf '\n'
  done
} > ../L3Norm.lean
