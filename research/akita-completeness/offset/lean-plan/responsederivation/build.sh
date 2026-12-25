#!/bin/bash
# Assembles ../ResponseDerivation.lean. Lines 11 to 4037 of ../Layout.lean are copied verbatim.
set -eu
cd "$(dirname "$0")"
src=../Layout.lean
out=${1:-../ResponseDerivation.lean}
test "$(sed -n '11p' "$src")" = "open Finset"
test "$(sed -n '4035p' "$src")" = "end AkitaOffset"
test "$(sed -n '4037p' "$src")" = "end"
{
  cat part0_header.lean
  sed -n '11,4037p' "$src"
  printf '\n'
  cat part1_generic.lean part2_c1.lean
} > "$out"
