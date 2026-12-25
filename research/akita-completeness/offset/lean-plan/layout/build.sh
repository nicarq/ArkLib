#!/bin/bash
# Assembles ../Layout.lean. Lines 11 to 3293 of ../Derivation.lean are copied verbatim.
set -eu
cd "$(dirname "$0")"
src=../Derivation.lean
out=${1:-../Layout.lean}
test "$(sed -n '11p' "$src")" = "open Finset"
test "$(sed -n '3291p' "$src")" = "end AkitaOffset"
test "$(sed -n '3293p' "$src")" = "end"
{
  cat part0_header.lean
  sed -n '11,3293p' "$src"
  printf '\n'
  cat part1_layout.lean
} > "$out"
