#!/bin/bash
# Assembles offset/lean-plan/L5Range.lean. Usage: bash build.sh [output file]
set -eu
cd "$(dirname "$0")"
out=${1:-../L5Range.lean}
anchor() { [ "$(sed -n "$2p" "$1")" = "$3" ] || { echo "$1 line $2 moved" >&2; exit 1; }; }
anchor ../PackedConv.lean 18 "section Pack"
anchor ../PackedConv.lean 155 "end Pack"
anchor ../MaskLawExact.lean 1 "import Mathlib"
first_print=$(grep -n '^#print axioms' ../MaskLawExact.lean | head -1 | cut -d: -f1)
{
  cat part0_header.lean
  sed -n '18,155p' ../PackedConv.lean
  cat partA1.lean partA2.lean partA3.lean partA4.lean
  bash buildtop.sh
  cat partB1.lean partB2.lean partB3.lean
  printf '\nend L5Range\n\n/-! # Restated: `MaskLawExact.lean` -/\n'
  sed -n "2,$((first_print - 1))p" ../MaskLawExact.lean
  cat partC.lean partZ.lean
} > "$out"
