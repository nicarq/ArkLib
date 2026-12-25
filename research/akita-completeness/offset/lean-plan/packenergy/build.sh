#!/bin/bash
# Assembles ../PackEnergy.lean. The restated definitions are copied by line range from the
# checked files ../Model.lean, ../TopRows.lean and ../FieldDigits.lean; the first and last line of
# each range are tested so that a shifted source fails the build.
set -eu
cd "$(dirname "$0")"
model=../Model.lean
top=../TopRows.lean
field=../FieldDigits.lean
expect() { test "$(sed -n "$2p" "$1")" = "$3" || { echo "line $2 of $1 moved" >&2; exit 1; }; }
expect "$model" 13 'open Finset'
expect "$model" 1968 'def ET (s : St 6) : ℝ := energy 640 (cells lay5 noBin s)'
expect "$top" 915 'structure Packing where'
expect "$top" 925 '  bound : ∀ t, (∀ j, -8 ≤ t j ∧ t j ≤ 7) → ∀ x, pack t x ^ 2 ≤ 256'
expect "$top" 1316 'section Packing128'
expect "$top" 1393 'end Packing128'
expect "$field" 684 'def fE (b δ : ℕ) (v : Zq) : ℝ := ∑ i ∈ range δ, (digit b δ (fieldRep b δ v) i : ℝ) ^ 2'
{
  cat part0_header.lean
  sed -n '13,1968p' "$model"
  printf '\nend C1\n\nend AkitaOffset\n\nnamespace TopRows\n\n'
  sed -n '913,925p' "$top"
  printf '\n'
  sed -n '1316,1393p' "$top"
  printf '\nend TopRows\n\nnamespace FieldDigits\n\nopen OffsetDigit AkitaOffset AkitaOffset.C1 Chain\n\n'
  sed -n '683,684p' "$field"
  printf '\nend FieldDigits\n\n'
  cat part1_pack.lean
  printf '\nend\n\n'
  cat part9_axioms.lean
} > ../PackEnergy.lean
