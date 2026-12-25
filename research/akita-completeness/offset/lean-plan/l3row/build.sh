#!/bin/bash
# Assembles ../L3Row.lean. The copied blocks are taken by line range; the first and last line of
# each range are tested so that a shifted source fails the build. `./build.sh prelude` writes only
# the copied blocks to stdout (used by dev.sh).
set -eu
cd "$(dirname "$0")"
model=../Model.lean
top=../TopRows.lean
colex=../Colex.lean
field=../FieldDigits.lean
packp=../packenergy/part1_pack.lean
expect() { test "$(sed -n "$2p" "$1")" = "$3" || { echo "line $2 of $1 moved" >&2; exit 1; }; }
expect "$model" 13 'open Finset'
expect "$model" 2036 '  ∀ (bl : BinLay) (s : S2), uPr ((Ph 2 × At 2) × At 3) (X3loc bl s) ≤ π'
expect "$top" 23 'open Finset MeasureTheory ProbabilityTheory'
expect "$top" 1971 'end TopRows'
expect "$colex" 130 'namespace ColexLaw'
expect "$colex" 966 'end ColexLaw'
expect "$field" 123 'namespace FieldDigits'
expect "$field" 653 '  exact ⟨h.1, by have := h.2; push_cast at this; linarith⟩'
expect "$packp" 1 'namespace AkitaOffset'
expect "$packp" 190 'theorem pack128_w (j : Fin 128) : TopRows.pack128.w j = (wLog j.val : ℝ) := rfl'
prelude() {
  cat part0_header.lean
  printf 'section ModelBlock\n\n'
  sed -n '13,2036p' "$model"
  printf '\nend C1\n\nend AkitaOffset\n\nend\n\nend ModelBlock\n\nsection TopBlock\n\n'
  sed -n '23,1971p' "$top"
  printf '\nend TopBlock\n\nsection ColexBlock\n\nopen Finset\n\n'
  sed -n '130,966p' "$colex"
  printf '\nend ColexBlock\n\nsection FieldBlock\n\nopen Finset\n\nopen scoped Classical\n\nnoncomputable section\n\n'
  sed -n '123,653p' "$field"
  printf '\nend FieldDigits\n\n'
  sed -n '1,190p' "$packp"
  printf '\nend C1\n\nend AkitaOffset\n\nend\n\nend FieldBlock\n\nsection Pi3Block\n\nopen Finset Polynomial\n\nset_option exponentiation.threshold 2048\n\n'
  python3 -I extract_pi3.py
  printf 'end Pi3Block\n\n'
}
if [ "${1:-}" = prelude ]; then prelude; exit 0; fi
{
  prelude
  for f in part[1-9]*.lean; do
    grep -v '^import ' "$f"
    printf '\n'
  done
} > ../L3Row.lean
