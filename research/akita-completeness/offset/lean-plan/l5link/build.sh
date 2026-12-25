#!/bin/bash
# Assembles ../L5Link.lean. lean-check.sh checks single files, so the sources are restated with
# identical text. Usage: bash build.sh [prelude]   (prelude: print the restated blocks only)
set -eu
cd "$(dirname "$0")"
mask=../MaskLawExact.lean
field=../FieldDigits.lean
range=../l5range
anchor() { [ "$(sed -n "$2p" "$1")" = "$3" ] || { echo "$1 line $2 moved" >&2; exit 1; }; }
anchor "$mask" 1 "import Mathlib"
mb=$(grep -n '^#print axioms' "$mask" | head -1 | cut -d: -f1)
anchor "$mask" $((mb - 2)) "end"
fa=$(grep -n '^namespace FieldDigits$' "$field" | cut -d: -f1)
fb=$(grep -n '^theorem fZ_le_64 ' "$field" | cut -d: -f1)
fb=$((fb + 4))
anchor "$field" "$fb" "  exact h"
anchor "$field" $((fb + 1)) ""
anchor "$range/partC.lean" 12 "noncomputable section"
[ "$(tail -1 "$range/partC.lean")" = "end" ] || { echo "partC.lean end moved" >&2; exit 1; }
prelude() {
  cat part0_header.lean
  printf '\n/-! # Restated: `MaskLawExact.lean` -/\n'
  sed -n "2,$((mb - 1))p" "$mask"
  printf '\n/-! # Restated: `FieldDigits.lean`, the digit laws up to `fZ_le_64` -/\n\n'
  printf 'open Finset\nopen scoped Classical\n\nnoncomputable section\n\n'
  sed -n "${fa},${fb}p" "$field"
  printf '\nend FieldDigits\n\nend\n'
  printf '\n/-! # Restated: the unit model of `L5Range.lean` (definitions), `even_le`, `odd_positions` -/\n\n'
  printf 'open Finset\n\nnamespace L5Range\n\nsection\n\nopen Real\n\n'
  printf 'variable {b nS nP n nT N k : ℕ}\n\n'
  python3 -I extract.py "$range/partA2.lean" US UP hitM sg hitS zS wS hitP zP wP Row wRow hRow zRow
  python3 -I extract.py "$range/partA3.lean" Om wOm Good instance:Good total goodW outW
  python3 -I extract.py "$range/partA4.lean" cntU cntF0 cntF2 cntF1 cntF5 cntsE evenLog even_le
  python3 -I extract.py "$range/partB2.lean" kap kap_nonneg TMask shellT shellN topY topSum shellTs outWy
  python3 -I extract.py "$range/partB3.lean" cntsO Kodd codd codd_nonneg codd_le exp_le_of_pow \
    grid_point odd_positions
  printf 'end\n\nend L5Range\n\n'
  cat "$range/partC.lean"
  printf '\n/-! # Restated: `poolUpper_of` of `L4Attempt.lean` -/\n\n'
  printf 'open Finset\nopen scoped Classical\n\nnoncomputable section\n\n'
  printf 'namespace AkitaOffset\n\nnamespace C1\n\n'
  python3 -I extract.py ../l4attempt/part1_charge.lean poolUpper_of
  printf 'end C1\n\nend AkitaOffset\n\nend\n\n'
}
if [ "${1:-}" = prelude ]; then
  prelude
  exit 0
fi
{
  prelude
  printf '/-! # The range link -/\n\nopen Finset\nopen scoped Classical\n\nnoncomputable section\n\n'
  for p in part[1-8]*.lean; do cat "$p"; printf '\n'; done
  printf 'end\n\n'
  cat part9_axioms.lean
} > ../L5Link.lean
