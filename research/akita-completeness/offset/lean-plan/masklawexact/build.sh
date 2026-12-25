#!/bin/bash
# Assembles ../MaskLawExact.lean. lean-check.sh checks single files, so three files are restated
# with identical text: Filter.lean (namespace AkitaFilter), Terminal.lean (the model, its copied
# blocks and the terminal rows) and annulus/part0_pool.lean (the generic product law). The proofs
# of this slice are part*.lean.
# `build.sh dev` also writes dev/MBase.lean (the copied blocks alone) and dev/M_part*.lean for
# incremental checking with devcheck.sh.
set -eu
cd "$(dirname "$0")"
filter=../Filter.lean
terminal=../Terminal.lean
pool=../annulus/part0_pool.lean
fa=$(grep -n '^open Finset$' "$filter" | head -1 | cut -d: -f1)
fb=$(grep -n '^end AkitaFilter$' "$filter" | cut -d: -f1)
ta=$(grep -n '^open Finset$' "$terminal" | head -1 | cut -d: -f1)
tb=$(grep -n '^#print axioms' "$terminal" | head -1 | cut -d: -f1)
pa=$(grep -n '^open Finset$' "$pool" | head -1 | cut -d: -f1)
colex=../Colex.lean
test "$(sed -n '134p' "$colex")" = 'section Order'
test "$(sed -n '198p' "$colex")" = 'end Order'
test "$(sed -n '304p' "$colex")" = 'theorem card_colexSets (n m : ℕ) : #(colexSets n m) = n.choose m := by'
test "$(sed -n '335p' "$colex" | cut -c1-21)" = 'theorem card_colexSet'
test "$(sed -n '351p' "$colex")" = 'end Cylinders'
test "$(sed -n "$((fa+2))p" "$filter")" = 'namespace AkitaFilter'
test "$(sed -n "$((ta+1))p" "$terminal")" = 'open scoped Classical'
test "$(sed -n "$((tb-2))p" "$terminal")" = 'end'
test "$(tail -1 "$pool")" = 'end Law'
base() {
  cat part0_header.lean
  printf '\n/-! # Restated: `Filter.lean` -/\n\n'
  sed -n "${fa},${fb}p" "$filter"
  printf '\n/-! # Restated: `Terminal.lean` -/\n\n'
  sed -n "${ta},$((tb-1))p" "$terminal"
  printf '\n/-! # Restated: `annulus/part0_pool.lean` -/\n\n'
  sed -n "${pa},\$p" "$pool"
  printf '\nend AkitaAnnulus\n\nend\n\n'
}
exhaust=../terminal/part4_exhaust.lean
test "$(sed -n '458p' "$exhaust" | cut -c1-17)" = 'theorem admT_prob'
test "$(sed -n '461p' "$exhaust")" = '  obtain ⟨I, -, hne, hI, hlaw⟩ := hL'
test "$(sed -n '462p' "$exhaust" | cut -c1-22)" = "  have hlaw' := hlaw F"
test "$(sed -n '540p' "$exhaust")" = '  exact le_of_mul_le_mul_left h4 hI0'
part() {
  awk -v src="$exhaust" '/@@ADMT@@/ { system("sed -n 463,540p " src); next } { print }' "$1"
}
colexcopy() {
  printf 'namespace AkitaOffset\n\nnamespace C1\n\n'
  printf '/-! ## Restated: `Colex.lean` lines 134 to 198, 304 to 309 and 335 to 349 -/\n\n'
  sed -n '134,198p' "$colex"
  printf '\nsection Cylinders\n\nvariable {n : ℕ}\n\n'
  sed -n '304,309p' "$colex"
  printf '\n'
  sed -n '335,349p' "$colex"
  printf '\nend Cylinders\n\nend C1\n\nend AkitaOffset\n\n'
}
parts="part1_colex.lean part2_filter.lean part3_law.lean part4_terminal.lean"
{
  base
  printf 'open Finset\nopen scoped Classical\n\nnoncomputable section\n\n'
  colexcopy
  for p in $parts; do part "$p"; printf '\n'; done
  printf 'end\n\n'
  cat part9_axioms.lean
} > ../MaskLawExact.lean
if [ "${1:-}" = dev ]; then
  { base; } > dev/MBase.lean
  prev=MBase
  for p in $parts; do
    name=M_${p%.lean}
    { printf 'import %s\n\nopen Finset\nopen scoped Classical\n\nnoncomputable section\n\n' "$prev"
      if [ "$p" = part1_colex.lean ]; then colexcopy; fi
      part "$p"; printf '\nend\n'; } > "dev/$name.lean"
    prev=$name
  done
fi
