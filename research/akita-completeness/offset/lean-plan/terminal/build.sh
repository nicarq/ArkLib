#!/bin/bash
# Assembles ../Terminal.lean. Model.lean, Chain.lean, OffsetDigits.lean and Bernstein.lean are
# copied by line range; the proofs of this slice are part*.lean.
# `build.sh dev` also writes dev/TBase.lean (the copied blocks alone) for incremental checking.
set -eu
cd "$(dirname "$0")"
model=../Model.lean
chain=../../swarm/s15-lean-probability/Chain.lean
digits=../../lean/OffsetDigits.lean
bern=../Bernstein.lean
base() {
  cat part0_header.lean
  sed -n '13,2088p' "$model"
  printf '\nend C1\n\nend AkitaOffset\n\n'
  printf 'namespace Chain\n\nopen FinProb\n\n'
  sed -n '318,526p' "$chain"
  printf '\nend Chain\n\n'
  printf 'namespace OffsetDigit\n\n'
  sed -n '28,187p' "$digits"
  printf '\nend OffsetDigit\n\n'
  printf 'section BernsteinCopy\n\nopen MeasureTheory ProbabilityTheory\n\n'
  sed -n '17,227p' "$bern"
  printf '\nnamespace Chain\n\n'
  sed -n '318,713p' "$bern"
  printf '\nend BernsteinCopy\n\n'
}
parts="part1_tools.lean part2_units.lean part3_entry.lean part4_exhaust.lean part5_rows.lean part6_row5.lean"
{
  base
  for p in $parts; do cat "$p"; printf '\n'; done
  printf 'end\n\n'
  cat part9_axioms.lean
} > ../Terminal.lean
if [ "${1:-}" = dev ]; then
  mkdir -p dev
  { base; printf 'end\n'; } > dev/TBase.lean
  prev=TBase
  for p in $parts; do
    name=T_${p%.lean}
    { printf 'import %s\n\nopen Finset\nopen scoped Classical\n\nnoncomputable section\n\n' "$prev"
      cat "$p"; printf '\nend\n'; } > "dev/$name.lean"
    prev=$name
  done
fi
