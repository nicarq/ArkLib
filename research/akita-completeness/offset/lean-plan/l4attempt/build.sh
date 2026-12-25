#!/bin/bash
# Assembles ../L4Attempt.lean. lean-check.sh checks single files, so MaskLawExact.lean and the
# parts of Encoding.lean and FieldDigits.lean that it does not already restate are copied with
# identical text.
# `build.sh dev` also writes dev/LBase.lean (the copied blocks alone) and dev/L_part*.lean for
# incremental checking with devcheck.sh.
set -eu
cd "$(dirname "$0")"
mask=../MaskLawExact.lean
enc=../Encoding.lean
encdir=../encoding
ma=$(grep -n '^/-! # Restated: `Filter.lean` -/$' "$mask" | cut -d: -f1)
mb=$(grep -n '^#print axioms' "$mask" | head -1 | cut -d: -f1)
ea=$(grep -n '^namespace PackedConv$' "$enc" | head -1 | cut -d: -f1)
eb=$(grep -n '^open scoped Classical$' "$enc" | head -1 | cut -d: -f1)
test "$(sed -n "$((mb-2))p" "$mask")" = 'end'
field=../FieldDigits.lean
fa=$(grep -n '^namespace FieldDigits$' "$field" | cut -d: -f1)
fb=$(grep -n '^theorem fZ_le_64 ' "$field" | cut -d: -f1)
fb=$((fb+4))
test "$(sed -n "${fb}p" "$field")" = '  exact h'
test "$(sed -n "$((fb+1))p" "$field")" = ''
test "$(sed -n "$((eb-2))p" "$enc")" = 'end AkitaOffset'
base() {
  cat part0_header.lean
  printf '/-! # Restated: `Encoding.lean`, the generic part -/\n\nopen Finset\n\n'
  sed -n "${ea},$((eb-1))p" "$enc"
  printf '/-! # Restated: `MaskLawExact.lean` -/\n\n'
  sed -n "${ma},$((mb-1))p" "$mask"
  printf '/-! # Restated: `Encoding.lean`, the model part -/\n\n'
  printf 'open Finset\nopen scoped Classical\n\nnoncomputable section\n\n'
  printf 'namespace AkitaOffset\n\nnamespace C1\n\nopen OffsetDigit\n\nvariable {b : ℕ}\n\n'
  python3 -I "$encdir/extract.py" ../L4Entry.lean $L4NAMES
  printf 'section Cells4\n\nvariable (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (S : Wit 512 (12 + 96) (384 + 384))\n\n'
  python3 -I "$encdir/extract.py" ../L4Entry.lean cells4_resp cells4_field cells4_bin_sq
  printf 'end Cells4\n\nend C1\n\nend AkitaOffset\n\n'
  for f in "$encdir"/p4*.lean; do cat "$f"; printf '\n'; done
  printf '/-! # Restated: `FieldDigits.lean`, the digit law up to `fZ_le_64` -/\n\n'
  sed -n "${fa},${fb}p" "$field"
  printf '\nend FieldDigits\n\n'
}
L4NAMES="wLog_nonneg lowDigit2_sq top2_bounds top2_iter fieldRep2_bounds bin_digit_sq sum_range_mul'"
charge() {
  awk -v src="$encdir/p42_charge.lean" '
    /@@POOLUPPER@@/ { system("sed -n 41,45p " src " | sed -e s/PoolUpper/PoolUpperOuter/ -e s/Inner/Outer/"); next }
    /@@CHARGE@@/ { system("sed -n 99,126p " src " | sed -e s/PoolUpper/PoolUpperOuter/ -e s/Inner/Outer/g -e s/charge_aux/charge_aux_outer/"); next }
    { print }' "$1"
}
test "$(sed -n '41p' "$encdir/p42_charge.lean" | cut -c1-13)" = 'def PoolUpper'
test "$(sed -n '99p' "$encdir/p42_charge.lean" | cut -c1-18)" = 'theorem charge_aux'
test "$(sed -n '126p' "$encdir/p42_charge.lean")" = '  exact cancel_aux (by positivity) hJ h4'
parts=$(ls part[1-8]*.lean 2>/dev/null || true)
{
  base
  for p in $parts; do charge "$p"; printf '\n'; done
  printf 'end\n\n'
  cat part9_axioms.lean
} > ../L4Attempt.lean
if [ "${1:-}" = dev ]; then
  { base; printf 'end\n'; } > dev/LBase.lean
  prev=LBase
  for p in $parts; do
    name=L_${p%.lean}
    { printf 'import %s\n\nopen Finset\nopen scoped Classical\n\nnoncomputable section\n\n' "$prev"
      charge "$p"; printf '\nend\n'; } > "dev/$name.lean"
    prev=$name
  done
fi
