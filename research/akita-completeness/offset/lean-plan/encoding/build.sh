#!/bin/bash
# Assembles ../Encoding.lean. The PackedConv, TopRows and Model blocks are copied verbatim.
set -eu
cd "$(dirname "$0")"
upto=${1:-99}
part() { if [ "${1:1:2}" -le "$upto" ]; then cat "$1"; printf '\n'; fi; }
{
  cat p00_header.lean
  printf 'namespace PackedConv\n\n'
  sed -n '18,155p' ../PackedConv.lean
  printf '\nend PackedConv\n\n'
  printf 'namespace TopRows\n\n'
  sed -n '27,222p' ../TopRows.lean
  printf '\nend TopRows\n\n'
  for f in p1*.lean p2*.lean p3*.lean; do [ -e "$f" ] && part "$f"; done
  if [ "$upto" -ge 40 ]; then
    printf 'open scoped Classical\n\nnoncomputable section\n\n'
    printf 'namespace OffsetDigit\n\n'
    python3 -I extract.py ../Model.lean half lowDigit top
    printf 'end OffsetDigit\n\nnamespace AkitaOffset\n\n'
    python3 -I extract.py ../Model.lean uniformPr uPr
    printf 'namespace C1\n\nopen OffsetDigit\n\n'
    python3 -I extract.py ../Model.lean q
    printf 'instance : NeZero q := ⟨by norm_num [q]⟩\n\n'
    python3 -I extract.py ../Model.lean Zq instNonemptyFinTwoPow digit fieldRep packCoef pack negMul \
      colexSets colexSet signedMask mask31 inRange31 evalOdd Inner Outer Filter poolMasks S0 S1 S2 Wit St Lay wLog \
      lay4 cells foldZ energy normSq InRange At fAt nAt z4 BinLay E4 Legal4 adm4
    printf 'variable {b : ℕ}\n\n'
    python3 -I extract.py ../Terminal.lean top_eq fieldRep_bound shiftT negMul_eq pc pack_eq pos1 pos2 pc_supp \
      pc_gram_supp pc_gram pc_abs pack_sq_sum pack_abs_le wLog_sum
    python3 -I extract.py ../L4Entry.lean wLog_nonneg lowDigit2_sq top2_bounds top2_iter \
      fieldRep2_bounds bin_digit_sq "sum_range_mul'"
    printf 'section Cells4\n\nvariable (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (S : Wit 512 (12 + 96) (384 + 384))\n\n'
    python3 -I extract.py ../L4Entry.lean cells4_resp cells4_field cells4_bin_sq
    printf 'end Cells4\n\n'
    printf 'end C1\n\nend AkitaOffset\n\n'
    for f in p4*.lean p5*.lean p6*.lean p7*.lean p8*.lean p9*.lean; do [ -e "$f" ] && part "$f"; done
  fi
} > "${OUT:-../Encoding.lean}"
