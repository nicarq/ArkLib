#!/bin/bash
# Prints Maclaurin's inequality and the Rademacher sum of TopRows.lean (lines 27 to 244), restated
# with identical text inside `namespace Top`.
here="$(cd "$(dirname "$0")" && pwd)"
src="$here/../TopRows.lean"
[ "$(sed -n '27p' "$src")" = "section Maclaurin" ] || { echo "TopRows.lean anchor moved" >&2; exit 1; }
[ "$(sed -n '244p' "$src")" = "  simp_rw [sum_bool_exp_sg, prod_mul_distrib, prod_const, card_univ]" ] || { echo "TopRows.lean anchor moved" >&2; exit 1; }
printf '\n/-! ## Restated from TopRows.lean lines 27 to 244: Maclaurin, Rademacher sums -/\n\nnamespace Top\n\n'
sed -n '27,244p' "$src"
printf '\nend Rademacher\n\nend Top\n'
