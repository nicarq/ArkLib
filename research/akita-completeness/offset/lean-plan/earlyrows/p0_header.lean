import Mathlib

/-! The early rows of the abort bound of `offset/completeness-final.md` Theorem 8.1, as the
predicates of `offset/lean-plan/Model.lean`:

* `EarlyRows.row0 : AkitaOffset.C1.Row0 0.003279282600` (ρ_0, `carry/argument.md` line 37, L15, L17),
* `EarlyRows.row1 : AkitaOffset.C1.Row1 0.000000001500` (ρ_1, the same argument, L16, L17),
* `EarlyRows.row2 : AkitaOffset.C1.Row2 0.008561429385` (ρ_2, completeness.md Lemma 7.2 with the row
  bound of `carry/argument.md` lines 39 to 45).

ρ_0 and ρ_1 are Hoeffding's bound per coordinate with a union over the coordinates and both
tails. ρ_2 is Chernoff's bound for `y_2 = z_2 + u`: the signs are integrated, the support law of
the first `2^98` colex ranks is split into cylinders (`sum_below`, `sum_colexSet`, `astar_below`),
Maclaurin's inequality averages over the free positions of a cylinder, and the chord of
`x ↦ cosh (θ √x)` bounds each entry (`cosh_chord`, `cyl_le`, `mask31_row`).

`lean-check.sh` checks single files, so two blocks are restated with identical text:
the declarations of `Model.lean` that the three predicates read (`earlyrows/extract_model.py`
copies them by name) and `esym` to `esym_le` and `cyl_sum_le` of `TopRows.lean` (lines 27 to 222
and 647 to 660). `earlyrows/build.sh` assembles this file.

The numbers are checked by the kernel on rationals (`cert0`, `cert1`, `cert2`): Taylor
polynomials of `exp` of degree 15 with the remainder of `Real.exp_bound'`, six squarings, and
outward rounding to multiples of `2^-100`. -/
