import Mathlib

/-! The colex law of the L1 to L3 masks: `range.md` H1 and H2.

The model (`Model.lean`) decodes a 129-bit candidate as a 98-bit colexicographic rank and 31 sign
bits (`mask31`). `TopRows.lean` works with the uniform law on the union of the 30 cylinders `cyls`
with independent fair signs (`maskE`). This file proves that they are the same law.

Main statements: `sum_colex_lt` (the sets below a threshold set in colex order are a disjoint
union of cylinders, one per element of the threshold), `sum_colexSet_prefix` (the first ranks are
exactly the sets below the threshold), `colex_first_ranks` and `colex_first_ranks_suppE` (the first
`2^98` ranks of the 31-subsets of 128 positions are the union of `cyls`), `cyl_multiplicity_le_one`
(the cylinders are disjoint), `signs_fair` (the 31 sign bits are fair signs on the support),
`mask31_law` and `mask31_rows_law` (the law of `mask31` on a uniform 129-bit candidate is
`TopRows.maskE`, also for independent rows), `incl_count` and `sum_incl` (the inclusion
probabilities `π_k` and `Σ π_k = 31`), `wstar_le` and `wstar_attained` (`W*`), `top56_le` (the 56
largest `π_k`).

The blocks `TopRows` and `AkitaOffset.C1` below are copied verbatim from `TopRows.lean` and
`Model.lean` by `colex/build.sh`, because the check script takes one file. -/

open Finset

