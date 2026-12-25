import Mathlib

/-! Slice 19 of the abort-bound plan: the mask law of the exact operator-norm filter.

The edited protocol accepts a candidate iff its mask lies in the outer level set
`O = {ρ ≤ 13}` (`AkitaOffset.C1.Outer`). For this one filter the accepted set is a level set of
the shell, so it is invariant and isotropic (`AkitaFilter.level_invariant`), and no annulus term
appears: `maskLawExact_L4`, `maskLawExact_L5`, `maskLawExact_T` give the sampling law with
`g = 1 − 1/2^79` and no open hypothesis, and `rowTexExact_table` is the terminal exhaustion row.

`lean-check.sh` checks single files, so three files are restated with identical text:
`offset/lean-plan/Filter.lean` (namespace `AkitaFilter`), `offset/lean-plan/Terminal.lean`
(the model of `Model.lean`, its copied blocks and the terminal rows) and
`offset/lean-plan/annulus/part0_pool.lean` (the product law of the filtered pool).
`masklawexact/build.sh` copies them; the proofs of this slice follow the copied blocks. -/
