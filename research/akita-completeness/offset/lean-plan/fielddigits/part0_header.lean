import Mathlib

/-! The exact balanced digit laws of a uniform element of `Z_q`, `q = 2^32 − 99`, for the three
field digit layouts of configuration C1: base 16 depth 8 (`S_3`), base 32 depth 7 (`S_4`) and
base 64 depth 6 (`S_5`, `S_T`). Sources: `offset/budget/budget.py` (`field_range`,
`digit_moments`, `digit_marginals`, `field_stats`, `field_tv`) and `offset/completeness-v2.md`
Lemma 5.4 Steps 2 and 4, Sections 7.4 and 7.6.

`lean-check.sh` checks single files, so these blocks are restated with identical text:
`AkitaOffset.uniformPr`, `Chain.FinProb`, `E`, `Pr`, `uniform` and `Var` from
`offset/lean-plan/Bernstein.lean`; `OffsetDigit.half`, `lowDigit`, `top`, `AkitaOffset.uPr`,
`AkitaOffset.C1.q`, `Zq`, `digit` and `fieldRep` from `offset/lean-plan/Model.lean`.
`fielddigits/build.sh` copies them. -/

open Finset
open scoped Classical

noncomputable section

