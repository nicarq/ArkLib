import Mathlib

/-! Slice 22 of the abort-bound plan: the L4 attempt rows for the exact filter `outerFilter`
(accept iff the mask lies in the outer level set `O = {ρ ≤ 13}`).

Main statements, on the definitions of `Model.lean` (all in `AkitaOffset.C1`):
* `outerFacts`, `poolUpperOuter`, `encoding_charge_outer`: the encoding charge of one L4 attempt
  for the exact filter, `Pr[the pool gives eight masks and the tested value leaves
  [−2080, 2015]] ≤ Enc.eps (E4 bl s)`, with no hypothesis.
* `adm4_prob`: one L4 attempt on a legal `S_4` with `E(S_4) ≤ 49117995/2` is admitted with
  probability at least `0.018782`.
* `row4exExact`: all 4,096 attempts are rejected with probability at most `2/10^34`.
* `l4RatioExact`: `Pr_1[pool and cap] ≤ 1.0083621 · Pr_1[admitted]`.
* `fieldLaw64`, `row5inEExact`: the field digit law that `Terminal.lean` takes as a hypothesis,
  and the L5 entry energy row for the exact filter with value `0.0010581299`.

No statement of this file has an open hypothesis.

`lean-check.sh` checks single files, so these files are restated with identical text:
`offset/lean-plan/MaskLawExact.lean` (the model, `Filter.lean`, `Terminal.lean`, the pool law and
the mask law of the exact filter), and the parts of `offset/lean-plan/Encoding.lean` (the
encoding charge) and `offset/lean-plan/FieldDigits.lean` (the digit law up to `fZ_le_64`) that
`MaskLawExact.lean` does not already restate. `l4attempt/build.sh` copies them; the proofs of
this slice follow the copied blocks. -/

