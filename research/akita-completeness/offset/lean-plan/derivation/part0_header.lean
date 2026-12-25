import Mathlib

/-! `completeness-final.md` Lemma 1.1 for the fold-chain model `C1Ideal` of `Model.lean`: the
model `C1Derived` in which the `Z_q` offsets are derived from a side digest oracle `H_side` and
an offset oracle `H_off` with the capped sampler of `soundness-final.md` E0, and the transfer
hypothesis `hT` of `abortBound_of_transfer`.

`lean-check.sh` checks single files, so this file restates, with identical text, lines 13 to 1904
and 2524 to 2538 of `offset/lean-plan/Model.lean`. `derivation/build.sh` copies them. -/

