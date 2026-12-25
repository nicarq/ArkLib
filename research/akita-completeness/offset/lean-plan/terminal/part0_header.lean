import Mathlib

/-! The terminal rows of `offset/completeness-final.md` Section 7 for the model of `Model.lean`:
`C1.RowTin` (completeness.md Lemma 7.9, completeness-v2.md Section 7.6), `C1.RowTex`
(completeness.md Lemmas 7.8 and 7.10, completeness-v2.md Section 7.7) and `C1.Row5inE`
(completeness-v2.md Section 7.4, energy).

`lean-check.sh` checks single files, so four blocks are restated with identical text:
`offset/lean-plan/Model.lean` lines 13 to 2088 (the model and the `Row…` predicates),
`offset/swarm/s15-lean-probability/Chain.lean` lines 318 to 526 (Lemma 5.3′),
`offset/lean/OffsetDigits.lean` lines 28 to 187 (D1 to D3) and `offset/lean-plan/Bernstein.lean`
lines 17 to 227 and 318 to 713. `terminal/build.sh` copies them; the proofs of this slice follow
the copied blocks. -/

