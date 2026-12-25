import Mathlib

/-! `completeness-final.md` Lemma 1.1 with the response offsets `o^(2)` to `o^(5)` derived: the
model `C1DerivedR` in which the `Z_q` offsets and the response window offsets of every attempt
preview are read from one offset oracle `H_off` at side digests of absorbed prefixes
(`soundness-final.md` E0, E1, E6), and the transfer of the abort bound from `C1Ideal`.

`lean-check.sh` checks single files, so this file restates, with identical text, lines 11 to 4037
of `offset/lean-plan/Layout.lean`. `responsederivation/build.sh` copies them. -/

