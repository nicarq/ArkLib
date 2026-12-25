import Mathlib

/-! The transcript layout of the edited Akita protocol at C1 as an instance `E_C1 : Enc N` of the
layout structure of `Derivation.lean`, with the fields `addr_inj`, `rank_lt`, `pre_past`, `sep`
and `count` proved from `soundness-final.md` Sections 1 and 2 (E0, E1, E6) and
`completeness-final.md` Lemma 1.2.

`lean-check.sh` checks single files, so this file restates, with identical text, lines 11 to 3293
of `offset/lean-plan/Derivation.lean`. `layout/build.sh` copies them. -/

