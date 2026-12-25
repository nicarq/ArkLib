import Mathlib

/-! The model `C1Ideal` of the F′ fold chain at configuration C1 under policy P_256, in the
ideal-offset model M\* of `offset/completeness-final.md` Section 1.1, with the deterministic part
of Theorem 8.1: the inclusion of `completeness-v2.md` Lemma 4.1, the covering of Lemma 4.4, the
product shape of Lemma 4.2, and the assembly "row bounds imply the abort bound".

`lean-check.sh` checks single files, so two blocks are restated with identical text: namespace
`Chain` from `offset/swarm/s15-lean-probability/Chain.lean` (lines 16 to 316), the definitions
`half`, `lowDigit` and `top` of `offset/lean/OffsetDigits.lean` (lines 19 to 26) and the
definitions of `offset/lean-plan/Target.lean` (lines 14 to 74). `model/build.sh` copies them. -/

open Finset
open scoped Classical

noncomputable section

