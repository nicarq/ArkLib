import Mathlib

/-! The open hypothesis of the L4 entry row: `NormLaw (z3 bl3 s)` for the model's L3 fold, that is,
Steps 4 and 5 of `offset/completeness-v2.md` Lemma 5.4, and from it `C1.Row4in` with no hypothesis.

`lean-check.sh` checks one file, so `l3norm/build.sh` copies these blocks by line range, with
identical text: `L4Entry.lean` (all of it: the digit laws, `Chain.FinProb`, Bernstein, Lemma 5.4
under the coupled law, the `Model.lean` definitions and `row4in_of_normLaw`), the body of
`FieldDigits.lean` (namespace `FieldDigits`), `packenergy/part1_pack.lean` (the packing matrix `pc`
and its two Gram identities) and `Colex.lean` (the `TopRows` mask law and namespace `ColexLaw`).
The new text starts at `namespace AkitaOffset.L3`. -/

