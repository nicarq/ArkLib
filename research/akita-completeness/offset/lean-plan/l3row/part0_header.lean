import Mathlib

/-! The L3 row `π_3` of the abort bound: `AkitaOffset.C1.Row3 0.119194` (`offset/hr.md` Section 3,
Lemmas 3.1, 3.2, 3.3 and Theorem 3.6) for the model of `Model.lean`, from the kernel facts of
`Pi3Rows.lean`, which enter as the structure `Pi3.Pi3Kernel`.

`lean-check.sh` checks one file, so `l3row/build.sh` copies these blocks with identical text:
`Model.lean` up to `Row3`, namespace `TopRows` of `TopRows.lean`, namespace `ColexLaw` of
`Colex.lean`, `FieldDigits.lean` up to `digit16_mem`, `packenergy/part1_pack.lean` up to
`pack128_w`, and from `Pi3Rows.lean` the definitions that its final statements mention together
with those statements (`l3row/extract_pi3.py`). The new text starts at `namespace L3Row`. -/

