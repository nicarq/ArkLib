import Mathlib

/-! The packing link: `PᵀP = diag(w)` and `PPᵀ = diag(ω)` for the model's `pack`
(`completeness-final.md` layout facts L2 and L3), the model's `energy` as a weighted sum of
squared logical digits, the identification of `TopRows.pack128` with `pack`, and `E4`, `E5`, `ET`
split into response, field and binary parts with the field part in `FieldDigits.fE` units.

`lean-check.sh` checks single files, so three blocks are restated with identical text:
`offset/lean-plan/Model.lean` lines 13 to 1968 (the model up to `ET`), `TopRows.lean` lines 913 to
925 and 1316 to 1393 (`Packing`, `pack128`), and `FieldDigits.lean` lines 683 to 684 (`fE`).
`packenergy/build.sh` copies them. The proof of `pc_gram` follows the support argument of
`terminal/part1_tools.lean`. -/

