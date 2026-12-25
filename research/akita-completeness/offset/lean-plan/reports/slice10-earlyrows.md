Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS

Lean accepted all three early rows as the exact `Model.lean` predicates at the table values, with no slack used. I found no error in the paper proof and no mismatch in the model's `ok0`, `ok1`, `ok2` bodies.

## Model bodies against the mathematics
- **`z0`, `mask0`, `ok0`:** consistent with L15 and L17. The proof reads only these facts:
  - the rank is `cand / 2^41` and the 41 sign bits are `cand % 2^41`;
  - the support has 31 weight-1 and 10 weight-2 positions;
  - each cell coefficient is `val − 64`;
  - the interval is [−149796, 112347].
- **`z1`, `mask31`, `ok1`:** consistent with L16 and L17 (31 sign bits, 98 rank bits, cells `val − 4`, interval [−2184, 1911]).
- **`y2`, `ok2`:** consistent with completeness.md 7.2 (offset `val − 136` on `Fin 256`, 30 blocks of 1,024 cells, interval [−2184, 1911]).
- **Conventions that do not matter here:** the bounds are unchanged by the embedding stride, which bit signs which position, the L0 unrank map, and the element order inside `S_1` and `S_2`. So these rows cannot detect a wrong choice there.
- **The one convention ρ_2 does read is the colex order.** The model's `colexSet 128 31 r` for r < 2^98 is exactly the union of the 30 cylinders of `budget.CYL` (the `cyls` list of `TopRows.lean`), plus an empty one at position 0. This is proved (`sum_colexSet`, `sum_below`, `astar_below`), so it also settles the identification that `TopRows.lean` left to slice 7.
- **Packing:** the model's `pack` satisfies ‖pack l‖² = Σ w·l² with w = 1, 2, 2, 2, and |entry| ≤ 16 for digits in [−8, 7]. This is proved for `packCoef` itself (`pc_gram`, `pack_sq_le`, `pack_energy_le`), which the model report listed as open.

## Departures from the written proof (same numbers)
- chain.py takes the larger of the cylinder mixture and the full shell. The mixture alone is the model's law, and it gives the same value.
- The offset average is a closed geometric sum, not 256 exponentials.
- The chord bound for cosh(θ√x) is proved from the cosh series, which is the step `carry/argument.md` line 43 only asserts.

## Theorems Lean accepted (namespace `EarlyRows`)
- `row0 : AkitaOffset.C1.Row0 0.003279282600`
- `row1 : AkitaOffset.C1.Row1 0.000000001500`
- `row2 : AkitaOffset.C1.Row2 0.008561429385`
- `row0_exp`, `row1_exp`: the rows before numerics, n·(e^(−t₁²/2V) + e^(−t₂²/2V)) with V = 1024·71·64² and 110·31·4².
- `row2_exp`: ρ_2 for any Chernoff parameters θ, θ′ ≥ 0.
- `hoeffding_rows`, `tail_le`: Hoeffding per coordinate with the union over coordinates and both tails, for any fold whose coordinates are sums over independent rows.
- `sign_avg`: fair sign bits give exactly Π cosh, for the model's `signedMask`.
- `mask31_row`: the cited L2 row bound, E exp(θ(c·s)_k) ≤ m(cosh 16θ), for every cell with entries² ≤ 256 and energy ≤ 14336.
- `cosh_chord`, `cyl_le`: the chord, and Maclaurin on one cylinder.
- `sum_below`, `card_below`, `sum_colexSet`, `astar_below`: the cylinder decomposition of the supports below a given support, for any n and weight, and the count 2^98 for the model.
- `cert0`, `cert1`, `cert2`: the arithmetic, by `decide +kernel` on rationals (degree-15 Taylor with remainder, six squarings, outward rounding to 2^-100).

## Numbers proved against numbers used
| Row | Proved bound | Table value | Value of the proved expression |
|---|---|---|---|
| ρ_0 | 0.003279282600 | 0.003279282600 | 0.0032792825226 |
| ρ_1 | 0.000000001500 | 0.000000001500 | 1.4785·10^-9 |
| ρ_2 | 0.008561429385 | 0.008561429385 | 0.00856142938435 |

ρ_2 uses θ = 7/400 and θ′ = 39/2000, as completeness.md does. The exact rationals for ρ_2 are 1712285877/(2·10^11), thresholds 1,912 and 2,185, and 131,072 coordinates.

## Not done
- completeness.md Lemma 7.3 (energy of S_3) is not proved here. It is not one of the three predicates and none of them uses it. PLAN.md gives its inputs (π_k, W\*, E z_2² ≤ 105,744.44) to slice 7.

## Restated text
`lean-check.sh` checks single files, so two blocks are copied verbatim by `earlyrows/build.sh`:
- 30 declarations of `Model.lean`, copied by name with `earlyrows/extract_model.py`;
- `TopRows.lean` lines 27–222 and 647–660 (Maclaurin and `cyl_sum_le`).

I confirmed each copied block is a substring of its source.

## Check
- Command, from `research/akita-completeness/`: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/EarlyRows.lean`
- Exit code 0, wall time 19 s, 2,178 lines, sha256 b631364e…3cd2ed94.
- No `sorry`, `axiom`, `native_decide` or `ofReduceBool`.
- All 13 `#print axioms` lines print exactly `[propext, Classical.choice, Quot.sound]`: `row0`, `row1`, `row2`, `row0_exp`, `row1_exp`, `row2_exp`, `mask31_row`, `sum_below`, `sum_colexSet`, `astar_below`, `cert0`, `cert1`, `cert2`.
- Four false certificates are each rejected with exit 1: ρ_0 at 0.0032792825, ρ_1 at 1.478·10^-9, ρ_2 at 1712285876/(2·10^11), and a cylinder count of 2^98 + 1.

## Kernel limits met
- The Gram identity for `pack` by brute force (128 × 128 × 128 terms) hit the kernel's deterministic timeout. It is proved through a sparse column form instead.
- `rfl`, `congr`, `ring` and `nlinarith` exceed the recursion limit on goals containing `2^41`, `2^129` or `colexSet 128 31 ρ`. Lemmas are stated for a general candidate count N with N = 2^w·2^m.

Files are in `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/`:
- `EarlyRows.lean` (generated; edit the parts and rerun `earlyrows/build.sh`)
- `check-earlyrows.log`
- `earlyrows/build.sh`
- `earlyrows/extract_model.py`
- `earlyrows/p0_header.lean`
- `earlyrows/p1_numerics.lean`
- `earlyrows/p1b_certs01.lean`
- `earlyrows/p1c_cert2.lean`
- `earlyrows/p3_tools.lean`
- `earlyrows/p4_hoeffding.lean`
- `earlyrows/p5_colex.lean`
- `earlyrows/p6_row2.lean`
- `earlyrows/p7_footer.lean`
- `earlyrows/numerics.py` (decimal preview of the three values)
