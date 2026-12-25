Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS

Slice 2 (top rows) is proved in Lean with no `sorry`, `axiom` or `native_decide`. I found no error in hr.md Lemmas 3.1, 3.4 or 3.5, and the proved numbers are exactly the `hr/params.txt` values, so no row changes.

## Referee findings (no false step)
- **Lemma 3.4 as written omits the legality indicator.** Step 2 needs |s| ≤ 16 and ‖s‖² ≤ 14336 for the top cell, so what the proof shows is E[1{two top cells legal}·e^{±hY_top}] ≤ Ψ(h), a sub-probability expectation. It is not a conditional expectation given legality, and not an unconditional one. This is the form Lemma 3.3 needs (Pr[legal ∧ X+U+Y ≥ x] ≤ C⁺·E[1{legal}·e^{hY}]), so the paper's use stands. I proved this form.
- **Constants confirmed line by line.**
  - Step 2: γ = 31β/126 and the W exponent 256β(1 − kk/a)·|fx| + max(0, β·kk/a − γ)·14336.
  - Step 3: 56γ + 104γ² per cell and γ″ = (γ + 2γ²)/32768. This uses (2n+1)² ≤ 8(z/256)² + 2, which holds.
  - Step 4: tr BᵀB ≤ T = 2·31·30·14336 = 26,664,960, independent of the L2 supports.
- **Two departures from the written proof, same Ψ.**
  - Step 4 is proved in the trace form directly: Jensen over the rows of B weighted by squared norms, then a one-dimensional Gaussian integral. The determinant form Π(1 − 2γ″σ_j²)^(-1/2) and Π(1 − a_j) ≥ 1 − Σa_j are not proved and not needed.
  - (1 − x)^(-1/2) ≤ r is checked as 1 ≤ r²(1 − x), not through the log series.
- **Lemma 3.5:** the entry bounds (2 on the a+b coordinates [16,64), 1 elsewhere) are proved from binary digits in {−1, 0} for the code's packing.
- The h labels in hr.md line 118 are the known s19 item; the grid points used are 0.043, 0.046, 0.047.

## Theorems Lean accepted (namespace `TopRows`)
- `top_rows_bound`: the deliverable for slice 1. It covers (h, Ψq) ∈ {(43/1000, 3245273637605977/2^51), (46/1000, 7034040918126361/2^52), (47/1000, 7254530164122609/2^52)} and σ = ±1. For every k, every S : Fin 2 → Fin 30 → Fin 128 → ℤ with cell energies ≤ 14336, and every L2 support family with at most 31 positions each, `topE (1{Legal}·exp(σ·h·Ytop pack128 k …)) ≤ Ψq`. There are no other hypotheses.
- `top_rows_mgf`: Lemma 3.4 for every real h with 2γ″T < 1 and any `Packing`, with bound `Psi h` = Wf(β)²·exp(112γ + 208γ²)·(1 − 2γ″T)^(-1/2), unrounded.
- `Psi_le_of_cert`, `cert_43`, `cert_46`, `cert_47`: rational certificates for Ψ, evaluated by `decide +kernel` with outward rounding (Taylor with remainder from `Real.exp_bound'`, grid 2^-80).
- `mask_row_mgf`: Steps 1 and 2, one mask row gives E exp(h(cs)_k) ≤ W·exp(γ‖s‖²).
- `top_digit_mgf`, `offset_mgf`: Step 3, via Mathlib's Hoeffding lemma (`hoeffding_fin`).
- `rademacher_sq_mgf`, `rademacher_quadratic_mgf`, `signs_step`: Step 4, E exp(θ‖Bε‖²) ≤ (1 − 2θ·tr BᵀB)^(-1/2), general.
- `esym_le`: Maclaurin's inequality for nonnegative reals, general (via `esym_step`: n(k+2)e_{k+2} ≤ (n−k−1)e_1·e_{k+1}).
- `pack128`: the code's packing map with ‖pack t‖² = Σ w_j t_j², Σw = 224, Σw² = 416, and |entry| ≤ 16 for digits in [−8, 7].
- `suppE_one`: the cylinder law is normalised (Σ C(a,kk) = 2^98).
- `sum_lowPart`, `low_digits_unbiased`: Lemma 3.1. For every value of everything else, the low digits are exactly uniform. Relaxing the full L2 range test to a condition on the top elements only, the expectation is at most Σ_ω 1{top}·F(ω)·Σ_v G(ω, v).
- `bounded_row_mgf`, `binary_row_mgf`: Lemma 3.5, E exp(h(cs)_k) ≤ `BinF binM k h` for every binary cell.
- `binary_row_bound`, `binCert_43/46/47`: for the three h, both signs and all 128 k, the bound is the `params.txt` double `Bin_k(h)` (tables `binTable43/46/47`).

## Numbers proved against numbers used
| h | Ψ proved (the `params.txt` double) | `mkparams.log` / s19 |
|---|---|---|
| 0.043 | 1.4411910054716768 | 1.441191 |
| 0.046 | 1.5618708366918723 | 1.561871 |
| 0.047 | 1.6108292842093273 | 1.610829 |

Bin_k(h): all 384 `params.txt` values are proved as upper bounds (ranges 1.0619–1.0633, 1.0711–1.0727, 1.0744–1.0761). The slice consumes none of the slack.

## Modelling choices
- **L3 support law:** the uniform law on the union of the 30 cylinders `cyls` (= `budget.CYL`). That this equals the first 2^98 colex ranks is slice 7.
- **L2 supports:** arbitrary fixed sets of at most 31 positions, so the bound holds under any support law by averaging.
- **Top digit:** t = ⌊(z + u)/256⌋ with u uniform on Fin 256, which is the offset window [−136, 119] shifted by 136. Legal means t ∈ [−8, 7].
- **Product:** negacyclic in Z[X]/(X^128+1) (`nega`).

## Still needed, outside this slice
- Lemmas 3.2 and 3.3 (slice 1). For positions with a binary row, the product Ψ·Bin_k follows because `binary_row_bound` holds pointwise for every binary cell.
- The colex identification (slice 7), and the model link that the S_3 layout feeds these cells and that legal S_2 has cell energy ≤ 14336 (slices 4 and 15).

## Check
- Command, from `research/akita-completeness/`: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/TopRows.lean`
- Exit 0, wall time 141 s (about 125 s of it is the three binary-table kernel checks). A deliberately false certificate (Ψq lowered by one ulp) is rejected.
- Axioms printed for all 20 listed declarations: `[propext, Classical.choice, Quot.sound]` only.

Files are in `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/`:
- `TopRows.lean` (1,992 lines, sha256 3e953da6…15972f)
- `check-toprows.log`
- `slice2/psi_cert.py`
- `slice2/bin_cert.py`

The two scripts are exact rational replays of the Lean certificates. Nothing was committed and no other file was edited.
