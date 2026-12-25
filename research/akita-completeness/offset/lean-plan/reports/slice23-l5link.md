Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS (with three stated hypotheses, each a theorem already proved in another checked file)

Lean accepts `RangeLink (17913084/10^9 + 3845529/10^9)` on the model's cells, at the exact constant, and from it `Row5inSExact e4 (12611/100000) (17398/10^5)`. So τ = 0.17398, with no slack taken. No step of hr.md Lemma 4.3 or of Step 1 of Lemma 4.2 is false or unsupported for the model's layout.

**What "no hypothesis" still needs.** The final theorem is not hypothesis-free in this single file, because I did not rerun the 11-minute, 23 GB certificates. It takes three hypotheses:
- `EvenCoefficient`: the statement text of `L5Range.even_coefficient`.
- `OddCoefficient`: the statement text of `L5Range.odd_coefficient`, with `Real.exp` written out and the binder `hs` anonymous.
- `L4RatioExact e4 (10083621/10^7)`: proved as `l4RatioExact` in `L4Attempt.lean`.

The assembly discharges all three by applying those theorems. One thing for the assembler to watch: my file restates the unit-model definitions (`outW`, `goodW`, `outWy`, `cntsE`, `cntsO`, `shellTs`, `topSum`, `shellN`, `Kodd`, `codd`) by script from `l5range/part*.lean`, so the names `L5Range.*` exist in both files.

## Check
- Command, from `research/akita-completeness/`: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/L5Link.lean` (wrapped by `l5link/check.sh`, which rebuilds the file first).
- Exit code 0, wall time 97 s, Lean 4.36.0, warnings as errors.
- All 16 `#print axioms` lines show `[propext, Classical.choice, Quot.sound]`.
- 0 occurrences of `sorry`, `axiom`, `native_decide`, `ofReduceBool`, `set_option` outside the `#print axioms` lines.
- Log: `offset/lean-plan/check-l5link.log`, with sha256 of the file and of the sources it copies.

## Theorems Lean accepted (namespace `AkitaOffset.C1`)

**Main**
- `rangeLink (hE : EvenCoefficient) (hO : OddCoefficient) : RangeLink (17913084/10^9 + 3845529/10^9)`. `RangeLink` is the text of `l5range/partC.lean`, copied whole.
- `row5inSExact_final (hE) (hO) (hR : L4RatioExact e4 (10083621/10^7)) : Row5inSExact e4 (12611/100000) (17398/10^5)`, for every `e4`.

**(1) Reindexing to the unit model**
- `pack_S`, `pack_A`, `pack_B`: `pack` on the 32 single and 48 pair units (one digit in one coordinate; `a + b` and `b − a`).
- `zRow_rowOf`, `hRow_rowOf`, `wRow_rowOf`, `row_fiber`: a model row is a unit-model row, and the number of (source, mask) pairs giving a row is its unit-model weight.
- `negMul_sgv` with `rotS`: one coefficient of the negacyclic product is a sum over coordinates of a rotated mask with sign flips, and the rotation is a bijection of the shell. This is the sign-flip symmetry and "one law for every coefficient".
- `card_TS`, `top_sum`: the shell has `C(128,31)·2^31` elements, and L5Range's top-row masks cover each shell mask `2^97` times.
- `cellA`, `cellB`: the layout of `S_5` at position p. Rows 0 to 3 read digit `p mod 2` of element `64r + ⌊p/2⌋`; rows 4 to 6 read the digits `2i + (p mod 2)` of three distinct field elements.
- `block_sum`, `two_blocks`, `genW_split`: the counts `outW`, `goodW`, `outWy` as sums over independent sources.

**(2) Density**
- `pool_shell`: an event of the seven masks on the pool event has at most `(25/12)^7` times its probability under seven independent shell masks. It uses the exact product law (`poolUpper_of`, from `poolMasks_exact`), `accFloor_le_outerMasks` and `accFloor_eq`.

**(3) Digit laws**
- `Df_count`: the counts L5Range used (`cntF0`, `cntF1`, `cntF2` for digits 2, 3, 4, and `cntF5`) are `FieldDigits.marginal64`. The kernel checked all 384 entries (`law64_cntD`).
- `Dl_count`: the low digit of `z + o` is uniform for a uniform offset.

**(4) Union**
- Inside `rangeLink`: union over 128 positions × 128 coefficients, split by parity (`sum_parity`). The even side is `64·128·(25/12)^7·1.283716364298·10⁻⁸ ≤ 0.017913084`; the odd side is `odd_positions`.
- `coef_even`, `coef_odd`: the per-coefficient bounds on the model's sample space.

**(5) Step 1 of Lemma 4.2**
- `top_abs_le`: `|t| ≤ |x|/64 + 1` for the top digit of `x + o`.
- `weighted_minkowski`, `top_energy_le`, `sTop_energy`: the committed top cells of one odd position have energy at most `(√(2 Z_p)/64 + √896)²`.
- `sum_Zp`: `Σ_p Z_p = ‖z_4‖²` over the 64 odd positions, so `hcap` and `hE` of `odd_positions` are discharged.
- `sTop_abs`: the committed top cells satisfy `|s| ≤ 64`.

## Where 896 comes from
896 = 4 · 224: four cells per position, each with total logical weight Σw = 224 (`wR_sum`). The factor 2 in `√(2 Z_p)` is `w ≤ 2`. The Minkowski step is `Σ w(a+1)² ≤ (√(Σ w a²) + √(Σ w))²` with `a = |z|/64`.

## Points where the Lean differs in form from hr.md (none is an error)
- **Field row order rotates with the position.** Rows 4, 5, 6 hold digits `p mod 6`, `(p+2) mod 6`, `(p+4) mod 6`, because 128 mod 6 = 2. The set is {0,2,4} or {1,3,5} as hr.md says, from three distinct field elements, but the order is not fixed. L5Range fixes one order; I index the rows by digit class, so its law applies at every position.
- **"|s| ≤ 64 in the top cells" is the committed bound.** The logical top digits lie in [−32, 31]; packing gives 64.
- **Even positions drop the L4 range event by monotonicity.** With `z_4` fixed in `RangeLink`, completeness.md Lemma 6.4 is not needed.
- **hr.md has no numbered Lemma 4.3.** The label comes from `finish.py`; the statement proved is `RangeLink`.

## Numbers
| Quantity | Paper | Proved |
|---|---|---|
| Even positions | 0.017913084 | ≤ 0.017913084 |
| Odd positions | 0.003845529 | ≤ 0.003845529 |
| μ in `RangeLink` | 0.021758613 | 0.021758613 |
| T_5in range state (θ5 = 0.12611, r̄_4 = 1.0083621) | 0.229019266 (sandwich filter) | 0.17398 (exact filter) |

## Restated, by script with identical text
- The body of `MaskLawExact.lean` (line 2 to the line before its first `#print axioms`).
- `FieldDigits.lean` from `namespace FieldDigits` to `fZ_le_64`.
- From `l5range/part*.lean`: the unit-model definitions, `even_le`, `odd_positions` with its helpers, and all of `partC.lean`.
- `poolUpper_of` from `l4attempt/part1_charge.lean`.
- `pack_matrix` is my own restatement of `PackEnergy.pack_eq`.

`build.sh` checks anchor lines and fails if a named declaration is missing. Rerun it if any source changes.

## Lean pitfalls met
- A closed `Nat.choose 128 31` in a goal made `rw` hang; arithmetic on it must be done with the binomial generalised to a variable (`density_arith`).
- Generic lemmas about function types need explicit `[DecidableEq ι]` arguments. Otherwise the classical instance fails to unify with `Fin n`'s at the literals 128 and 256 ("maximum recursion depth").
- The same error appears when `mem_univ` is applied on `Fin 128 → Bool`; `by simp` works.

## Housekeeping
- Nothing outside `L5Link.lean`, `check-l5link.log` and `l5link/` was written. No commit, no agents, no network.
- I killed only my own Lean processes (two timed-out dev compiles).
- The scratch folder `/tmp/l5link` is removed; `l5link/dev.sh` recreates it for incremental checks.

Files are in `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/`:
- `L5Link.lean` (generated, 10,894 lines, about 1,500 new)
- `check-l5link.log`
- `l5link/` (`build.sh`, `check.sh`, `dev.sh`, `extract.py`, `part0_header.lean`, `part1_tools.lean`, `part2_units.lean`, `part3_model.lean`, `part4_core.lean`, `part5_link.lean`, `part9_axioms.lean`)
