Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PARTIAL

Lean accepts hr.md Lemmas 4.1 and 4.2 with the `finish.py` numbers on an abstract unit model, row `T_5ex` for the exact filter with no hypothesis, and row `T_5in` (range state) for the exact filter from two stated hypotheses. The link from the model's cells to the unit model (`RangeLink`) is not proved, so `Row5inS` is still open. No error found in the paper proof.

## Things to know first
- **Kickoff slip.** The kickoff asks for `Row5ex e5 θ5 1e-12`. `Model.lean` (`chain_le`) and the table use `0.000441711531`. `1e-12` is not reachable at `θ5 = 0.12611`: the one-attempt admission probability is about 0.0027, so the row is about `1.5·10⁻⁵`.
- **`Row4ex` does not fall out** of this argument. It needs the L4 encoding charge, and it is now owned by the `L4Attempt.lean` worker, as is `L4Ratio`.
- **The literal `Row5ex` / `Row5inS` of `Model.lean` are not proved.** They quantify over every sandwich filter. Following the coordinator's decision I proved the `outerFilter` forms (`Row5exExact`, `Row5inSExact`).
- **I did not prove the sandwich form with filter facts as hypotheses.** The Lemma 4.1 and 4.2 theorems are filter-independent; they take the density factor `(25/12)^7` as a number.

## Check
- Command, from `research/akita-completeness/`: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/L5Range.lean` (wrapped by `l5range/check.sh`, which rebuilds the file first).
- Exit code 0, wall time 687 s, peak memory about 23.5 GB, Lean 4.36.0, warnings as errors.
- All 15 `#print axioms` lines show `[propext, Classical.choice, Quot.sound]`.
- 0 occurrences of `sorry`, `axiom`, `native_decide`, `ofReduceBool`, `set_option` outside the `#print axioms` lines.
- Log: `offset/lean-plan/check-l5range.log`. sha256 of `L5Range.lean` is `dca16d54…bcd283`.

## Theorems Lean accepted

**Lemma 4.1, even positions (namespace `L5Range`)**
- `even_coefficient`: `outW 64 32 48 cntsE (-2080) 2015 * 10^20 ≤ 1283716364298 * goodW 64 32 48 cntsE`. One coefficient of seven rows plus a uniform offset leaves `[-2080, 2015]` with probability at most 1.283716364298·10⁻⁸ under the signed shell. Rows: four uniform low-digit rows, three field rows with the exact laws of digits 0, 2, 4 of uniform Z_q.
- `even_le`: `64·128·(25/12)^7·1283716364298/10^20 ≤ evenLog ≤ 17913084/10^9`, with `evenLog = 5163094903766975/2^58`, the `EVEN` of `hr/l5.log`.

**Lemma 4.2, odd positions (namespace `L5Range`)**
- `hazard`: hr.md Lemma 3.3 on an exact packed law, for `e^h = P/Q`, checked by the kernel on all tail weights.
- `odd_hazard`: for the three field rows (digits 1, 3, 5) plus the offset, at `e^h = 73/72` and every shift `|y| ≤ 7936`: upper tail at most `4.140588357988·10⁻¹²·(73/72)^y`, lower tail at most `1.712690073340·10⁻¹²·(72/73)^y`.
- `shell_mgf`: Step 2 for any degree N and weight k. The sum of `e^{hY}` over the signed shell is at most `|shell|·exp((k/N)·κ(h)·‖s‖²)` for `|s| ≤ 64`, with `κ(h) = (cosh 64h − 1)/4096`. Uses `cosh_chord` (chord by the power series) and Maclaurin.
- `outside_le`: Step 3, combining the hazard bounds with the top-row moment.
- `odd_coefficient`: for four top rows with `|s| ≤ 64` and energy E, one coefficient fails with probability at most `Kodd·exp(codd·E)`, with `Kodd = 5853278431328/10^24` and `codd = (31/128)·κ(log(73/72))`.
- `odd_positions`: Step 4. If `Z p ≥ 0`, `Σ Z ≤ 776026197`, `E p ≤ (√(2 Z p)/64 + √896)²` and `pr p ≤ 128·(25/12)^7·Kodd·exp(codd·E p)` for the 64 positions, then `Σ pr ≤ 3845529/10^9`.

**Rows for the exact filter (namespace `AkitaOffset.C1`)**
- `cap5_prob`, `adm5_prob`: one L5 attempt is admitted with probability at least `g·(1 − 31x/1603011704) − pi5Exact s`.
- `row5exExact (hp : p ≤ (1 − 1/2^79)(1 − 31 e5/1603011704) − θ5) : Row5exExact e5 θ5 ((1 − p)^4096)`. No hypothesis; it uses `maskLawExact_L5`.
- `row5exExact_table : Row5exExact (90098125/2) (12611/100000) (15239/10^9)`.
- `uPr_markov`: `θ·Pr_a[Pr_b[B a b] > θ] ≤ Pr_{a,b}[B]`.
- `row5inSExact (hR : L4RatioExact e4 r4) (hr0 : 0 ≤ r4) (hμ : RangeLink μ) (hμ0 : 0 ≤ μ) (hθ : 0 < θ5) : Row5inSExact e4 θ5 (r4·(μ/θ5))`.
- `row5inSExact_table (hR : L4RatioExact e4 (10083621/10^7)) (hμ : RangeLink (17913084/10^9 + 3845529/10^9)) : Row5inSExact e4 (12611/100000) (17398/10^5)`, for every `e4`.

## Statements I chose
- `pi5Exact`, `In5Exact`, `Row5exExact`, `Row5inSExact`: the Model predicates with the binder `(F : Filter)` removed, `outerFilter` for `F`, and `Outer` for `Inner` in `pi5`.
- `L4RatioExact e4 r4`: the exact form from the slice-19 report.
- `RangeLink μ`: for every `z : Fin 256 → Fin 128 → ℤ` with `normSq z ≤ 776026197`, over (`o^(4)`, fresh field cells `Ph 4`, one L5 attempt), the probability that the L4 range holds for `z + o` and `bad5 (mkWit (z + o) c) a5` is at most μ. `bad5` is the event inside `pi5Exact`. This is hr.md Lemma 4.3 for a fixed `z_4`.
- Lemma 4.2 uses one `h` with `e^h = 73/72` (h ≈ 0.013793) and a six-point grid (0, 30200, 4890000, 382000000, 725000000, cap). hr.md uses h on a 0.0005 grid and 161 points. The bound proved is the same, and `min(1, ·)` is not needed.

## Numbers
| Quantity | Paper | Proved |
|---|---|---|
| Even, per coefficient | 1.283717·10⁻⁸ | 1.283716364298·10⁻⁸ |
| Even positions | 0.017913084 | ≤ 0.017913084 |
| Odd positions (cap_L4) | 0.003845529 | ≤ 0.003845529 |
| T_5ex (e5 = 45,049,062.5, θ5 = 0.12611) | 0.000441711531 | 0.000015239, exact filter, unconditional |
| T_5in range state (θ5 = 0.12611) | 0.229019266418 | 0.17398, exact filter, conditional on the two hypotheses |

- The range-state value puts r̄_4 on both terms: `r4·(even + odd)/θ5`. The paper's form `(r4·even + odd)/θ5` would give 0.173725. I took the simpler form because it costs only 2.6·10⁻⁴.
- No slack taken from the 0.18 budget.

## What the slice still needs
1. **`RangeLink (0.017913084 + 0.003845529)`** on the model's cells. This is the main gap. It needs:
   - the reindexing of `cells lay5` / `pack` / `foldZ` to the unit model (32 single and 48 pair units, sign-flip symmetry of the shell, one law for every coefficient);
   - the density step `|shell|^7/|O|^7 ≤ (25/12)^7` from `poolMasks_outer_exact` and `accFloor_le_outerMasks`;
   - the field digit laws (`laws.py` prints the counts I used) and the uniform low digit of `z + o`;
   - the union over 64·128 coefficients per parity.
2. **Step 1 of Lemma 4.2** (Minkowski, `E_p ≤ φ(Z_p)`). It is the hypothesis `hE` of `odd_positions`; I did not prove it or verify where 896 comes from.
3. **`L4RatioExact e4 (10083621/10^7)`**, from the `L4Attempt.lean` worker.

## Housekeeping
- `L5Range.lean` is 9,976 lines. `l5range/build.sh` restates by script, with identical text and anchor checks: `PackedConv.lean` lines 18–155, `TopRows.lean` lines 27–244 (inside `namespace Top`), and the body of `MaskLawExact.lean` (line 2 to the line before its first `#print axioms`). Rerun it if any of those change.
- The numeric certificates are `decide +kernel` on natural-number arithmetic; `strictN` forces evaluation so the kernel stays near 23 GB. `strictN` must not be run with `#eval`: the compiled `Nat.rec` loops, and one such run of mine reached 67 GB before I killed it.
- I killed only my own processes. No commit, no agents, no network. Nothing outside `L5Range.lean`, `check-l5range.log` and `l5range/` was written.

Files are in `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/`:
- `L5Range.lean`
- `check-l5range.log`
- `l5range/` (`build.sh`, `buildtop.sh`, `check.sh`, `part0_header.lean`, `partA1.lean`–`partA4.lean`, `partB1.lean`–`partB3.lean`, `partC.lean`, `partZ.lean`, `laws.py`, `grid.py`, `oddgrid.py`)
- `oddgrid.py` reads a scratch dump at `/tmp/l5r/tlaw.txt` that is not in the repo; Lean rechecks every constant it found.
