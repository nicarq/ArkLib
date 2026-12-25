Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PARTIAL

Slice 3 (challenge filter). Lean accepted isotropy (iii), the pool bounds (iv) and α ≥ 12/25 (i). The annulus bound (ii) is not proved: it is reduced in Lean to a one-frequency premise, `AnnulusOne`. No error was found in `orbit.md`, `proof.md` or `annulus.md`; the analytic steps of `annulus.md` were read but not formalised.

File: `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/Filter.lean` (namespace `AkitaFilter`, 2119 lines, about 290 KB, mostly certificate data).

## Check
- Command, run from `research/akita-completeness`: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/Filter.lean`
- Exit code 0, wall time 70 s (66 s user).
- All 22 `#print axioms` lines show only `propext, Classical.choice, Quot.sound`.
- No `sorry`, `axiom`, `native_decide`, `ofReduceBool` or `set_option`. Kernel computations use `decide +kernel` (16 uses).
- Log: `offset/lean-plan/check-filter.log`, with the sha256 of the file.

## Theorems Lean accepted

**(iii) Isotropy, general form.** The group is `act u v`, i.e. `c(X) ↦ X^v c(X^u) mod X^d+1` with `u` coprime to `2d`. `Invariant S` means the finite family `S` is closed under it.
- `sum_coord_eq_zero`: an invariant family has mean zero.
- `card_mul_sum_sq`: `d·Σ_S c_i² = #S·w` when every member has energy `w` (the trace, exact).
- `sum_mul_eq_zero (hd : d = 2^e)`: `Σ_S c_i c_j = 0` for `i ≠ j`.
- `sum_sq_linear (hd : d = 2^e)`: `Σ_S ⟨x,c⟩² = #S·(w/d)·‖x‖²` for every real `x`.
- `level_invariant`: every spectral level set of the shell is invariant, for any predicate on `|c(ω)|` over all `ω^d = −1`. This covers both the strict set `{ρ < t}` and the weak set `{ρ ≤ t}`.
- `innerSet_second_moment (hd : d = 128)`: on `I = {ρ < 13 − 351·2^-48}`, `Σ_I ⟨x,c⟩² = #I·(31/128)·‖x‖²`. Coordinate forms: `innerSet_mean`, `innerSet_cross`, `innerSet_diag`.

**(iv) Pool arithmetic.**
- `card_shell`: `#(shell d w) = C(d,w)·2^w`.
- `card_poolFail_le`: if at least `m` words are accepted, the number of `b`-pools with fewer than `k` accepted is at most `failNum N m b k = Σ_{j<k} C(b,j) m^j (N−m)^(b−j)`.
- `failNum_L4`, `failNum_L5`, `failNum_T`: with `N = 2^130` and `m = accFloor = (12/25)·C(128,31)·2^31`, `failNum·2^79 ≤ N^b` for (b,k) = (172,8), (165,7), (151,5).
- `accFloor_le (hd) (hA : Sandwich A)`: `accFloor ≤ #A`.
- `pool_runout_L4`, `pool_runout_L5`, `pool_runout_T`: for any 2^130-element candidate space with `accFloor ≤ #Acc`, `#poolFail·2^79 ≤ card^b`.

**(i) Acceptance rate.**
- `alpha (hd : d = 128)`: `12·#(shell d 31) ≤ 25·#(innerSet d)`.
- `card_sdiff_inner_le`, `card_inner_ge`: the dual-polynomial tail bound over the 64 conjugate pairs of roots.
- `momentSum_eq`, `moments_spec`: the 31 moments `Σ_c |c(ζ)|^(2k)`, `k ≤ 30`, equal the table. These are proved, not assumed.
- `cover0_ok`, `cover1_ok`, `dual_nonneg`, `dual_ge_one`: `Q ≥ 0` on `[0, 961]` and `Q ≥ 1` on `[(13 − 351·2^-48)², 961]`.

**(ii) Annulus, reduction only.**
- `card_annulus_le (hd : d = 2^e)`: `2·#(O \ I) ≤ d·#(band d 0)`, where `band` is the set of shell elements with `13 − 351·2^-48 ≤ |c(ζ)| ≤ 13`.
- `annulusBound_of_one (hd : d = 128)`: `AnnulusOne d → AnnulusBound d`.
- `inner_ratio (hd) (Sandwich A) (AnnulusBound d)`: `99909·#A ≤ 100000·#I`.
- `inner_ratio_pow`: the same raised to the `k`-th power.

## Trust boundary
`structure Sandwich (A)` has two fields: `inner_subset : innerSet d ⊆ A` and `subset_outer : A ⊆ outerSet d`. In words, `{ρ < 13 − 351/2^48} ⊆ A ⊆ {ρ ≤ 13}` among signed 31-subsets of 128 positions, where `ρ` is the maximum of `|c(ω)|` over `ω^128 = −1`. Lean does not see the integer predicate; I did not check `op_norm.rs` against this inequality.

## Certificate for α
- **Produced outside Lean:** `offset/lean-plan/filter/gen_alpha.py` reads the archive `refs/cert_d128_w31_gamma13.json` and emits:
  - the dual polynomial `Q` (degree 30, power basis, as positive and negative natural-number coefficient lists over a common denominator);
  - two dyadic interval covers (30 and 74 intervals);
  - the moment list;
  - two auxiliary tables of 60!-scaled generating-function coefficients.
- **Checked by the Lean kernel:**
  - Bernstein-form positivity of `Q` and `Q − 1` on every interval of the covers;
  - a Newton-identity recurrence that ties the tables to `Σ_i y_i^(2l) = d·C(2l,l)`, so the moments follow from the definition of the shell;
  - the final inequality `25·d·⟨Q,M⟩ ≤ 2·den·13·#shell`.
- Nothing from the JSON is trusted.
- The script's own recurrence reproduces the archive's published moments M0..M30, `q1_star` and `p0` exactly; it gives α = 0.480273907.
- Measured cost: about 10 s for the covers and about 50 s for the tables, inside the 70 s total.

## Numbers proved against the paper proof's
| Quantity | Paper proof | Proved in Lean |
|---|---|---|
| Acceptance rate α | certified 0.48027, needs ≥ 12/25 | ≥ 12/25 exactly |
| Second moment on `I` | (31/128)·Id | (31/128)·Id exactly |
| Pool run-out, 172 / 165 / 151 | 2^-80.13, 2^-79.65, 2^-79.09 | each ≤ 2^-79 |
| Annulus ratio | 0.00091 | 0.00091, conditional on `AnnulusOne` |

- `filter/pool_check.py` gives the exact run-out values 2^-80.1346, 2^-79.6535, 2^-79.0910.
- No slack was taken from the 0.18 budget.

## What the slice still needs
1. **`AnnulusOne d`**, i.e. `10^9·#(band d 0) ≤ 6825·#(shell d 31)` (β ≤ 6.825·10^-6; 64β = 0.0004368 = 0.00091·12/25). This is the only open mathematical premise; the Lean statement is in the file. A proof along `annulus.md` needs:
   - the kernel `K(r) ≥ 0` (ball-overlap autocorrelation and Bessel `J_0` product formula);
   - the lower bound `K ≥ D` on the annulus (a Bessel ODE energy argument);
   - low frequencies from exact moments up to order 110 (the moment machinery in this file extends to that, with larger tables);
   - a high-frequency Cauchy coefficient bound, plus a grid certificate.
   
   The grid for d = 128 in `fourier.py` has 660,477 cells (`results/fourier.json`): 80-bit fixed-point cosines by Chebyshev recurrence over 20,480 rows of 65 entries, two 63-term products per cell, and one 64th power per cell. That is about 8·10^7 big-number multiplications. My positivity checker ran about 4·10^5 kernel multiplications in 10 s, so I extrapolate 30 to 40 minutes of kernel time, split into column chunks. This is an extrapolation, not a measurement of the grid. The machine cost is not the obstacle; the Bessel analysis is, since Mathlib has no `J_0`. I know of no substitute.
2. **The product law for g_8, g_7, g_5** (PLAN leaf 28): that the first `k` accepted masks are independent and uniform on `A` given pool success. Not proved. The file gives the two factors separately: pool success ≥ 1 − 2^-79, and `(#I/#A)^k ≥ (1 − 0.00091)^k`. A union bound `1 − 2^-79 − k·0.00091` would avoid the product law at a loss of about 4·10^-6.
3. **The `Sandwich` hypothesis** against the actual integer filter code (premise 26).

## Referee notes
- The isotropy claim holds as stated, including for the strict threshold.
- The pool numbers and all 31 published moments reproduce independently.
- The sandwich margin arithmetic in `proof.md` holds: 351² = 123201 > 8·124² = 123008.
- Concrete statements take `{d} [NeZero d] (hd : d = 128)` rather than the literal `Fin 128`, because unifying two `NeZero 128` instance terms exceeds the elaborator's recursion limit. Callers instantiate `d := 128` and `hd := rfl`.

## Housekeeping
- Files written: `Filter.lean`, `check-filter.log`, `filter/gen_alpha.py`, `filter/pool_check.py`, all under `offset/lean-plan/`. Nothing else was edited; the archive was only read.
- No commits, no agents, no network.
- I killed one runaway Lean process of my own earlier in the run.
