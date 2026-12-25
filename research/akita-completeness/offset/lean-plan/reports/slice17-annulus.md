Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PARTIAL

`AnnulusOne` is still not proved, and steps 1 to 3 show it cannot be dodged for the filter as coded. The product law is proved, and the filter facts are delivered in the `MaskLaw` form that `Terminal.lean` consumes, with the annulus ratio and three other facts as explicit hypotheses. No error found in `annulus.md`, `orbit.md` or `proof.md`.

## Decision for you first: a change that removes the annulus premise
Make the filter exact. I did not make this change.
- **Code** (`op_norm.rs`, `accept_strict_parts`): when `decide_parts` returns `Indeterminate`, decide `γ(c) ≤ 13` exactly instead of rejecting. A fixed precision of about 640 bits suffices: `169 − |c(ω)|²` is a nonzero algebraic integer of degree 64 whose conjugates are at most 792 in size, so it is at least `792^-63 ≈ 2^-607` [argued, not in Lean]. The band is hit about once in 10^11 candidates, so cost is nil.
- **Model**: replace "any `Filter` between `Inner` and `Outer`" by `acc = Outer`, and `Inner` by `Outer` in `pi5` and `MaskLaw`.
- **Completeness**: the accepted set becomes the level set `O`, which `Filter.lean` already proves invariant and isotropic (`level_invariant`, `sum_sq_linear`). Then η = 0, g_k = 1 − 2^-79, and B drops from 0.4515 to about 0.395.
- **Soundness**: unchanged. Accept still implies `γ ≤ 13`, and the challenge set grows by a relative 10^-11.
- **Cost**: it changes challenge derivation on band candidates, so it is a consensus change needing a version bump. The code trust premise becomes "the predicate equals `{ρ ≤ 13}` on the shell".

## Step 1: how the rows use the bound, and how weak it can be
The bound enters only through g_k = (1 − 2^-79)(1 − η)^k with η = 64β/α, α = 12/25. The sensitive place is r̄_4 = (a_4 + 1 − g_8)/(a_4 − ε), because a_4 is only 0.0188. `annulus/loss.py` reproduces B = 0.451487 at η = 0.00091 (floating point, a sensitivity table only).

| η | β | r̄_4 | B (best θ_5) | loss |
|---|---|---|---|---|
| 0 | 0 | 1.008 | 0.3946 | −0.0568 |
| 0.00091 | 6.825·10^-6 | 1.398 | 0.4515 | 0 |
| 0.001226 | 9.19·10^-6 | — | — | 0.02 |
| 0.002467 | 1.85·10^-5 | — | — | 0.10 |
| 0.003676 | 2.76·10^-5 | — | — | 0.18 |

- A weaker bound buys almost nothing: the whole slack allows only 4 times the archive's β.
- The current bound already costs 0.057 of B.

## Step 2: the real accepted set is not invariant
Proved by witness at production parameters (d = 128, q = 48, T = 13, weight 31).
- `annulus/opnorm_port.py` is an exact integer port of the table and predicate; `eps_root` = 1.
- **Shifts.** The acceptance test is `R² + I² + 2r(|R|+|I|) + 2r² ≤ T²·2^96`, and `|R|+|I|` is not rotation invariant. The accepted radius runs from about 13 − 31·2^-48 at phase 0 to 13 − 43.8·2^-48 at 45°, and `X^v` turns the phase.
- **Witnesses.** A full enumeration of one symmetric class gave 163 near-threshold candidates and 47 witnesses (`annulus/witness.json`). The first has ρ = 13 − 42.9·2^-48: accepted as is, `Indeterminate` under `X^92`, and not accepted at 12 of 128 shifts.
- **Table.** 248 of 256 entries violate `T[t+128] = −T[t]`, because `downscale_round` takes a floor of the midpoint. So exact invariance under `X ↦ X^u` is not available either, though no witness in this class showed a `u`-only difference.
- **What does hold.** `c ↦ −c` is exact, which gives mean zero only, not the cross terms.

## Step 3: no elementary proof at the needed β
- **Exact moments, as `Filter.lean` does for α.** `annulus/moment_limit.py` (exact rationals) gives the least `E[p²]` with `p(169) = 1`: 5.97·10^-3 at degree 30, 2.12·10^-3 at 110, 1.91·10^-3 at 126. A squared dual certificate cannot beat that, which is 280 times the needed 6.8·10^-6.
- **Conditioning on a few signed positions.** A thin annulus is one condition, so one step gains about 2/100, and more steps need worst-case counts of cyclotomic sums near a circle. The norm bound for those is 792^-63. [argued]
- The true β is about 5·10^-15; the difficulty is only in proving a two-dimensional local bound at scale 10^-3.

## Step 4: the analytic route, with a measured cost
- **Mathlib.** It has no J_0: `Analysis/SpecialFunctions/Bessel.lean` exists but I did not open it; the other matches are Bessel's inequality and Bessel potentials.
- **A Bessel-free variant** [designed, not formalised]: average the product Fejér kernel `sinc²·sinc²` over about 83,000 equally spaced centres on the circle.
  - Positivity is explicit.
  - The lower bound in the annulus is the elementary "some centre is within c/T".
  - The low part is the archive's `B_k` moment sum with no π.
  - The high part is the same sector grid.
  - Cost: the constant is about 1.8 times worse than the archive's `D`. So either T ≈ 9,500 (about 2.2 million cells) or β ≈ 1.25·10^-5 (B loss about 0.05).
- **Kernel cost, measured** (`annulus/kernel_bench.sh`, `kernel_bench.log`): one grid corner (a 64-row Chebyshev step and two 64-term products at 2^80) takes 11.5 ms with naturals and 24 ms with integers, under load from other workers. For 660,477 cells that is about 2.1 hours single-threaded, against the filter report's extrapolated 30 to 40 minutes.
- **Size** [guess]: 2,500 to 3,500 lines, 10 to 20 worker-days. None of it is proved here.

## Lean accepted (`offset/lean-plan/Annulus.lean`, namespace `AkitaAnnulus`, 844 lines)
Generic, for any finite candidate type, Bool test `q`, and inner predicate `i` that implies `q`:
- `firstW_eq_some_iff`: the first W of a list equal `m` iff `ofFn m` is a prefix.
- `card_prefix`, `card_event`: every accepted W-tuple has the same number `cnt N a n W` of pools above it.
- `card_success`, `success_iff`: success count is `cnt·a^W`; success iff at least W entries are accepted (the complement of `AkitaFilter.poolFail`).
- `pool_inner_exact`: Pr[success, all inner, Q]·a^W = Pr[success]·b^W·Pr_{I^W}[Q]. This is PLAN leaf 28.
- `pool_inner_le`, `pool_inner_count`, `pool_G_eq`: the row form (≤ Pr_{I^W}[Q]), the count form, and Pr[G]·a^W = Pr[success]·b^W.
- `pool_notG_le`: Pr[G^c] ≤ 1 − (1 − ε)(1 − η)^W.

On the Model objects (`poolMasks`, `mask31`, `Filter`, `Inner` copied from `Model.lean` 1360–1408):
- `poolMasks_eq`: `poolMasks` is `firstW` of the filtered pool mapped by `mask31`.
- `poolMasks_inner_le`, `poolMasks_inner_exact`: the product law for every `F`, n, W, Q.
- `notG_le`, `notG_le_orbit`: Pr[G^c] ≤ 1 − (1 − 1/2^79)(1 − 91/100000)^W.

In the coordinator's form (`Shell31`, `Isotropic`, `PoolLaw`, `MaskLaw` copied from `Terminal.lean` 4122–4150):
- `poolLaw_of`: `PoolLaw F I W n ((1 − ε)(1 − η)^W)` for one filter.
- `maskLaw_of`: `MaskLaw W n ((1 − 1/2^79)·(1 − 91/100000)^W)` for every W and n, so it covers (8, 172), (7, 165), (5, 151) with the paper's g_8, g_7, g_5. Row values are unchanged.
- `maskLaw_of_eta`: the same with a general 1 − η.

## Hypotheses of `maskLaw_of`, i.e. what is still open
1. `hratio`: `99909·#accepted ≤ 100000·#InnC` for every filter. This is `AkitaFilter.inner_ratio` read on candidates, and it rests on `AnnulusOne`. **Open.**
2. `MaskBij`: on in-range 130-bit candidates `mask31` is a bijection onto weight-31 masks. Not in this folder; `Colex.lean` has `colexSet` injectivity and the law on 129-bit candidates. Needed because `MaskLaw` is stated on masks while the pool draws candidates.
3. `I.Nonempty` and `Isotropic I`: these are `AkitaFilter.alpha` and `innerSet_mean/cross/diag`, but stated on Filter's `eval`/`IsShell`, not on Model's `evalOdd`/`Shell31`. The translation is not written.
4. `hpool`: `#{pools with fewer than W accepted}·2^79 ≤ card`. This is `AkitaFilter.pool_runout_*` with `Acc = {accB F}`; it needs `accFloor ≤ #accepted`, which again needs item 2.

The `MaskLaw` shape is right for the unedited filter. Under the exact-filter change, its replacement is the same predicate with `Outer` for `Inner` and g = 1 − 1/2^79.

The union-bound alternative was not needed, since the product law is exact.

## Check
- Command, from `research/akita-completeness`: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/Annulus.lean`
- Exit code 0, 5 s wall. Log: `offset/lean-plan/check-annulus.log`, with sha256 of `Annulus.lean`, `Model.lean`, `Terminal.lean`.
- 17 `#print axioms` lines: 16 show `[propext, Classical.choice, Quot.sound]`, and `firstW_eq_some_iff` shows `[propext, Quot.sound]`.
- No `sorry`, `axiom`, `native_decide`, `ofReduceBool` or `set_option`.

## Housekeeping
- `Annulus.lean` is generated by `annulus/build.sh` from `part0_pool.lean` and `part1_model.lean`, plus the copied lines; the line numbers are hard-coded against the current `Model.lean` and `Terminal.lean`.
- Files written, all under `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/`: `Annulus.lean`, `check-annulus.log`, and in `annulus/`: `build.sh`, `part0_pool.lean`, `part1_model.lean`, `loss.py`, `opnorm_port.py`, `witness_search.c`, `witness_search.py`, `witness_check.py`, `witness.json`, `moment_limit.py`, `kernel_bench.sh`, `kernel_bench.log`.
- Nothing else edited. No commit, no agents, no network. Akita was only read.
- The witness search ran 8 processes for a few minutes, and the kernel benchmark ran Lean outside `lean-check.sh`, one run at a time.
