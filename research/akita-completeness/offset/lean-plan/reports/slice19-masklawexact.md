Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS

The mask law for the exact filter is proved in Lean with no open hypothesis, at all three levels, and the terminal exhaustion row follows from it. The outer-set formulation does not fail anywhere: the model's `Outer` on the shell is exactly `AkitaFilter.outerSet 128`, the level set that `level_invariant` covers (`mem_outerMasks`). No error found in the paper proof.

## Check
- Command, from `research/akita-completeness/`: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/MaskLawExact.lean` (wrapped by `masklawexact/check.sh`, which rebuilds the file first).
- Exit code 0, wall time 86 s, Lean 4.36.0, warnings as errors.
- All 17 `#print axioms` lines show `[propext, Classical.choice, Quot.sound]`.
- No `sorry`, `axiom`, `native_decide`, `ofReduceBool` or `set_option` outside the `#print axioms` lines (count 0 in the log).
- Log: `offset/lean-plan/check-masklawexact.log`, with sha256 of the file and of the seven sources it copies from. `MaskLawExact.lean` is `41c35802…001eab5`.

## Theorems Lean accepted (namespace `AkitaOffset.C1`)
**Link 1, colex bijection**
- `maskBij : MaskBij`: on in-range 130-bit candidates `mask31` lands in `Shell31`, is injective, and is onto `Shell31`. Same structure as the hypothesis in `Annulus.lean`.

**Link 2, translation**
- `evalOdd_eq`: `evalOdd c k = AkitaFilter.eval c (oddRoot 128 k)`.
- `outer_iff`, `shell31_iff`: `Outer` is `Spectral (· ≤ 13)`, and `Shell31` is `IsShell 31`.
- `mem_outerMasks`: `c ∈ outerMasks ↔ Shell31 c ∧ Outer c`, with `outerMasks := AkitaFilter.outerSet 128`.

**Link 3, nonempty and isotropic**
- `outerMasks_isotropic : Isotropic outerMasks`: mean zero, cross terms zero, `128·Σ c_i² = 31·#O`.
- `accFloor_le_outerMasks`: `accFloor ≤ #outerMasks`, from `alpha` and inner ⊆ outer.
- `outerMasks_nonempty`.

**Link 4, pool run-out and the law**
- `poolMasks_mem`: every mask the filter selects lies in its accepted set, so "all masks in O" is the same event as "the pool gives W masks".
- `poolMasks_exact`, `poolMasks_outer_exact`: `Pr[pool gives m, A(m)]·#O^W = Pr[pool gives W masks]·#{m ∈ O^W | A(m)}`, for every n, W, A. This is an identity.
- `runout_le`, `runout_outer`: the pool gives fewer than W masks with probability at most `1/2^79` for (172, 8), (165, 7), (151, 5). Out-of-range candidates count as rejected, as in `poolMasks`.
- `poolLaw_exact`: `PoolLaw F I W n (1 − 1/2^79)` for any filter whose accepted masks are exactly `I`.
- `maskLawExact_L4 : MaskLawExact 8 172 (1 − 1/2^79)`, `maskLawExact_L5 : MaskLawExact 7 165 (1 − 1/2^79)`, `maskLawExact_T : MaskLawExact 5 151 (1 − 1/2^79)`.

**Terminal row**
- `admT_prob_of`: one terminal attempt is admitted with probability at least `g·(1 − 31x/1135350370)`, from the law of one filter.
- `rowTexExact (hx : xT ≤ 36098785) : RowTexExact xT (2/10^26)`.
- `rowTexExact_table : RowTexExact 36098785 0.000000000001`.

## Statements I chose
- `outerFilter : Filter` has `acc := Outer`.
- `MaskLawExact W n g` is `MaskLaw` with `Outer` for `Inner` and the single filter: `∃ I, (∀ c, c ∈ I ↔ Shell31 c ∧ Outer c) ∧ I.Nonempty ∧ Isotropic I ∧ PoolLaw outerFilter I W n g`.
- `RowTexExact xT τ` is `RowTex` with `outerFilter` in place of "every `F : Filter`": `∀ s : St 6, Legal6 s → ET s ≤ xT → uPr (Fin 4096 → At 6) (fun a => ∀ k, ¬ admT outerFilter s (a k)) ≤ τ`.
- I did not prove the literal `RowTex`, because it quantifies over every sandwich filter, which is the unedited protocol.

## Numbers
| Quantity | Paper (η = 0.00091) | Exact filter |
|---|---|---|
| g_8 | 0.992743 | 1 − 2^-79 (proved) |
| g_7 | 0.993647 | 1 − 2^-79 (proved) |
| g_5 | 0.995458 | 1 − 2^-79 (proved) |
| T_Tex | 3.9·10^-26 | ≤ 2·10^-26 (proved); one attempt admitted with probability ≥ 0.014346 |

Sensitivity of the other rows, from `masklawexact/rows.py`, which calls `annulus/loss.py`. This is floating point, not a certificate.

| Row | Paper | Exact, paper θ_5 = 0.12611 | Exact, θ_5 = 0.12686 |
|---|---|---|---|
| a_4 | 0.0188017 | 0.0189391 | 0.0189391 |
| r̄_4 | 1.3976428 | 1.0083620 | 1.0083620 |
| p_5,min | 0.0018859 | 0.0027043 | 0.0019543 |
| T_4ex | 6.8·10^-34 | 3.9·10^-34 | 3.9·10^-34 |
| T_5in energy | 0.00146613 | 0.00105777 | 0.00105777 |
| T_5in range state | 0.229019 | 0.173725 | 0.172697 |
| T_5ex | 0.000441713 | 0.0000154694 | 0.000333907 |
| T_Tin | 1.16·10^-18 | 8.1·10^-19 | 1.12·10^-18 |
| B | 0.451487 | 0.395358 | 0.394649 |

- r̄_4 becomes `(a_4 + 2^-79)/(a_4 − ε_4)`; almost all of the gain in B comes through it, in the T_5in range-state row.
- No slack was taken from the 0.18 budget; B gains about 0.056.

## What has to change in `Model.lean`
No slice outside `Annulus.lean` uses the fields `Filter.inner` or `Filter.outer` (I grepped the folder), so the smallest edit is:
1. Add `def outerFilter : Filter := ⟨Outer, fun c h k => (h k).le.trans (by norm_num), fun _ h => h⟩`.
2. In `structure Request`, drop the field `filter : Filter` and add `def Request.filter (_ : Request) : Filter := outerFilter`. Every `x.filter` in the assembly then keeps its text.
3. `pi5`: replace `(∀ r, Inner (m r))` by `(∀ r, Outer (m r))`, or drop the clause. Under the exact filter it is implied by `poolMasks F 7 a.1 = some m` (`poolMasks_mem`).
4. In `Row4ex`, `Row5inE`, `Row5inS`, `Row5ex`, `RowTin`, `RowTex`: delete the binder `(F : Filter)` and write `outerFilter` for `F`. In `abortBoundIdeal_of_rows` (lines 2372 to 2406) each `h x.filter …` becomes `h …`.
5. Trust premise 26 becomes "the code's predicate equals `{ρ ≤ 13}` on the shell", replacing the `Sandwich` hypothesis.

## What has to change in `Terminal.lean`
- `MaskLaw` becomes `MaskLawExact` as stated above.
- `admT_prob` becomes `admT_prob_of`. Its proof is Terminal's own: lines 463 to 540 of `terminal/part4_exhaust.lean` are copied unchanged by script, and only the first two lines differ.
- `g5` becomes `1 − 1/2^79`. `rowTex` and `rowTex_table` become `rowTexExact` and `rowTexExact_table`, with no hypothesis.
- `L4Ratio e4 r4` becomes: `∀ (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 → uPr (At 4) (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197) ≤ r4 * uPr (At 4) (adm4 outerFilter bl s)`, to be proved with r4 = 1.0083621 from `maskLawExact_L4`.
- `rowTin`, `row5inE` and `attemptT` need only `F` replaced by `outerFilter`; they use no filter fact.

## Still needed, outside this slice
- `Row4ex`, `Row5ex`, `Row5inS` and `L4Ratio` for the exact filter. They consume `maskLawExact_L4` and `maskLawExact_L5` the way `admT_prob_of` consumes `maskLawExact_T`.
- The table values for the changed rows, if you want the improved B rather than the old table. The old table values remain valid upper bounds wherever the new row is smaller.

## Lean pitfall
Unifying `outerMasks` or `outerFilter` against a generic lemma with implicit arguments sometimes hits "maximum recursion depth" at the literal 128. I avoided it by proving the isotropy over a generic `d` with `hd : d = 128`. One convenience corollary (`poolMasks_outer_mem`) would not elaborate and is dropped; the generic `poolMasks_mem` covers it.

## Housekeeping
- `MaskLawExact.lean` is 8,017 lines, of which about 510 are new. `masklawexact/build.sh` restates by script, with identical text, the `AkitaFilter` namespace of `Filter.lean`, the body of `Terminal.lean`, `annulus/part0_pool.lean`, and three line ranges of `Colex.lean` (134–198, 304–309, 335–349). Rerun it if any of those change; it checks anchor lines first.
- I deleted `annulus/__pycache__` by mistake during cleanup. It is a regenerable bytecode cache in slice 17's folder; nothing else outside my slice was touched.
- No commit, no agents, no network.

Files are in `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/`:
- `MaskLawExact.lean`
- `check-masklawexact.log`
- `masklawexact/` (`build.sh`, `check.sh`, `devcheck.sh`, `rows.py`, `part0_header.lean`, `part1_colex.lean`, `part2_filter.lean`, `part3_law.lean`, `part4_terminal.lean`, `part9_axioms.lean`, and `dev/` scratch)
