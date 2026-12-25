Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS

Slice 22 is proved in Lean with no open hypothesis: the encoding charge, the per-attempt admission bound, `Row4ex`, `L4Ratio` and `Row5inE`, all for `outerFilter`. No error found in the paper proof. No slack requested; every row improves on or meets the old table.

## Check
- Command, from `research/akita-completeness/`: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/L4Attempt.lean` (wrapped by `l4attempt/check.sh`, which rebuilds the file first).
- Exit code 0, wall time 177 s, Lean 4.36.0, warnings as errors.
- All 16 `#print axioms` lines show `[propext, Classical.choice, Quot.sound]`.
- No `sorry`, `axiom`, `native_decide`, `ofReduceBool` or `set_option` outside the `#print axioms` lines (count 0 in the log).
- Log: `offset/lean-plan/check-l4attempt.log`, with sha256 of `L4Attempt.lean` and of the sources it copies.

## Numbers proved against the old table
Thresholds used: e4 = 49117995/2 = 24,558,997.5, cap_L4 = 776026197, e5 ≥ 45049062.5 (I proved `mu5 + 572607 ≤ 45049062.5`).

| Quantity | Paper / old table | Proved for `outerFilter` |
|---|---|---|
| ε(E*_4) | 0.000157056 | ≤ 0.000157056 (unchanged) |
| a_4 = g_8(1 − 31·e4/cap) | 0.018801711 | ≥ 0.01893914, with g_8 = 1 − 2^-79 |
| p_4, one attempt admitted | ≥ 0.018644655 | ≥ 0.018782 |
| T_4ex (`Row4ex`) | 6.8·10^-34; table 10^-12 | ≤ 2·10^-34; also at 10^-12 |
| r̄_4 (`L4Ratio`) | 1.397642700 | 1.0083621 |
| T_5in energy (`Row5inE`) | table 0.001466622266 | ≤ 0.0010581299; also at 0.001466622266 |

- **r̄_4 has a simpler form than the slice-19 report predicted.** Under the exact filter "the pool gives 8 masks" is the event G_4, so the `+ 2^-79` term drops and r̄_4 = a_4/(a_4 − ε) ≈ 1.00836201.
- **`Row5inE` lands at 0.0010581299, not slice 19's floating-point 0.00105777.** It is 1.0083621 × 0.001049355, using Terminal's decimal tail `tail_5_le`.
- **The old table value 0.001466622266 is now reached**, which Terminal's slice could not do with the paper's r̄_4.

## Theorems Lean accepted (namespace `AkitaOffset.C1`)
**1. Encoding charge**
- `outerFacts : Facts outerMasks`: the outer set lies in the shell, is closed under negation, has mass ≥ 12/25, and second moment (31/128)·Id.
  - `facts_of_outer` is the same for any `I` with `c ∈ I ↔ Shell31 c ∧ Outer c`, `accFloor ≤ #I` and `Isotropic I`.
  - Negation closure is `outer_neg`, from `AkitaFilter.level_invariant` at `act 1 d = −·`.
- `PoolUpperOuter` is Encoding's `PoolUpper` with `Outer` for `Inner`.
- `poolUpperOuter (W n) : PoolUpperOuter outerFilter outerMasks W n`, from the exact product identity `poolMasks_exact`.
- `encoding_charge_outer`: Encoding's `encoding_charge` with `Outer` for `Inner`, for any `Facts I` and `PoolUpperOuter F I 8 172`.
- `encoding_charge_exact (bl s) (hs : Legal4 s)`: `uPr (At 4) (∃ m, poolMasks outerFilter 8 a.1 = some m ∧ ¬ InRange (-2080) 2015 (z4 + o)) ≤ eps (E4 bl s)`. The `∀ r, Outer (m r)` clause is dropped because `poolMasks_mem` implies it.
- `encoding_charge_exact_star`: the same is ≤ 0.000157056 when `E4 bl s ≤ 49117995/2`.

**Does the Encoding proof use the strict threshold? No.** `build.sh` copies `encoding/p42_charge.lean` lines 41–45 and 99–126 through `sed` with only the names replaced, and Lean accepts the copy. `Inner` occurs in `Encoding.lean` only in the `PoolUpper` definition and in the event statements; the proof reads `Facts I` and the pool law only.

**2. Admission probability**
- `pool_cap_prob`: Markov with isotropy at any level, for any W, P, cap and cells. It is Terminal's `admT_prob` argument made generic: `g(1 − 31x/cap) ≤ Pr[pool gives m ∈ I^W and ‖foldZ m c‖² ≤ cap]`.
- `cap4_prob`: `(1 − 1/2^79)(1 − 31x/776026197) ≤ uPr (At 4) (pool ∧ cap)` when `E4 bl s ≤ x`. It does not need `Legal4`.
- `adm4_prob`: `(1 − 1/2^79)(1 − 31·e4/776026197) − eps e4 ≤ uPr (At 4) (adm4 outerFilter bl s)` for legal `S_4` with `E4 ≤ e4`.
- `a4_star`, `adm4_prob_star`: a_4 ≥ 0.01893914 and admission ≥ 0.018782 at e4 = 49117995/2.

**3. Exhaustion row**
- `Row4exExact e4 τ` is `Row4ex` with the binder `(F : Filter)` removed and `outerFilter` for `F`.
- `row4exExact (he : e4 ≤ 49117995/2) : Row4exExact e4 (2/10^34)`, via `uPr_exhaust` and (1 − 0.018782)^4096.
- `row4exExact_table : Row4exExact (49117995/2) 0.000000000001`.

**4. Ratio and L5 entry energy**
- `L4RatioExact e4 r4` is exactly the form in the slice-19 report.
- `l4RatioExact (he : e4 ≤ 49117995/2) : L4RatioExact e4 1.0083621`.
- `Row5inEExact e4 e5 τ` is `Row5inE` with `outerFilter`.
- `row5inEExact_of (hF : FieldLaw64) (hR : L4RatioExact e4 r4) …`: Terminal's `row5inE` proof with `outerFilter` for `F`, giving `r4 · exp(−572607²/(2(22595696813 + 6830·572607/3)))`.
- `fieldLaw64 : FieldLaw64`: discharges Terminal's field-digit hypothesis from `FieldDigits.sum_fZ_64`, `sum_fZ_sq_64`, `fZ_le_64`. This was not in the kickoff; it also removes that hypothesis from Terminal's `rowTin`.
- `row5inEExact (he4 : e4 ≤ 49117995/2) (he5 : 45049062.5 ≤ e5) : Row5inEExact e4 e5 0.0010581299`.
- `row5inEExact_table : Row5inEExact (49117995/2) 45049062.5 0.001466622266`.

## What the slice still needs
Nothing inside the slice. For assembly:
- `Model.lean`'s `Row4ex` and `Row5inE` still quantify over every `F : Filter`. My rows are the `…Exact` predicates, which match the edit slice 19 lists for `Model.lean` item 4.
- `Row5inS` and `Row5ex` are the L5-range worker's. They can consume `l4RatioExact` (r4 = 1.0083621) and `cap4_prob`.

## Lean pitfall
Statements over the closed set `outerMasks` hit "maximum recursion depth" in two ways:
- any hypothesis binder of type `c ∈ outerMasks` (or `c ∈ AkitaFilter.outerSet 128`), even with a `sorry` body;
- unifying `12 * #(Enc.shell ?d 31)` against the 128 instance.

I avoided both by proving everything for an abstract `I` with `hI : ∀ c, c ∈ I ↔ Shell31 c ∧ Outer c` and instantiating once at the end with `mem_outerMasks`.

## Housekeeping
- `L4Attempt.lean` is 11,822 lines, about 420 new. `l4attempt/build.sh` restates by script, with identical text and anchor checks:
  - the body of `MaskLawExact.lean`;
  - `Encoding.lean`'s generic part (PackedConv, TopRows, `Enc`);
  - the `L4Entry.lean` lemmas Encoding extracts, and `encoding/p40`–`p43`;
  - `FieldDigits.lean` from `namespace FieldDigits` to `fZ_le_64`.
- Rerun `build.sh` if any of those change.
- Nothing outside my slice was edited. No commit, no agents, no network. The dev scratch folder was removed.

Files are in `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/`:
- `L4Attempt.lean`
- `check-l4attempt.log`
- `l4attempt/` (`build.sh`, `check.sh`, `devcheck.sh`, `part0_header.lean`, `part1_charge.lean`, `part2_attempt.lean`, `part9_axioms.lean`)
