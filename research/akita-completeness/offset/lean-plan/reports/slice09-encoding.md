Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS (slice 9, encoding charge) — the paper's statement is proved against Model.lean's definitions, conditional on two named hypotheses that belong to slices 3 and 17 (inner-set facts, pool product law). No error found in the paper proof; `budget.encoding_bound(True)` reproduces exactly.

**Check**
- Command (from `research/akita-completeness/`): `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/Encoding.lean`
- Exit code 0, wall 77 s, warnings-as-errors, Lean 4.36.0.
- No `sorry`, `axiom`, `native_decide`, `ofReduceBool` or `set_option` in the file (grep count 0).
- Axioms printed for all 14 theorems below: `[propext, Classical.choice, Quot.sound]` only.
- sha256 of `Encoding.lean`: d99e5ba41dfb5ab5da0ab6c22e556037316586ce343f3a44f1ff5b5eb5963c57.

**Accepted theorems** (`#print axioms` run on each)
- `AkitaOffset.C1.encoding_charge`: for `Facts I`, `PoolUpper F I 8 172`, any `bl : BinLay` and `s : St 4` with `Legal4 s`: `uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧ ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤ eps (E4 bl s)`. This is orbit.md "Encoding charge" / completeness.md 7.6: Pr[G_4 and range failure] ≤ ε(E(S_4)).
- `C1.encoding_charge_le`: the same with `E4 bl s ≤ e4` giving `≤ eps e4`.
- `C1.encoding_charge_star`: with `E4 bl s ≤ 49117995/2` the probability is `≤ 0.000157056`.
- `Enc.eps_mono`: `E ≤ E' → eps E ≤ eps E'` (monotone in the energy threshold).
- `Enc.eps_star`: `eps (49117995/2) ≤ 0.000157056`.
- `Enc.eps_le_cap`: `eps E ≤ 0.000591441` for every `E` (the 256·H ceiling).
- `C1.not_adm4_le`: `uPr (At 4) (¬ adm4 F bl s ·) ≤ uPr(no eight inner masks) + uPr(eight inner masks and ¬ normSq (z4 bl s m) ≤ 776026197) + eps (E4 bl s)`. This is the per-attempt split `Row4ex` needs.
- `C1.facts_of_isotropic`: builds `Facts I` from `I ⊆ shell 128 31`, closure under negation, `12·#shell ≤ 25·#I`, and cross/diag moments in the integer form `Terminal.lean`'s `Isotropic` uses.
- `C1.cells_dominated`: seven shifted packed cells with logical digits in [−16, 16] are dominated by the vertex for every convex function (the convexity and signed-permutation step).
- `Enc.sum_vertex`: the seven-row hinge sum at the vertex equals the 986-bit `FsumVal` exactly (7-fold convolution, `decide +kernel`, packed technique from PackedConv.lean).
- `Enc.coord_first`, `Enc.coord_second`, `Enc.chord_min`, `Enc.charge_total`: the first ceiling `Hc/128` per coordinate, the Chernoff ceiling `Cc(1+Mc·e)^217/128`, the chord `min(Hc, Cc(1+Mc e)^217) ≤ Cc + (Hc−Cc)e/361267`, and the sum over 256·128 coordinates.

**Numbers proved vs paper**
- `eps E := min (256*Hc) (256*Cc + (Hc − Cc)*E/361267)`, the paper's form with b = 361267.
- Constants are the script's values rounded up at 10^-30: `Hc = 2310314239391115540403908/10^30`, `Cc = 74939069741553/10^30`, `Mc = 323584740045928169205139/10^30`.
- Proved `eps(24558997.5) ≤ 0.000157056`; the script gives 0.000157055589. No slack requested.
- Threshold used: `E*_4 = 49117995/2`. Other inputs: α = 12/25, Chernoff r = 5119/5000, interval [−2080, 2015], offsets `val − 32 ∈ [−32, 31]`.

**What the slice still needs (the two hypotheses)**
1. `Enc.Facts I` (fields `sub`, `neg`, `mass`, `second`), to be instantiated at I = {c | Shell31 c ∧ Inner c}.
   - `mass` is Filter.lean's `alpha`; `second` follows from its cross/diag via `facts_of_isotropic`.
   - Still to supply at assembly: that Filter's `innerSet 128` equals that I on Model's `evalOdd`, and closure under negation (‖evalOdd (−c) k‖ = ‖evalOdd c k‖, not proved here).
   - `Enc.shell`/`IsShell` are restated with Filter's text.
2. `C1.PoolUpper F I W n`: `#I^W · uPr[pool gives W masks, all Inner, Q m] ≤ #{m ∈ I^W | Q m}` for every `Q`.
   - This is Annulus.lean's `poolMasks_inner_le` combined with `card_innC_tuples`, which hold under Annulus's own hypothesis `MaskBij` (mask31 bijective from in-range candidates onto weight-31 masks). I did not prove `MaskBij`.
3. For `Row4ex e4 τ` itself: `not_adm4_le` gives the per-attempt bound. The remaining links are the bounds on the first two terms (pool/G failure and cap failure, other slices) and the product over the 4096 independent attempts.

**Choices to flag**
- The kickoff mentions `riceBits`; in Model.lean that appears only in the terminal test. At L4 the encoding test is the `InRange (-2080) 2015` conjunct of `adm4`, so the theorem is stated on that.
- The charged event requires all eight masks in `Inner` (the paper's G_4), not merely accepted by the filter.
- `Enc.Facts.second` is taken as an inequality (≤ (31/128)·Id), which is weaker than the equality the paper has.
- Blocks restated verbatim by `encoding/build.sh` because the checker is single-file: PackedConv.lean lines 18–155, TopRows.lean lines 27–222, Model.lean definitions, and lemmas from Terminal.lean and L4Entry.lean. L4Entry.lean's own check log currently shows exit 1; the lemmas I copied from it are re-checked inside Encoding.lean.
- `Encoding.lean` is generated: edit the parts in `encoding/` and rerun `bash build.sh`.

**Files** (all under `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/`)
- `Encoding.lean` (3154 lines)
- `check-encoding.log`
- `encoding/` — `build.sh`, `check.sh`, `extract.py`, `charge.py`, parts `p00_header.lean` … `p90_axioms.lean`

Nothing else was edited; no commit, no push, no agents.
