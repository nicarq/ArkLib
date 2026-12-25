Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PARTIAL

Both terminal rows are accepted by Lean at the table value, but each rests on one named hypothesis from a slice still running (field digit law from slice 11, mask sampling law from slice 3). `Row5inE` does not follow by the same method and its exact table value is not reached.

No error found in the paper proof.

**Check**
- Command, from `research/akita-completeness/`: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/Terminal.lean`
- Exit code 0, wall time 29 s, Lean 4.36.0, warnings as errors.
- `#print axioms` for all 13 theorems listed below shows only `[propext, Classical.choice, Quot.sound]`.
- A scan of `Terminal.lean` finds no `sorry`, `axiom`, `native_decide` or `ofReduceBool`.
- Another worker's check (`Pi3Rows.lean`) was running at the same time as mine.

**Hypotheses the rows depend on** (all in namespace `AkitaOffset.C1`)
- `FieldLaw64` (slice 11), for `f64 v = Σ_{d<6} digit 64 6 (fieldRep 64 6 v) d ^ 2` over `Zq`, q = 4294967197:
  - `∑ v, f64 v = 7340099066751`
  - `∑ v, f64 v ^ 2 = 14550724254099567`
  - `∀ v, f64 v ≤ 5124`
- `MaskLaw 5 151 g5` (slice 3), with `g5 = (1 − 1/2^79)·(1 − 91/100000)^5`. It says there is a finset `I` with:
  - `c ∈ I ↔ Shell31 c ∧ Inner c`, and `I` nonempty;
  - `Isotropic I`: `Σ c_i = 0`, `Σ c_i c_j = 0` for i ≠ j, `128·Σ c_i² = 31·#I`;
  - for every `F : Filter` and every event `A` on 5 masks: `g · #{m ∈ I^5 | A m} ≤ #I^5 · uPr (Fin 151 → Fin (2^130)) (∃ m, poolMasks F 5 a = some m ∧ m ∈ I^5 ∧ A m)`.
- `L4Ratio e4 r4` (completeness-v2 7.3; slices 3 and 9), used only for `Row5inE`: for every `F`, `bl`, legal `S_4` with `E4 ≤ e4`, `uPr (At 4) (pool gives 8 masks ∧ ‖z_4‖² ≤ 776026197) ≤ r4 · uPr (At 4) (adm4 F bl s)`.

**Accepted theorems**
- `rowTin_table (hF : FieldLaw64) (e5 θ5) : RowTin e5 θ5 36098785 0.000000000001` — the exact Model predicate for T_Tin at the table value.
- `rowTin (hF) (e5 θ5) (hx : 36098785 ≤ xT) : RowTin e5 θ5 xT (9/10^18)` — the sharper bound, for every xT at or above the threshold.
- `rowTex_table (hL : MaskLaw 5 151 g5) : RowTex 36098785 0.000000000001` — the exact Model predicate for T_Tex at the table value.
- `rowTex (hL) (hx : xT ≤ 36098785) : RowTex xT (3.9/10^26)` — the sharper bound, for every xT at or below the threshold.
- `row5inE (hF) (hR : L4Ratio e4 r4) (hr0 : 0 ≤ r4) (he5 : mu5 + 572607 ≤ e5) : Row5inE e4 e5 (r4 · exp(−572607² / (2·(22595696813 + 6830·572607/3))))` — T_5in energy in ratio form.
- `row5inE_dec` — the same with the tail in decimals: `Row5inE e4 e5 (r4 · 0.001049355)`.
- `entryT` — for every `z_5` with `‖z_5‖² ≤ 1603011704`, over uniform field cells and response offsets, `Pr[E(S_T) > 36098785] ≤ 2.189/10^21`.
- `entry5` — for every `z_4` with `‖z_4‖² ≤ 776026197` and `e5 ≥ mu5 + 572607`, `Pr[E(S_5) > e5]` is at most the Bernstein tail above.
- `stage_tail` — the generic entry tail: exact mean and variance of the digit energy of `mkWit (z + o) Φ`, fed into `bernstein_two_blocks`.
- `admT_of_cap` — Lemma 7.8, deterministic: for legal `S_T`, the pool giving masks and the cap `≤ 1135350370` imply (T1) and (T2). Shown via |z| ≤ 9920 and Rice payload ≤ 147456 + 33694 bits.
- `iso_normSq` — the Markov identity: `Σ_{m ∈ I^W} ‖foldZ m c‖² = #I^W · 31 · Σ ‖pack‖²`.
- `admT_prob` — one terminal attempt is admitted with probability `≥ g·(1 − 31·x/1135350370)` when `ET s ≤ x`.
- `uPr_firstSome_ratio` — Lemma 5.3′ in ratio form, on uniform attempts and `firstSome`, for any attempt count.

**Where the proofs differ from the paper**
- **T_Tin uses a union bound over the 4,096 attempts**, not the ratio form of Lemma 5.3′. It therefore holds for every legal `S_5` and uses neither `E*_5`, `θ_5` nor any filter hypothesis. The cost is 9·10⁻¹⁸ against the paper's 1.2·10⁻¹⁸, both far below the table's 10⁻¹².
- **T_Tex matches the paper's number**, 3.9·10⁻²⁶. The one-attempt admission probability is ≥ 0.01428, and the bound is (1 − 0.01428)^4096.

**Row5inE: does it follow?**
- **Not by the same method.** A union bound gives 4096 × 0.00105 > 1, so the ratio form with `L4Ratio` is needed; that is what `row5inE` proves.
- **The table value 0.001466622266 is not reached.** With the paper's r̄_4 = 1.3976427, `row5inE_dec` gives 0.0014666234, about 1.1·10⁻⁹ over. I estimated outside Lean that even the exact exponential at V_5 = 22595696813, M_5 = 6830 lands about 5·10⁻¹² over. The table entry needs exact r̄_4 and exact V_5 and M_5, or the table should be rounded up (0.0014667 would do).
- `Row5inS` was not attempted.

**Exact rationals used**
- xT = 36098785; m* ≤ 34698785; V_T ≤ 17413516453; M = 6830; deviation 1400000.
- mu5 = 256·224·(1367/4) + 776026197·(2/4096) + 64·224·(7340099066751/4294967197) ≈ 44476455.4657.
- `e5` may be any value ≥ mu5 + 572607 ≈ 45049062.4657. The paper prints E*_5 = 45,049,062.5, which satisfies this; I did not add a corollary at that literal.
- V_5 ≤ 22595696813; caps L4 776026197, L5 1603011704, T 1135350370.
- `e4` and `θ5` are free in every theorem.

**What the slice still needs**
- Slice 11 must prove `FieldLaw64` with exactly those three numbers.
- Slice 3 (`Filter.lean`) must give `MaskLaw 5 151 g5` on the Model objects: `poolMasks`/`mask31` yield the first 5 accepted masks, uniform on `I` given all are inner, inner fraction ≥ 1 − 0.00091, pool success ≥ 1 − 2⁻⁷⁹, and `I` isotropic.
- Slices 3 and 9 must give `L4Ratio e4 r4` with an explicit r4 for `Row5inE`.

**Restated blocks**
`Terminal.lean` is assembled by `terminal/build.sh`, which copies by `sed` with identical text:
- `Model.lean` lines 13–2088
- `Chain.lean` lines 318–526
- `OffsetDigits.lean` lines 28–187
- `Bernstein.lean` lines 17–227 and 318–713

Rerun `build.sh` if any of those change. No file outside my slice was edited.

**Lean pitfall for other slices**
A term whose type is `0 < (unif (At 4)).Pr …` or `0 < (unif (At 4)).E …` on the concrete attempt types fails with "maximum recursion depth", while `≤` statements and `uPr` statements are fine. I worked around it by proving the ratio lemma over abstract types and instantiating only `uPr`/`≤` statements.

Files are in `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/`:
- `Terminal.lean`
- `check-terminal.log`
- `terminal/` (`build.sh`, `devcheck.sh`, `inputs.py`, `part0_header.lean` … `part6_row5.lean`, `part9_axioms.lean`, and `dev/` scratch)
