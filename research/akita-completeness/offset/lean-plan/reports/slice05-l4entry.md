Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PARTIAL

Slice 5 (L4 entry, Lemma 5.4). `C1.Row4in e4 0.089525291961` is proved in Lean from two explicit inputs, but one of them (the Step 4 coupling plus the Step 5 moment facts for the model's `z_3`) is still a hypothesis, so the row is not closed unconditionally.

No error found in the paper proof of Lemma 5.4. Two things you should know first:

- **Paper-rounded inputs do not reach the 12-digit table value.** With the rounded inputs (W* ≤ 54.407603, E z_2² ≤ 105,744.44, Σd_k² ≤ 1,224,329.3, V_LF ≤ 2,838,639,496, M ≤ 2051, tail_LF ≤ 0.001908489) the sum is about 0.08952529255, which is above 0.089525291961. The exact slack is only about 9.3e-13.
- **`Bernstein.lean`'s `tail_LF_le` (0.001908489) is too coarse for this row.** I proved my own tail bound, 0.001908488989709, with V ≤ 2,838,639,495.5124 and M ≤ 2,050.99998066.
- Wording only: Step 5c says T_e and T_e' are "independent unless…"; it should say "uncorrelated". The argument stands.

**Check**
- Command, from `research/akita-completeness/`: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/L4Entry.lean` (wrapped by `offset/lean-plan/l4entry/check.sh`).
- Exit code 0, wall time 19 s, log in `offset/lean-plan/check-l4entry.log`.
- No `sorry`, `axiom`, `native_decide` or `ofReduceBool`.
- `#print axioms` for all 20 theorems listed below prints only `[propext, Classical.choice, Quot.sound]`.

**Accepted theorems**

Abstract probability (`Chain.FinProb`):
- `E_quadForm`: the mean of ξᵀGξ is s·tr G.
- `E_quadForm_sq`: Step 5b, E(ξᵀGξ − s·tr G)² ≤ 2s²·ΣG_jk² for symmetric G, centred entries, fourth moment ≤ 3s².
- `E_cross`: the cross term Σ ξ_j a_j has mean 0.
- `E_cross_sq`: Step 5c, E(Σ ξ_j a_j)² ≤ n·s·E Σ a_j² under the dependency-neighbourhood hypothesis.
- `normX_mean`, `normX_sq`: Step 5e, the centred part X of ‖z_3‖²_w has mean 0 and ‖X‖_2 ≤ √(2s²κ) + √(4·n·s·Kop·EQ).

Digits (`AkitaOffset.L4`):
- `lowSq_mean`: the low base-32 digit squared has mean 171/2 under a uniform offset.
- `lowSq_var`: its variance is 23529/4.
- `topSq_mean_le`: the top digit squared has mean ≤ x²/1024 + 1/4.
- `topSq_var_le`: its variance is ≤ (|x|/32 + 1/2)².

Core (`AkitaOffset.L4`):
- `entry_abstract`: Steps 2, 3 and 6 for any law of the history (Bernstein for the fresh part, Cantelli for the top digits and for X, Markov for Qr).
- `tail_F_le`: the Bernstein tail is ≤ 0.001908488989709.
- `parts_sum`: the four tail terms sum to ≤ 0.089525291961 − 42240·99/2^32.
- `field_units`: turns the slice-11 digit-law numbers into the mean, range and variance inputs of the Bernstein step. Together with `lowSq_var` this discharges the Bernstein hypotheses for the L4 entry energy.
- `entry_C1`: `entry_abstract` at the C1 constants, giving ≤ 0.089525291961 − 42240·99/2^32.
- `lemma54_coupled`: Lemma 5.4 under the coupled product law, with the Step 5 linear-algebra facts as hypotheses.

Model (`AkitaOffset.C1`, with the `Model.lean` definitions copied verbatim by script):
- `pack_sq`: Σ pack(l)² = Σ_k wLog(k)·l_k², i.e. PᵀP = diag(w).
- `energy4_le`, `E4_le`: Step 1 on the model, E(S_4) ≤ U + H + Φ_4 + 43,008 for y_3 = z + (o − 16).
- `row4in_of_normLaw`: `Row4in e4 0.089525291961` for every e4 ≥ 3375362830429151595/137438950304, given the hypotheses below.

**Hypotheses of `row4in_of_normLaw`**
- Slice 11, with `f32 v` = sum of squares of the seven base-32 digits of `fieldRep 32 7 v`:
  - `(uniform Zq).E f32 = 2209760664406/4294967197`
  - `(uniform Zq).Var f32 ≤ 651091574514910429520658/18446743223306036809`
  - `∀ v, f32 v ≤ 1540`
- `∀ bl3 s, NormLaw (z3 bl3 s)`, where `z3` is the L3 fold as a function of the history (Ph 2 × At 2 × the L3 challenge). `NormLaw z` says there is a finite space H' with law μ' and fold z' such that:
  - for every f : (I3 → ℤ) → [0,1], E_uniform f(z) ≤ E_μ' f(z') + 42240·99/2^32 (Step 4);
  - Σ wL·z'² = 1210582240 + X + Qr, with Qr ≥ 0, E X = 0, E X² ≤ (7418961.029176903 + 25524876.707169098)², E Qr ≤ 39879985.9776081 (Step 5).

**What the slice still needs, and why**
- `NormLaw (z3 bl3 s)` on the model. `lemma54_coupled` already reduces its moment clauses to the facts below, none of which is proved for the model's `foldZ`/`mask31`/`cells lay3`:
  - Step 4: the coupling of the field digits of S_3 to exactly uniform digits. The coupled law has to live on a different space H', because Zq cells cannot carry exactly uniform digit vectors.
  - 5a (`hD`): the exact mean 31·392·(85/4)·4688 = 1,210,582,240.
  - 5b (`hG`): E‖G‖_F² ≤ 60,945,032,805.4761, from the mask law.
  - 5c (`hdep`, `hn` ≤ 5, `hop` with 38440): the dependency layout and the operator norm.
  - 5d (`hQ`): E Q ≤ 39,879,985.9776081. This needs W* ≤ 54.407602653973, E z_2² ≤ 105,744.4398224 and Σd_k² ≤ 1,224,329.299224; no slice in PLAN.md lists Σd_k².
  - The decomposition `hz` of ‖z_3‖²_w into quadratic form, cross term and Qr.
- The three slice-11 digit-law facts above.
- ε(E*_4) (slice 9) is not used by this row.

**Numbers proved against the paper**
- T_4in: 0.089525291961, the paper's value, not weakened.
- Threshold: e4 ≥ 3375362830429151595/137438950304 ≈ 24,558,997.452783337. It is the sum 171/2·114688 + 108·224·(2209760664406/4294967197) + 43008 + 114688/4 + 1210582240/1024 + 192871 + 37656 + 254883 + 567090.
- Deviations: δF = 192871, δt = 37656, sX = 254883, sQ = 567090.
- Intermediates: r1 = 11975517.181855652, r2 = 7418961.029176903, r3 = 25524876.707169098; Kop = 38440; n = 5; coupling cost 42240·99/2^32.

**Lean pitfall for other slices**
Any hypothesis or expected type of the form `e4 < ∑ i : Fin 512 × Fin 128, …` over the concrete 65,536-element index type makes the elaborator hit "maximum recursion depth" (wrapping it in a structure fails in the kernel too). I wrapped the three sums in `@[irreducible]` definitions (`lowE`, `topE`, `fldE`) with `_eq` lemmas; that fixes it.

**Files** (all under `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/`; no other file edited, no commit)
- `L4Entry.lean` (generated, 3700 lines)
- `check-l4entry.log`
- `l4entry/build.sh` (run as `./build.sh part10_model.lean part11_energy.lean part12_row.lean part9_end.lean`)
- `l4entry/check.sh`
- `l4entry/part0_header.lean` to `part12_row.lean`
- `l4entry/consts.py`, `slack.py`, `numbers.py`
