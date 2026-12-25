Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PARTIAL

Lean accepted the ideal-model assembly (twelve row bounds + per-search PoW bound ⇒ `AbortBoundIdeal C1Ideal`), with Lemma 4.1, Lemma 4.4 and the independence statement proved. Two things keep it from PASS: the derived-offset model M (`DerivedChainModel` with side digests) is not constructed, so `AbortBound` is only proved under a transfer hypothesis; and several layout facts are parameters rather than definitions (listed below). No error found in the paper proof.

**Check**
- Command, from `research/akita-completeness/`: `MATHLIB_PACKAGES=<ArkLib>/.lake/packages bash lean-check.sh offset/lean-plan/Model.lean`
- Exit code 0, wall time 13 s, 2,572 lines. No `sorry`, `axiom`, `native_decide` or `ofReduceBool`.
- All 11 `#print axioms` lines print exactly `[propext, Classical.choice, Quot.sound]`: `Spec.inclusion`, `Spec.cover`, `Spec.all_fail_le`, `Spec.abort_le`, `C1.overlap_392`, `C1.cover_rows`, `C1.chain_le`, `C1.powAny_le`, `C1.abortBoundIdeal_of_rows`, `abortBound_of_transfer`, `C1.abortBound_of_rows`.
- Log: `offset/lean-plan/check-model.log`.

**Files** (all under `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/`)
- `Model.lean` is generated; do not hand-edit it.
- Sources are `model/part0_header.lean` to `model/part4_rows.lean`, assembled by `model/build.sh`.
- Restated with identical text, because `lean-check.sh` checks single files: `Chain.lean` lines 16–316, `OffsetDigits.lean` lines 19–26, `Target.lean` lines 14–74. `build.sh` copies them with `sed`.

**Theorems Lean accepted** (namespace `AkitaOffset`)

Generic layer (`Spec`: seven retry stages, per-phase answers `Phase = Front × ((h : Fin 7) → W h)`):
- `Spec.inclusion : M.run x g N ω = none → M.Pow x g N ω ∨ ∀ n, M.chain x g (ω n) = .fail` — V2 Lemma 4.1.
- `Spec.cover : M.chain x g p = .fail → M.frontZF p.1 ∨ ∃ j : Fin 7, M.Fails x g p j` — Lemma 4.4, stage form.
- `Spec.all_fail_le : (∀ g, uPr M.Phase (chain = fail) ≤ Bv) → uPr (M.Pre × (Fin N → M.Phase)) (∀ n, chain fails) ≤ Bv ^ N` — independence, via `Chain.Pr_all_chains_fail_le`.
- `Spec.abort_le : hB → uPr M.Phase M.powAny ≤ e → uPr (M.Pre × (Fin N → M.Phase)) (run = none) ≤ Bv ^ N + N * e` — Corollary 4.3, via `Chain.transfer`.
- `Spec.lift_one`, `Spec.lift_two` — a bound on one or two stages' answers, for every front and every good stage input, bounds the phase event (freshness).
- `Spec.powAny_le`, `Spec.reach_inv`, `chainSpace_unif_Pr` (uniform law on the product equals `Chain.chainSpace` of uniform laws).

Concrete layer (`C1`):
- `C1.overlap_392` — L3, the overlap constant is 392 for all 128 shifts.
- `C1.sites_total` — 498 once-only sites.
- `C1.cover_rows (e4 e5 θ5 xT : ℝ) (p) : C1Spec.chain x g p = .fail → X0 x g p ∨ X1 x g p ∨ X2 x g p ∨ X3 x g p ∨ XE4 x g e4 p ∨ XX4 x g e4 p ∨ XE5E x g e4 e5 p ∨ XE5S x g e4 θ5 p ∨ XX5 x g e5 θ5 p ∨ XET x g e5 θ5 xT p ∨ XXT x g xT p ∨ frontZF p.1` — Lemma 4.4, twelve row events, for every threshold choice.
- `X0_le … XXT_le`, `Z_le` — each `Row…` bound gives the bound on its phase event.
- `C1.chain_le` — rows ⇒ `uPr C1Spec.Phase (chain = fail) ≤ B`.
- `C1.powAny_le : RowPow e → uPr C1Spec.Phase C1Spec.powAny ≤ 25075 * e`.
- `C1.abortBoundIdeal_of_rows (e4 e5 θ5 xT : ℝ) (h0 … hδ) (hp : RowPow (Real.exp (-128))) : AbortBoundIdeal C1Ideal`.
- `abortBound_of_transfer (M : DerivedChainModel) (hI : AbortBoundIdeal M.toFoldChainModel) (hT : ∀ x, uPr (derived abort) ≤ uPr (ideal abort) + epsSamp + epsColl) : AbortBound M`.
- `C1.abortBound_of_rows (M) (hM : M.toFoldChainModel = C1Ideal) (hT) (rows) (hp) : AbortBound M`.

**Row interfaces for the other slices** (namespace `AkitaOffset.C1`; `uPr α A` is `uniformPr` with the classical instance, and `uniformPr_eq_uPr` converts)

```lean
abbrev BinLay := Fin 192 × Fin 128 ≃ Fin (384 + 384) × Fin 32
def Row0 (ρ : ℝ) := ∀ (U : L0Unrank) (s : S0), uPr (At 0) (fun a => ¬ ok0 U s a) ≤ ρ
def Row1 (ρ : ℝ) := ∀ s : S1, uPr (At 1) (fun a => ¬ ok1 s a) ≤ ρ
def Row2 (ρ : ℝ) := ∀ s : S2, uPr (At 2) (fun a => ¬ ok2 s a) ≤ ρ
def Row3 (π : ℝ) := ∀ (bl : BinLay) (s : S2), uPr ((Ph 2 × At 2) × At 3) (X3loc bl s) ≤ π
  -- X3loc bl s w := ok2 s w.1.2 ∧ ¬ ok3 bl (mkWit (y2 s w.1.2) w.1.1) w.2
def Row4in (e4 τ : ℝ) := ∀ (bl3 bl4 : BinLay) (s : S2),
  uPr ((Ph 2 × At 2) × (Ph 3 × At 3)) (E4loc bl3 bl4 e4 s) ≤ τ
  -- E4loc := ok2 ∧ ok3 ∧ e4 < E4 bl4 (mkWit (y3 bl3 (mkWit (y2 s a2) c2) a3) c3)
def Row4ex (e4 τ : ℝ) := ∀ (F : Filter) (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
  uPr (Fin 4096 → At 4) (fun a => ∀ k, ¬ adm4 F bl s (a k)) ≤ τ
def Row5inE (e4 e5 τ : ℝ) := ∀ F bl (s : St 4), Legal4 s → E4 bl s ≤ e4 →
  uPr (Ph 4 × (Fin 4096 → At 4))
    (fun w => ∃ s5, firstSome 4096 (fun k => try4 F bl s w.1 (w.2 k)) = some s5 ∧ e5 < E5 s5) ≤ τ
def Row5inS (e4 θ5 τ : ℝ) := -- same, with  θ5 < pi5 F s5
def Row5ex (e5 θ5 τ : ℝ) := ∀ F (s : St 5), Legal5 s → In5 F e5 θ5 s →
  uPr (Fin 4096 → At 5) (fun a => ∀ k, ¬ adm5 F s (a k)) ≤ τ
def RowTin (e5 θ5 xT τ : ℝ) := ∀ F (s : St 5), Legal5 s → In5 F e5 θ5 s →
  uPr (Ph 5 × (Fin 4096 → At 5))
    (fun w => ∃ s6, firstSome 4096 (fun k => try5 F s w.1 (w.2 k)) = some s6 ∧ xT < ET s6) ≤ τ
def RowTex (xT τ : ℝ) := ∀ F (s : St 6), Legal6 s → ET s ≤ xT →
  uPr (Fin 4096 → At 6) (fun a => ∀ k, ¬ admT F s (a k)) ≤ τ
def RowDelta (δ : ℝ) := uPr Front frontZF ≤ δ
def RowPow (e : ℝ) := ∀ g, 1 ≤ g → g ≤ 57 → uPr (Search g) (fun a => ¬ searchOK g a) ≤ e
```

Supporting definitions the rows use:
- `Legal4 s := InRange (-528) 495 s.y`; `Legal5`, `Legal6 := InRange (-2080) 2015 s.y`.
- `E4 bl s := energy 2048 (cells lay4 bl s)`; `E5 s := energy 896 (cells lay5 noBin s)`; `ET s := energy 640 (cells lay5 noBin s)`.
- `adm4`, `adm5`, `admT` are Definition A without (A1): pool, cap, range (pool, T1, T2 at T).
- `pi5 F s := uPr (At 5) (∃ m, poolMasks F 7 a.1 = some m ∧ (∀ r, Inner (m r)) ∧ range failure)`; `In5 F e5 θ5 s := E5 s ≤ e5 ∧ pi5 F s ≤ θ5`.
- In the entry rows the `Ph h` component is the field cells of `S_{h+1}`, already uniform: the change of variables `offset ↦ image + offset` is done inside the lift by `shiftEquiv`.

**Numbers proved against the paper**
- Rows are taken at exactly the table values: 0.003279282600, 0.000000001500, 0.008561429385, 0.119194, 0.089525291961, 1e-12, 0.001466622266, 0.229019266418, 0.000441711531, 1e-12, 1e-12, 1e-12. Lean checks they sum to `B = 0.451487605665`. No slack was used.
- Searches per phase: 498 + (1 + 6·4,096) = 25,075; times 256 gives 6,419,200, so the PoW term is exactly `epsPow`.
- Caps 776,026,197 / 1,603,011,704 / 1,135,350,370, q = 2^32 − 99, the windows and the intervals are literals in the model.
- The thresholds E\*_4, E\*_5, θ_5, x_T are free parameters of the assembly, because the paper prints rounded values. The row slices must agree on one choice.

**Modelling choices** (each is a precise reading of an informal step)
- **PoW-free row events.** The paper's exhaustion and selection rows treat "admitted" without (A1), while Definition A and Lemma 5.3′ include the search. The rows here contain no search. Every failing search, read or not, is charged to Pow through `powAny`, which contains the paper's Pow, so the bound is unchanged.
- **Pre is empty** (M_0 = 0, K5). The 2^23 setup scalars in `Pre` are a placeholder that no statement reads.
- **Request-quantified maps.** `Request` carries the root witness and the maps the notes do not fix; the bound holds for every value. These are the L0 rank-to-support map (`L0Unrank`), the filter (any set between `Inner` = {ρ < 13 − 351·2^-48} and `Outer` = {ρ ≤ 13}), the two binary-cell layouts (bijections), `build1`/`build2` (how S_1 and S_2 are assembled, legal by type), and the images the Z_q offsets are added to.
- **Tensor-factor zero** is "one of the 94 EOR challenge elements is 0 in F_{q^4}" (22, 20, 18, 17, 17 at folds 2 to 5 and T), not the real factor formula.
- **Field pools** are drawn in `Front` and are non-causal for the image maps. This is a strengthening.

**What the slice still needs**
1. Model M: no `DerivedChainModel` instance with the side-digest and offset-stream oracles. The transfer hypothesis `hT` of `abortBound_of_transfer` is the interface for slice 13 (Lemma 1.1).
2. Layout facts not defined, only parameterised: the internal layout of S_1 and S_2, the L0 unrank map, the bit layout of the binary cells, the tensor-factor formula, the setup size.
3. `PᵀP = diag(w)` and `PPᵀ = diag(ω)` are not proved for `pack`; only the overlap constant 392 is.
4. Legality is stated as interval membership of the response part only.
5. The row predicates have not been tested numerically against the paper's scripts. If a row slice finds a `Row…` false as stated (for example a wrong convention in `z0`, `mask0`, `riceBits`'s zigzag, or the element order in `mkWit`), the fix is in `model/part3_c1.lean`. The covering and assembly proofs do not depend on those bodies.
