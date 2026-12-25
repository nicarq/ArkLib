
/-! # Rows `T_5ex` and `T_5in` (range state) for the exact filter

The definitions and theorems above this point are `MaskLawExact.lean`, restated by
`l5range/build.sh` with identical text. The rows below are the `Row5ex` and `Row5inS` predicates
of `Model.lean` with the binder `(F : Filter)` removed, `outerFilter` for `F`, and `Outer` for
`Inner` in `pi5`. -/

open Finset
open scoped Classical

noncomputable section

namespace AkitaOffset

namespace C1

open OffsetDigit Chain

/-- The marginal of a uniform pair on its first coordinate. -/
theorem uPr_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (Q : α → Prop) :
    uPr (α × β) (fun a => Q a.1) = uPr α Q := by
  rw [uPr_def, uPr_def]
  have h : (univ.filter fun a : α × β => Q a.1) = (univ.filter Q) ×ˢ (univ : Finset β) := by
    ext a
    simp
  rw [h, card_product, Fintype.card_prod, card_univ]
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  rw [mul_div_mul_right _ _ hβ]

/-- Markov's inequality for a conditional probability:
`θ · Pr_a[Pr_b[B a b] > θ] ≤ Pr_{a,b}[B a b]`. -/
theorem uPr_markov {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (B : α → β → Prop) (θ : ℝ) :
    θ * uPr α (fun a => θ < uPr β (B a)) ≤ uPr (α × β) (fun w => B w.1 w.2) := by
  rw [← unif_Pr, ← unif_Pr]
  unfold Chain.FinProb.Pr
  rw [unif_E_prod, mul_comm, ← Chain.FinProb.E_mul_const]
  refine Chain.FinProb.E_mono _ fun a => ?_
  have h1 := unif_Pr (B a)
  unfold Chain.FinProb.Pr at h1
  refine le_trans ?_ (le_of_eq h1.symm)
  split_ifs with h
  · rw [one_mul]
    exact h.le
  · rw [zero_mul]
    exact uPr_nonneg _

/-- The L5 range failure of the attempt `a` on the stage input `s`, on the event that the pool
gives seven masks of the accepted set. -/
def bad5 (s : St 5) (a : At 5) : Prop :=
  ∃ m, poolMasks outerFilter 7 a.1 = some m ∧ (∀ r, Outer (m r)) ∧
    ¬ InRange (-2080) 2015 (fun p k => z5 s m p k + ((a.2 p k).val - 32))

/-- `π_5(S_5)` for the exact filter: `pi5` of `Model.lean` with `outerFilter` and `Outer`. -/
def pi5Exact (s : St 5) : ℝ :=
  uPr (At 5) fun a => ∃ m, poolMasks outerFilter 7 a.1 = some m ∧ (∀ r, Outer (m r)) ∧
    ¬ InRange (-2080) 2015 (fun p k => z5 s m p k + ((a.2 p k).val - 32))

theorem pi5Exact_eq (s : St 5) : pi5Exact s = uPr (At 5) (bad5 s) := rfl

/-- `S_5 ∈ 𝒮_5` for the exact filter. -/
def In5Exact (e5 θ5 : ℝ) (s : St 5) : Prop := E5 s ≤ e5 ∧ pi5Exact s ≤ θ5

/-- Row `T_5ex` of `Model.lean` for the one filter of the edited protocol. -/
def Row5exExact (e5 θ5 τ : ℝ) : Prop :=
  ∀ s : St 5, Legal5 s → In5Exact e5 θ5 s →
    uPr (Fin 4096 → At 5) (fun a => ∀ k, ¬ adm5 outerFilter s (a k)) ≤ τ

/-- Row `T_5in`, range state, of `Model.lean` for the one filter of the edited protocol. -/
def Row5inSExact (e4 θ5 τ : ℝ) : Prop :=
  ∀ (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (Ph 4 × (Fin 4096 → At 4))
      (fun w => ∃ s5, firstSome 4096 (fun k => try4 outerFilter bl s w.1 (w.2 k)) = some s5 ∧
        θ5 < pi5Exact s5) ≤ τ

/-- Lemma 7.5 at L5 (the argument of `admT_prob_of` with seven masks): the pool gives seven
masks of `I` whose response passes the cap with probability at least `g (1 − 31 x / cap_L5)`. -/
theorem cap5_prob {g : ℝ} {I : Finset (Fin 128 → ℤ)} (hne : I.Nonempty)
    (hI : Isotropic I) (hlaw : PoolLaw outerFilter I 7 165 g) (hg : 0 ≤ g) (s : St 5)
    {x : ℝ} (hE : E5 s ≤ x) :
    g * (1 - 31 * x / 1603011704) ≤ uPr (Fin 165 → Fin (2 ^ 130)) (fun a =>
      ∃ m, poolMasks outerFilter 7 a = some m ∧ (m ∈ Fintype.piFinset fun _ : Fin 7 => I) ∧
        normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704) := by
  have hlaw' := hlaw (fun m => normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704)
  have hI0 : (0 : ℝ) < (#I : ℝ) ^ 7 := by
    have : (0 : ℝ) < #I := by exact_mod_cast card_pos.2 hne
    positivity
  have hsum := iso_normSq hI hne 7 128 (cells lay5 noBin s)
  have hEn : E5 s = ((∑ p : Fin 128, ∑ r : Fin 7, ∑ j,
      pack (cells lay5 noBin s (r.val * 128 + p.val)) j
        * pack (cells lay5 noBin s (r.val * 128 + p.val)) j : ℤ) : ℝ) :=
    energy_rows 7 128 (cells lay5 noBin s)
  set En : ℤ := ∑ p : Fin 128, ∑ r : Fin 7, ∑ j,
      pack (cells lay5 noBin s (r.val * 128 + p.val)) j
        * pack (cells lay5 noBin s (r.val * 128 + p.val)) j with hEnd
  set Pi7 := Fintype.piFinset fun _ : Fin 7 => I with hPi7
  have hcardPi7 : (#Pi7 : ℝ) = (#I : ℝ) ^ 7 := by
    rw [hPi7, Fintype.card_piFinset]
    simp
  have hbad : (1603011704 : ℤ) * #(Pi7.filter fun m =>
      ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704)
      ≤ (#I : ℤ) ^ 7 * (31 * En) := by
    rw [← hsum]
    calc (1603011704 : ℤ) * #(Pi7.filter fun m =>
          ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704)
        = ∑ m ∈ Pi7.filter (fun m =>
            ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704), 1603011704 := by
          rw [sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ m ∈ Pi7.filter (fun m =>
            ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704),
            normSq (foldZ (P := 128) m (cells lay5 noBin s)) :=
          sum_le_sum fun m hm => (not_le.1 (mem_filter.1 hm).2).le
      _ ≤ ∑ m ∈ Pi7, normSq (foldZ (P := 128) m (cells lay5 noBin s)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => by
            unfold normSq
            exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsplit : (#(Pi7.filter fun m =>
      normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704) : ℝ)
      + #(Pi7.filter fun m => ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704)
      = (#I : ℝ) ^ 7 := by
    rw [← hcardPi7]
    exact_mod_cast Finset.card_filter_add_card_filter_not _
  have hbad' : (1603011704 : ℝ) * #(Pi7.filter fun m =>
      ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704)
      ≤ (#I : ℝ) ^ 7 * (31 * x) := by
    have h1 : ((1603011704 : ℤ) * #(Pi7.filter fun m =>
        ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704) : ℝ)
        ≤ (((#I : ℤ) ^ 7 * (31 * En) : ℤ) : ℝ) := by exact_mod_cast hbad
    push_cast at h1
    have h2 : (#I : ℝ) ^ 7 * (31 * (En : ℝ)) ≤ (#I : ℝ) ^ 7 * (31 * x) :=
      mul_le_mul_of_nonneg_left (by rw [← hEn]; linarith) hI0.le
    linarith
  have hgood : (#I : ℝ) ^ 7 * (1 - 31 * x / 1603011704)
      ≤ #(Pi7.filter fun m => normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704) := by
    have e : (#I : ℝ) ^ 7 * (1 - 31 * x / 1603011704)
        = (#I : ℝ) ^ 7 - (#I : ℝ) ^ 7 * (31 * x) / 1603011704 := by ring
    rw [e]
    have h3 : (#I : ℝ) ^ 7 * (31 * x) / 1603011704
        ≥ #(Pi7.filter fun m =>
          ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704) := by
      rw [ge_iff_le, le_div_iff₀ (by norm_num)]
      linarith
    linarith
  have h4 : (#I : ℝ) ^ 7 * (g * (1 - 31 * x / 1603011704))
      ≤ (#I : ℝ) ^ 7 * uPr (Fin 165 → Fin (2 ^ 130)) (fun a =>
        ∃ m, poolMasks outerFilter 7 a = some m ∧ m ∈ Pi7 ∧
          normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704) := by
    calc (#I : ℝ) ^ 7 * (g * (1 - 31 * x / 1603011704))
        = g * ((#I : ℝ) ^ 7 * (1 - 31 * x / 1603011704)) := by ring
      _ ≤ g * #(Pi7.filter fun m =>
            normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704) :=
          mul_le_mul_of_nonneg_left hgood hg
      _ ≤ _ := by
          convert hlaw'
  exact le_of_mul_le_mul_left h4 hI0

/-- One L5 attempt is admitted with probability at least `g (1 − 31 x / cap_L5) − π_5(S_5)`:
the pool and the cap by Lemma 7.5, minus the range failure on `G_5`. -/
theorem adm5_prob {g : ℝ} {I : Finset (Fin 128 → ℤ)} (hmem : ∀ c, c ∈ I ↔ Shell31 c ∧ Outer c)
    (hne : I.Nonempty) (hI : Isotropic I) (hlaw : PoolLaw outerFilter I 7 165 g) (hg : 0 ≤ g)
    (s : St 5) {x : ℝ} (hE : E5 s ≤ x) :
    g * (1 - 31 * x / 1603011704) - pi5Exact s ≤ uPr (At 5) (adm5 outerFilter s) := by
  have h1 := cap5_prob hne hI hlaw hg s hE
  have h2 := uPr_fst (α := Fin 165 → Fin (2 ^ 130)) (β := Fin 128 → Fin 128 → Fin 64)
    (fun a => ∃ m, poolMasks outerFilter 7 a = some m ∧
      (m ∈ Fintype.piFinset fun _ : Fin 7 => I) ∧
        normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704)
  have h3 : uPr ((Fin 165 → Fin (2 ^ 130)) × (Fin 128 → Fin 128 → Fin 64))
      (fun a => ∃ m, poolMasks outerFilter 7 a.1 = some m ∧
        (m ∈ Fintype.piFinset fun _ : Fin 7 => I) ∧
          normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1603011704)
      ≤ uPr (At 5) (adm5 outerFilter s) + uPr (At 5) (bad5 s) := by
    refine uPr_le_add_of_imp (α := At 5) fun a => ?_
    rintro ⟨m, hm, hmI, hcap⟩
    by_cases hr : InRange (-2080) 2015 (fun p k => z5 s m p k + ((a.2 p k).val - 32))
    · exact Or.inl ⟨m, hm, hcap, hr⟩
    · exact Or.inr ⟨m, hm, fun r => ((hmem _).1 (Fintype.mem_piFinset.1 hmI r)).2, hr⟩
  rw [pi5Exact_eq]
  linarith

/-- **Row `T_5ex` for the exact filter** (completeness-v2.md Section 7.5) with
`g_7 = 1 − 2^-79`: for every legal `S_5` with `E(S_5) ≤ e5` and `π_5(S_5) ≤ θ5`, all 4,096
attempts are rejected with probability at most `(1 − p)^4096`, for every
`p ≤ g_7 (1 − 31 e5 / cap_L5) − θ5`. No hypothesis. -/
theorem row5exExact {e5 θ5 p : ℝ}
    (hp : p ≤ (1 - 1 / 2 ^ 79) * (1 - 31 * e5 / 1603011704) - θ5) :
    Row5exExact e5 θ5 ((1 - p) ^ 4096) := by
  rintro s - ⟨hE, hpi⟩
  obtain ⟨I, hmem, hne, hI, hlaw⟩ := maskLawExact_L5
  have ha := adm5_prob hmem hne hI hlaw (by norm_num) s hE
  have h1 := uPr_le_one (adm5 outerFilter s)
  rw [uPr_exhaust]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 4096

/-- Row `T_5ex` for the exact filter at the table thresholds `E*_5 = 45,049,062.5` and
`θ_5 = 0.12611`: `p_5 ≥ 0.00270426` and the row value is `1.5239·10⁻⁵` (table, with the sandwich
filter: `0.000441711531`). -/
theorem row5exExact_table : Row5exExact (90098125 / 2) (12611 / 100000) (15239 / 10 ^ 9) := by
  intro s h1 h2
  refine (row5exExact (p := 135213 / 50000000) ?_ s h1 h2).trans ?_
  · have hg : (1 - 1 / 10 ^ 12 : ℝ) ≤ 1 - 1 / 2 ^ 79 := by norm_num
    have h3 : (1 - 1 / 10 ^ 12 : ℝ) * (1 - 31 * (90098125 / 2) / 1603011704)
        ≤ (1 - 1 / 2 ^ 79) * (1 - 31 * (90098125 / 2) / 1603011704) :=
      mul_le_mul_of_nonneg_right hg (by norm_num)
    refine le_trans ?_ (sub_le_sub_right h3 _)
    norm_num
  · have h1 : ((1 : ℝ) - 135213 / 50000000) ^ 16 ≤ 239399606157 / 250000000000 := by norm_num
    have h2 : (239399606157 / 250000000000 : ℝ) ^ 16 ≤ 249979716503 / 500000000000 := by
      norm_num
    have h3 : (249979716503 / 500000000000 : ℝ) ^ 16 ≤ 15239 / 10 ^ 9 := by norm_num
    have h0 : (0 : ℝ) ≤ (1 - 135213 / 50000000) ^ 16 := pow_nonneg (by norm_num) 16
    calc ((1 : ℝ) - 135213 / 50000000) ^ 4096
        = ((((1 : ℝ) - 135213 / 50000000) ^ 16) ^ 16) ^ 16 := by rw [← pow_mul, ← pow_mul]
      _ ≤ ((239399606157 / 250000000000 : ℝ) ^ 16) ^ 16 :=
          pow_le_pow_left₀ (pow_nonneg h0 16) (pow_le_pow_left₀ h0 h1 16) 16
      _ ≤ (249979716503 / 500000000000 : ℝ) ^ 16 :=
          pow_le_pow_left₀ (pow_nonneg (by norm_num) 16) h2 16
      _ ≤ 15239 / 10 ^ 9 := h3

/-- `L4Ratio` of `Terminal.lean` for the exact filter (slice 19 report): one L4 attempt passes
the pool and the cap with probability at most `r4` times the probability that it is admitted. -/
def L4RatioExact (e4 r4 : ℝ) : Prop :=
  ∀ (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (At 4) (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧
      normSq (z4 bl s m) ≤ 776026197)
      ≤ r4 * uPr (At 4) (adm4 outerFilter bl s)

/-- **Hypothesis (hr.md Lemma 4.3 for a fixed `z_4`).** For every `z_4` under the cap, over the
response offset `o^(4)`, the fresh field cells of `S_5` and one L5 attempt: the L4 range test
passes, the L5 pool gives seven accepted masks and the L5 range test fails, with probability at
most `μ`. hr.md Lemmas 4.1 and 4.2 bound the even and the odd positions of this event. -/
def RangeLink (μ : ℝ) : Prop :=
  ∀ z : Fin 256 → Fin 128 → ℤ, normSq z ≤ 776026197 →
    uPr (((Fin 256 → Fin 128 → Fin 64) × Ph 4) × At 5) (fun w =>
      InRange (-2080) 2015 (fun p k => z p k + ((w.1.1 p k).val - 32)) ∧
        bad5 (mkWit (fun p k => z p k + ((w.1.1 p k).val - 32)) w.1.2) w.2) ≤ μ

/-- **Row `T_5in`, range state, for the exact filter** (completeness-v2.md Section 7.4 with
Lemma 5.3′ and Markov's inequality on `π_5`): from the L4 ratio and the mean bound `μ` on the
range failure, the first admitted L4 attempt gives `π_5(S_5) > θ_5` with probability at most
`r̄_4 μ / θ_5`. -/
theorem row5inSExact {e4 r4 μ θ5 : ℝ} (hR : L4RatioExact e4 r4) (hr0 : 0 ≤ r4)
    (hμ : RangeLink μ) (hμ0 : 0 ≤ μ) (hθ : 0 < θ5) : Row5inSExact e4 θ5 (r4 * (μ / θ5)) := by
  intro bl s hs hE
  refine uPr_firstSome_ratio (adm4 outerFilter bl s)
    (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197)
    (fun φ a => try4 outerFilter bl s φ a) (fun s5 => θ5 < pi5Exact s5)
    (fun φ a s5 => try4_some_adm outerFilter bl s φ a s5)
    (fun φ a => try4_none_adm outerFilter bl s φ a)
    (fun a ⟨m, hm, hC, _⟩ => ⟨m, hm, hC⟩) 4096 hr0 (div_nonneg hμ0 hθ.le) ?_ (hR bl s hs hE)
  refine uPr_cond_le (P := Fin 172 → Fin (2 ^ 130)) (O := Fin 256 → Fin 128 → Fin 64)
    (Φ := Ph 4)
    (fun pool => ∃ m, poolMasks outerFilter 8 pool = some m ∧ normSq (z4 bl s m) ≤ 776026197)
    (fun pool u => ∃ s5, try4 outerFilter bl s u.2 (pool, u.1) = some s5 ∧ θ5 < pi5Exact s5) ?_
  rintro pool ⟨m, hm, hC⟩
  have hmk := uPr_markov (α := (Fin 256 → Fin 128 → Fin 64) × Ph 4) (β := At 5)
    (fun u a5 => InRange (-2080) 2015 (fun p k => z4 bl s m p k + (((u.1 p k).val : ℤ) - 32)) ∧
      bad5 (mkWit (fun p k => z4 bl s m p k + (((u.1 p k).val : ℤ) - 32)) u.2) a5) θ5
  rw [le_div_iff₀ hθ, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (uPr_mono ?_) hθ.le) (hmk.trans (hμ (z4 bl s m) hC))
  rintro u ⟨s5, h, hpi⟩
  obtain ⟨m', hm', hC', rfl⟩ := bind_ite_some h
  obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
  exact lt_of_lt_of_le hpi (uPr_mono (A := bad5 _) fun a5 hb => ⟨hC'.2, hb⟩)

/-- Row `T_5in`, range state, at `θ_5 = 0.12611` with `r̄_4 = 1.0083621` and
`μ = 0.017913084 + 0.003845529` (hr.md Lemmas 4.1 and 4.2): at most `0.17398` (table, with the
sandwich filter: `0.229019266418`). -/
theorem row5inSExact_table {e4 : ℝ} (hR : L4RatioExact e4 (10083621 / 10 ^ 7))
    (hμ : RangeLink (17913084 / 10 ^ 9 + 3845529 / 10 ^ 9)) :
    Row5inSExact e4 (12611 / 100000) (17398 / 10 ^ 5) := fun bl s h1 h2 =>
  (row5inSExact hR (by norm_num) hμ (by norm_num) (by norm_num) bl s h1 h2).trans (by norm_num)

end C1

end AkitaOffset

end
