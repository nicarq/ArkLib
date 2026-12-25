/-! ## The row `T_5in`, energy, in the ratio form of Lemma 5.3′ -/

namespace AkitaOffset

namespace C1

open Chain

section Ratio

variable {α β : Type} [Fintype α] [Fintype β]

theorem unif_E_prod [Nonempty α] [Nonempty β] (X : α × β → ℝ) :
    (unif (α × β)).E X = (unif α).E fun a => (unif β).E fun b => X (a, b) := by
  rw [← Chain.FinProb.E_prod (unif α) (fun _ => unif β) X]
  unfold Chain.FinProb.E
  refine sum_congr rfl fun p _ => ?_
  simp only [Chain.FinProb.prod, unif, Fintype.card_prod, Nat.cast_mul]
  rw [one_div_mul_one_div]

theorem uPr_pos_of [Nonempty α] {A : α → Prop} {a : α} (h : A a) : 0 < uPr α A := by
  rw [uPr_def]
  refine div_pos ?_ (by exact_mod_cast Fintype.card_pos)
  exact_mod_cast card_pos.2 ⟨a, by simp [h]⟩

/-- On attempts `x`, if the first admitted attempt gives `s` with `B s`, the selector of
`Chain.sel` reads `1`. -/
theorem sel_firstSome {W σ : Type} (adm : W → Prop) (t : W → Option σ) (B : σ → Prop)
    (h1 : ∀ a s, t a = some s → adm a) (h2 : ∀ a, t a = none → ¬ adm a) :
    ∀ (K : ℕ) (x : Fin K → W) (s : σ), firstSome K (fun k => t (x k)) = some s → B s →
      Chain.sel adm (fun a => if ∃ s, t a = some s ∧ B s then (1 : ℝ) else 0) K x = 1
  | 0, _, _, h, _ => by simp [firstSome] at h
  | K + 1, x, s, h, hB => by
    unfold firstSome at h
    beta_reduce at h
    cases ht : t (x 0) with
    | some s' =>
      rw [ht] at h
      have hs : s' = s := Option.some.inj h
      have hex : ∃ s, t (x 0) = some s ∧ B s := ⟨s, hs ▸ ht, hB⟩
      simp only [Chain.sel, h1 _ _ ht, hex, ↓reduceIte]
    | none =>
      rw [ht] at h
      simp only [Chain.sel, h2 _ ht, ↓reduceIte]
      exact sel_firstSome adm t B h1 h2 K (Fin.tail x) s h hB

/-- A pool event `A0` and, for every pool in `A0`, a bound `c` on the probability of `Bad` over
the rest: `Pr[A0 and Bad] ≤ Pr[A0] · c`. -/
theorem uPr_cond_le {P O Φ : Type} [Fintype P] [Fintype O] [Fintype Φ] [Nonempty P] [Nonempty O]
    [Nonempty Φ] (A0 : P → Prop) (Bad : P → O × Φ → Prop) {c : ℝ}
    (h : ∀ p, A0 p → uPr (O × Φ) (Bad p) ≤ c) :
    uPr ((P × O) × Φ) (fun w => A0 w.1.1 ∧ Bad w.1.1 (w.1.2, w.2))
      ≤ uPr (P × O) (fun a => A0 a.1) * c := by
  have h0 : uPr ((P × O) × Φ) (fun w => A0 w.1.1 ∧ Bad w.1.1 (w.1.2, w.2))
      ≤ uPr (P × (O × Φ)) (fun u => A0 u.1 ∧ Bad u.1 u.2) :=
    uPr_comp_le (bal_equiv (Equiv.prodAssoc P O Φ))
      (A := fun u : P × (O × Φ) => A0 u.1 ∧ Bad u.1 u.2) (fun _ hw => hw) le_rfl
  refine h0.trans ?_
  rw [← unif_Pr, ← unif_Pr]
  unfold Chain.FinProb.Pr
  rw [← Chain.FinProb.E_mul_const, unif_E_prod, unif_E_prod]
  refine Chain.FinProb.E_mono _ fun p => ?_
  by_cases hA : A0 p
  · simp only [hA, true_and, ↓reduceIte, one_mul]
    rw [Chain.FinProb.E_const]
    have h1 := h p hA
    rw [← unif_Pr] at h1
    exact h1
  · simp only [hA, false_and, ↓reduceIte, zero_mul]
    rw [Chain.FinProb.E_const, Chain.FinProb.E_const]

/-- Lemma 5.3′ in ratio form on uniform attempts: `t φ a` is the next stage input of attempt `a`
on field cells `φ`, `adm` its admission, and `A' ⊇ adm`. If `Pr_1[A' and B] ≤ Pr_1[A'] · c`
and `Pr_1[A'] ≤ r · Pr_1[adm]`, the first admitted of `K` attempts has `B` with probability at
most `r · c`. -/
theorem uPr_firstSome_ratio {W Φ σ : Type} [Fintype W] [Fintype Φ] [Nonempty W] [Nonempty Φ]
    (adm A' : W → Prop) (t : Φ → W → Option σ) (B : σ → Prop)
    (h1 : ∀ φ a s, t φ a = some s → adm a) (h2 : ∀ φ a, t φ a = none → ¬ adm a)
    (hsub : ∀ a, adm a → A' a) (K : ℕ) {r c : ℝ} (hr0 : 0 ≤ r) (hc : 0 ≤ c)
    (hcond : uPr (W × Φ) (fun p => A' p.1 ∧ ∃ s, t p.2 p.1 = some s ∧ B s) ≤ uPr W A' * c)
    (hr : uPr W A' ≤ r * uPr W adm) :
    uPr (Φ × (Fin K → W)) (fun w => ∃ s, firstSome K (fun k => t w.1 (w.2 k)) = some s ∧ B s)
      ≤ r * c := by
  by_cases hex : ∃ a, adm a
  swap
  · refine (uPr_mono (B := fun _ => False) ?_).trans (uPr_false.le.trans (mul_nonneg hr0 hc))
    rintro w ⟨s, h, -⟩
    obtain ⟨k, hk⟩ := firstSome_some _ _ _ h
    exact hex ⟨_, h1 _ _ _ hk⟩
  obtain ⟨a0, ha0⟩ := hex
  have hp : 0 < (unif W).Pr adm := by
    rw [unif_Pr]
    exact uPr_pos_of ha0
  let f : W → Φ → ℝ := fun a φ => if ∃ s, t φ a = some s ∧ B s then 1 else 0
  have hf : ∀ a φ, 0 ≤ f a φ := fun a φ => by
    change (0 : ℝ) ≤ if _ then 1 else 0
    split_ifs <;> norm_num
  have hr' : (unif W).Pr A' ≤ r * (unif W).Pr adm := by
    rw [unif_Pr, unif_Pr]
    exact hr
  have hcond' : (unif W).E (fun a => if A' a then (unif Φ).E (f a) else 0)
      ≤ (unif W).Pr A' * c := by
    rw [unif_Pr]
    refine le_trans (le_of_eq ?_) hcond
    rw [← unif_Pr]
    unfold Chain.FinProb.Pr
    rw [unif_E_prod]
    refine congrArg _ (funext fun a => ?_)
    by_cases hA : A' a
    · simp only [hA, true_and, ↓reduceIte]
      rfl
    · simp only [hA, false_and, ↓reduceIte]
      exact ((unif Φ).E_const 0).symm
  have hmain := Chain.first_admitted_ratio_bound (unif Φ) (unif W) adm A' f K hp hsub hf hc
    hcond' hr'
  refine le_trans ?_ hmain
  rw [← chainSpace_unif_Pr K]
  unfold Chain.FinProb.Pr
  refine Chain.FinProb.E_mono _ fun w => ?_
  split_ifs with h
  · obtain ⟨s, h5, hB⟩ := h
    exact (sel_firstSome adm (t w.1) B (h1 w.1) (h2 w.1) K w.2 s h5 hB).ge
  · exact Chain.sel_nonneg _ _ (fun a => hf a w.1) K w.2

end Ratio

/-- **Hypothesis (completeness-v2.md Section 7.3; slices 3 and 9).** At L4, for every legal
`S_4` with `E(S_4) ≤ E*_4`, one attempt passes the pool and the cap with probability at most
`r4` times the probability that it is admitted: `Pr_1[A'_4] ≤ r̄_4 · p_4`. -/
def L4Ratio (e4 r4 : ℝ) : Prop :=
  ∀ (F : Filter) (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197)
      ≤ r4 * uPr (At 4) (adm4 F bl s)

theorem try4_some_adm (F : Filter) (bl : BinLay) (s : St 4) (c : Ph 4) (a : At 4) (s5 : St 5)
    (h : try4 F bl s c a = some s5) : adm4 F bl s a := by
  obtain ⟨m, hm, hC, -⟩ := bind_ite_some h
  exact ⟨m, hm, hC.1, hC.2⟩

theorem try4_none_adm (F : Filter) (bl : BinLay) (s : St 4) (c : Ph 4) (a : At 4)
    (h : try4 F bl s c a = none) : ¬ adm4 F bl s a := by
  rintro ⟨m, hm, hC1, hC2⟩
  unfold try4 at h
  rw [hm] at h
  have h' : (if normSq (z4 bl s m) ≤ 776026197 ∧
      InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32)) then
      some (mkWit (fun p k => z4 bl s m p k + ((a.2 p k).val - 32)) c) else none) = none := h
  exact ite_none h' ⟨hC1, hC2⟩

/-- **Row `T_5in`, energy** (completeness-v2.md Section 7.4 with Lemma 5.3′, ratio form): for
`e5 ≥ μ_5 + 572,607`, the row holds with `r̄_4` times the Bernstein tail of `entry5`. -/
theorem row5inE (hF : FieldLaw64) {e4 r4 : ℝ} (hR : L4Ratio e4 r4) (hr0 : 0 ≤ r4) {e5 : ℝ}
    (he5 : mu5 + 572607 ≤ e5) :
    Row5inE e4 e5
      (r4 * Real.exp (-((572607 : ℝ) ^ 2) / (2 * (22595696813 + 6830 * 572607 / 3)))) := by
  intro F bl s hs hE
  refine uPr_firstSome_ratio (adm4 F bl s)
    (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197)
    (fun φ a => try4 F bl s φ a) (fun s5 => e5 < E5 s5)
    (fun φ a s5 => try4_some_adm F bl s φ a s5) (fun φ a => try4_none_adm F bl s φ a)
    (fun a ⟨m, hm, hC, _⟩ => ⟨m, hm, hC⟩) 4096 hr0 (Real.exp_pos _).le ?_ (hR F bl s hs hE)
  refine uPr_cond_le (P := Fin 172 → Fin (2 ^ 130)) (O := Fin 256 → Fin 128 → Fin 64)
    (Φ := Ph 4)
    (fun pool => ∃ m, poolMasks F 8 pool = some m ∧ normSq (z4 bl s m) ≤ 776026197)
    (fun pool u => ∃ s5, try4 F bl s u.2 (pool, u.1) = some s5 ∧ e5 < E5 s5) ?_
  rintro pool ⟨m, hm, hC⟩
  refine uPr_comp_le (bal_equiv (Equiv.prodComm (Fin 256 → Fin 128 → Fin 64) (Ph 4)))
    (A := fun u : Ph 4 × (Fin 256 → Fin 128 → Fin 64) =>
      e5 < E5 (mkWit (fun p k => z4 bl s m p k + (((u.2 p k).val : ℤ) - 32)) u.1))
    ?_ (entry5 hF (z4 bl s m) hC he5)
  rintro p ⟨s5, h, hE5⟩
  obtain ⟨m', hm', -, rfl⟩ := bind_ite_some h
  obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
  exact hE5

/-- The same with the tail in decimals: `exp(−δ²/(2(V_5 + M_5 δ/3))) ≤ 0.001049355`. -/
theorem row5inE_dec (hF : FieldLaw64) {e4 r4 : ℝ} (hR : L4Ratio e4 r4) (hr0 : 0 ≤ r4) {e5 : ℝ}
    (he5 : mu5 + 572607 ≤ e5) : Row5inE e4 e5 (r4 * 0.001049355) := fun F bl s h1 h2 =>
  (row5inE hF hR hr0 he5 F bl s h1 h2).trans
    (mul_le_mul_of_nonneg_left Bernstein.tail_5_le hr0)

end C1

end AkitaOffset
