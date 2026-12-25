namespace AkitaOffset

namespace C1

open OffsetDigit L5Range

/-! ## Counting and conditioning tools -/

section LinkTools

/-- The sum over a product of copies of `s`, pushed forward along coordinate maps: the weight of
a tuple of images is the product of the fibre sizes. -/
theorem sum_pi_fiber {ι A R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] (s : Finset A)
    (f : ι → A → R) (F : (ι → R) → ℕ) :
    ∑ a ∈ Fintype.piFinset (fun _ : ι => s), F (fun i => f i (a i)) =
      ∑ ρ : ι → R, (∏ i, #(s.filter fun a => f i a = ρ i)) * F ρ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a i => f i (a i)) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun ρ _ => ?_
  have h : (Fintype.piFinset fun _ : ι => s).filter (fun a => (fun i => f i (a i)) = ρ) =
      Fintype.piFinset fun i => s.filter fun a => f i a = ρ i := by
    ext a
    simp only [mem_filter, Fintype.mem_piFinset, funext_iff]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have h2 : ∀ a ∈ (Fintype.piFinset fun _ : ι => s).filter (fun a => (fun i => f i (a i)) = ρ),
      F (fun i => f i (a i)) = F ρ := fun a ha => by rw [(mem_filter.1 ha).2]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, h, Fintype.card_piFinset]

/-- `sum_pi_fiber` for two independent families of sources. -/
theorem sum_pi_fiber2 {ι X T R : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype T] [Fintype R]
    [DecidableEq R] (f : ι → X → T → R) (F : (ι → R) → ℕ) :
    ∑ x : ι → X, ∑ t : ι → T, F (fun i => f i (x i) (t i)) =
      ∑ ρ : ι → R, (∏ i, #(univ.filter fun a : X × T => f i a.1 a.2 = ρ i)) * F ρ := by
  have h := sum_pi_fiber (univ : Finset (X × T)) (fun i a => f i a.1 a.2) F
  rw [Fintype.piFinset_univ] at h
  rw [← h, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => X) (fun _ => T)).symm _ _
    fun _ => rfl

/-- The indicator of a proposition as a natural number. -/
def ind (P : Prop) : ℕ := if P then 1 else 0

theorem ite_pos' {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by simp [h]

theorem ite_neg' {α : Type} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by simp [h]

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := ite_pos' h 1 0

theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := ite_neg' h 1 0

theorem ind_eq (P : Prop) [Decidable P] : ind P = if P then 1 else 0 := by
  by_cases h : P
  · rw [ind_pos h, ite_pos' h]
  · rw [ind_neg h, ite_neg' h]

theorem card_filter_ind {α : Type} [Fintype α] (A : α → Prop) [DecidablePred A] :
    #(univ.filter A) = ∑ a, ind (A a) := by
  rw [card_filter]
  exact sum_congr rfl fun a _ => (ind_eq _).symm

theorem card_filter_prod {X T : Type} [Fintype X] [Fintype T] (P : X → Prop) (Q : T → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred fun a : X × T => P a.1 ∧ Q a.2] :
    #(univ.filter fun a : X × T => P a.1 ∧ Q a.2) = #(univ.filter P) * #(univ.filter Q) := by
  rw [← card_product]
  congr 1
  ext a
  simp

theorem uPr_mul_card {α : Type} [Fintype α] [Nonempty α] (A : α → Prop) :
    uPr α A * Fintype.card α = #(univ.filter A) := by
  rw [uPr_def]
  exact div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)

/-- A bound on a probability from a bound on the count. -/
theorem uPr_le_of_card {α : Type} [Fintype α] [Nonempty α] (A : α → Prop) {c : ℝ}
    (h : (#(univ.filter A) : ℝ) ≤ c * Fintype.card α) : uPr α A ≤ c := by
  rw [uPr_def, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  exact h

/-- Conditioning on the first coordinate with a factor: a bound of the conditional probability
by `c` times another conditional probability holds on average. -/
theorem uPr_prod_le_mul {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α]
    [Nonempty β] [Nonempty γ] (A : α → β → Prop) (A' : α → γ → Prop) {c : ℝ}
    (h : ∀ a, uPr β (A a) ≤ c * uPr γ (A' a)) :
    uPr (α × β) (fun w => A w.1 w.2) ≤ c * uPr (α × γ) (fun w => A' w.1 w.2) := by
  rw [← unif_Pr, ← unif_Pr]
  unfold Chain.FinProb.Pr
  rw [unif_E_prod, unif_E_prod, ← Chain.FinProb.E_const_mul]
  refine Chain.FinProb.E_mono _ fun a => ?_
  have h1 := unif_Pr (A a)
  have h2 := unif_Pr (A' a)
  unfold Chain.FinProb.Pr at h1 h2
  rw [h1, h2]
  exact h a

/-- Conditioning on the first coordinate: a bound that holds for every value satisfying `G`
holds for the joint event. -/
theorem uPr_prod_le_of {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (G : α → Prop) (A : α → β → Prop) {c : ℝ} (hc : 0 ≤ c) (h : ∀ a, G a → uPr β (A a) ≤ c) :
    uPr (α × β) (fun w => G w.1 ∧ A w.1 w.2) ≤ c := by
  refine uPr_prod_le fun a => ?_
  by_cases hG : G a
  · exact (uPr_mono fun b hb => hb.2).trans (h a hG)
  · refine le_trans (le_of_eq ?_) hc
    rw [← uPr_false (α := β)]
    exact uPr_congr fun b => ⟨fun hb => hG hb.1, False.elim⟩

/-- Restriction of a tuple along an injective index map is balanced. -/
theorem bal_restrict {κ ι W : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    [Fintype W] [Nonempty W] (e : κ → ι) (he : Function.Injective e) : Bal (fun ω : ι → W => fun a => ω (e a)) := by
  have h1 := bal_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range e) (fun _ : ι => W))
  have h2 := bal_fst (α := {i // i ∈ Set.range e} → W) (β := {i // ¬ i ∈ Set.range e} → W)
  have h3 := bal_equiv
    ((Equiv.ofInjective e he).symm.arrowCongr (Equiv.refl W))
  exact h3.comp (h2.comp h1)

/-- Two evaluations are balanced. -/
theorem bal_eval_eval {ι κ W : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype W] [Nonempty W] (p : ι) (k : κ) : Bal (fun ω : ι → κ → W => ω p k) :=
  (bal_eval (W := fun _ : κ => W) k).comp (bal_eval (W := fun _ : ι => κ → W) p)

end LinkTools

end C1

end AkitaOffset
