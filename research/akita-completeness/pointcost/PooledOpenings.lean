import Mathlib

open Finset

namespace AkitaOpenings

variable {I : Type*} [Fintype I]

theorem pool_upper (u w : I → ℝ) :
    max 0 ((∑ i, u i) - ∑ i, w i) ≤ ∑ i, max 0 (u i - w i) := by
  rw [← sum_sub_distrib]
  exact max_le (sum_nonneg fun i _ => le_max_left _ _)
    (sum_le_sum fun _ _ => le_max_right _ _)

theorem pool_exact (u w : I → ℝ) (ordered : u ≤ w ∨ w ≤ u) :
    (∑ i, max 0 (u i - w i)) = max 0 ((∑ i, u i) - ∑ i, w i) := by
  rw [← sum_sub_distrib]
  rcases ordered with h|h
  · have h₀ (i : I) : u i - w i ≤ 0 := sub_nonpos.mpr (h i)
    simp [h₀, sum_le_sum (s := univ) (f := u) (g := w) fun i _ => h i]
  · have h₀ (i : I) : 0 ≤ u i - w i := sub_nonneg.mpr (h i)
    simp [h₀, sum_le_sum (s := univ) (f := w) (g := u) fun i _ => h i]

theorem interpolate (l r : I → ℝ) (z : ℝ)
    (lr : l ≤ r) (lo : ∑ i, l i ≤ z) (hi : z < ∑ i, r i) :
    ∃ w : I → ℝ, (∑ i, w i) = z ∧ l ≤ w ∧ w ≤ r := by
  let a := (z - ∑ i, l i) / ((∑ i, r i) - ∑ i, l i)
  have pos := sub_pos.mpr (lo.trans_lt hi)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr lo) pos.le
  have hb : a ≤ 1 := (div_le_one pos).mpr (sub_le_sub hi.le le_rfl)
  refine ⟨fun i => l i + a * (r i - l i), ?_, ?_, ?_⟩
  · dsimp only [a]
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, div_mul_cancel₀ _ pos.ne']
    ring
  · intro i
    exact le_add_of_nonneg_right (mul_nonneg ha (sub_nonneg.mpr (lr i)))
  · intro i
    have h := mul_le_of_le_one_left (sub_nonneg.mpr (lr i)) hb
    linarith

theorem translate_sum [Nonempty I] (u : I → ℝ) (z : ℝ) :
    ∃ w : I → ℝ, (∑ i, w i) = z ∧
      ((∑ i, u i) ≤ z → u ≤ w) ∧ (z ≤ ∑ i, u i → w ≤ u) := by
  let a := (z - ∑ i, u i) / Fintype.card I
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨fun i => u i + a, ?_, ?_, ?_⟩
  · simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, a]
    rw [mul_div_cancel₀ _ hn.ne']
    ring
  · exact fun h i => le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h) hn.le)
  · exact fun h i => add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hn.le)

variable {A B : Type*} [Fintype A] [Fintype B] [LinearOrder B]

theorem thresholds [Nonempty I] [Nonempty B] (y : B → I → ℝ) (hy : Monotone y) (z : ℝ) :
    ∃ w : I → ℝ, (∑ i, w i) = z ∧ ∀ b, y b ≤ w ∨ w ≤ y b := by
  classical
  let below := univ.filter fun b => (∑ i, y b i) ≤ z
  let above := univ.filter fun b => z < ∑ i, y b i
  by_cases h₁ : below.Nonempty
  · let l := below.max' h₁
    have hl := (mem_filter.mp (below.max'_mem h₁)).2
    by_cases h₂ : above.Nonempty
    · let r := above.min' h₂
      have hr := (mem_filter.mp (above.min'_mem h₂)).2
      have hlr : l ≤ r := by
        by_contra! h
        exact hr.not_ge ((sum_le_sum fun i _ => hy h.le i).trans hl)
      obtain ⟨w, hw, hw₁, hw₂⟩ := interpolate (y l) (y r) z (hy hlr) hl hr
      refine ⟨w, hw, fun b => ?_⟩
      rcases le_or_gt (∑ i, y b i) z with hb|hb
      · exact Or.inl ((hy (below.le_max' _ (mem_filter.mpr ⟨mem_univ b, hb⟩))).trans hw₁)
      · exact Or.inr (hw₂.trans (hy (above.min'_le _ (mem_filter.mpr ⟨mem_univ b, hb⟩))))
    · obtain ⟨w, hw, lo, _⟩ := translate_sum (y l) z
      refine ⟨w, hw, fun b => Or.inl ((hy (below.le_max' b ?_)).trans (lo hl))⟩
      exact mem_filter.mpr ⟨mem_univ _, le_of_not_gt fun h =>
        h₂ ⟨b, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩
  · have high (b : B) : z < ∑ i, y b i :=
      lt_of_not_ge fun h => h₁ ⟨b, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    let r := (univ : Finset B).min' univ_nonempty
    obtain ⟨w, hw, _, hi⟩ := translate_sum (y r) z
    exact ⟨w, hw, fun b => Or.inr ((hi (high r).le).trans (hy (univ.min'_le _ (mem_univ b))))⟩

theorem common_point [Nonempty I] [Nonempty B]
    (x : A → I → ℝ) (y : B → I → ℝ) (p : A → ℝ) (q : B → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hy : Monotone y)
    (one : ∀ i t, ∑ a, p a * max 0 (x a i - t) ≤ ∑ b, q b * max 0 (y b i - t))
    (z : ℝ) :
    (∑ a, p a * max 0 ((∑ i, x a i) - z)) ≤
      ∑ b, q b * max 0 ((∑ i, y b i) - z) := by
  obtain ⟨w, hw, ho⟩ := thresholds y hy z
  rw [← hw]
  calc
    _ ≤ ∑ a, p a * ∑ i, max 0 (x a i - w i) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (pool_upper (x a) w) (hp a)
    _ ≤ ∑ b, q b * ∑ i, max 0 (y b i - w i) := by
      simp only [mul_sum]
      rw [sum_comm, sum_comm (s := (univ : Finset B))]
      exact sum_le_sum fun i _ => one i (w i)
    _ = _ := sum_congr rfl fun b _ => congrArg (q b * ·) (pool_exact (y b) w (ho b))

end AkitaOpenings
