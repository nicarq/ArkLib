import Pool.ProposalSeries

namespace PooledCost.ScoreSeparation

variable {n : ℕ}

theorem three_laws (w₀ w₁ w₂ : Raw n) (M t : ℚ)
    (hpos : ∀ i, 0 < w₀.mass i)
    (hrel : ∀ i, w₁.mass i ^ 2 ≤ M * w₀.mass i * w₂.mass i)
    (f : Fin n → ℚ) (hf : ∀ i, 0 ≤ f i) :
    2 * t * mean w₁ f ≤ mean w₀ f + t^2 * M * mean w₂ f := by
  simp only [mean, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hp : 2 * t * w₁.mass i ≤ w₀.mass i + t^2 * M * w₂.mass i := by
    apply le_of_mul_le_mul_left _ (hpos i)
    linarith only [mul_le_mul_of_nonneg_left (hrel i) (sq_nonneg t),
      sq_nonneg (w₀.mass i - t * w₁.mass i)]
  linarith only [mul_le_mul_of_nonneg_right hp (hf i)]

theorem no_positive_score (w₀ w₁ w₂ : Raw n)
    (hpos : ∀ i, 0 < w₀.mass i)
    (hrel : ∀ i, w₁.mass i ^ 2 ≤ (17317245 / 10^7) * w₀.mass i * w₂.mass i)
    (f : Fin n → ℚ) (hf : ∀ i, 0 ≤ f i)
    (h₀ : mean w₀ f ≤ 100309 / 10^9)
    (h₁ : 39589178 / 10^11 ≤ mean w₁ f)
    (h₂ : mean w₂ f ≤ 80195615 / 10^11 + 100309 / 10^9) : False := by
  linarith only [three_laws w₀ w₁ w₂ _ (253375 / 10^6) hpos hrel f hf, h₀, h₁, h₂]

end PooledCost.ScoreSeparation
