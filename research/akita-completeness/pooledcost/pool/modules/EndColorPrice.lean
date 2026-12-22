import Pool.EndQuantile

namespace PooledCost.EndColorPrice

open PooledCost.EndImagePrice

theorem collisions (a b c d m p : ℚ) (size : m = a + b + c + d)
    (positive : 1 ≤ m) (nonneg : 0 ≤ p)
    (pairs : a * (a-1) + b * (b-1) + c * (c-1) + d * (d-1) ≤ p) :
    m * (m-1) ≤ 4 * (m-1) + 4 * p := by
  rcases le_total m 4 with low | high
  · linarith only [mul_le_mul_of_nonneg_right low (sub_nonneg.mpr positive), nonneg]
  have cs : m ^ 2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by
    rw [size]
    linarith only [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
      sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]
  linarith only [size, high, pairs, cs]

theorem pairedImage (w : Fin 128 → ℚ) (hw : ∀ j, 0 ≤ w j) (tot : ∑ j, w j = 224)
    (d : Fin 128 → Fin 8 → ℤ) (lo : ∀ j t, -8 ≤ d j t) (hi : ∀ j t, d j t ≤ 7)
    (code : ∀ j, 99 ≤ ∑ t, (d j t + 8) * 16 ^ t.val)
    (q x : Fin 8 → ℚ) (u b₀ b₁ v : ℚ) (rates : b₁ ≤ b₀)
    (bill : ∀ t, q t + b₁ * (14336 - energy w d t) +
      (b₀-b₁) * min 3360 (14336 - energy w d t) ≤ u + v * x t) :
    ∑ t, q t ≤ 8 * u - 3360 * (b₀-b₁) -
      b₁ * (114688 - ∑ t, energy w d t) + v * ∑ t, x t := by
  have h := image w hw tot d lo hi code
    (fun t => q t + b₁ * (14336 - energy w d t)) x u (b₀-b₁) v
    (sub_nonneg.mpr rates) bill
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  linarith only [h]

end PooledCost.EndColorPrice
