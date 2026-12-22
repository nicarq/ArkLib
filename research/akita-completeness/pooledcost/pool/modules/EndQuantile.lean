import Pool.EndMaskBasis

namespace PooledCost.EndQuantile

open PooledCost.EndMaskBasis

theorem hingeCap {n : ℕ} (w : Raw n) (x : Fin n → ℚ) (k : ℕ) (g : ℕ → ℚ)
    (a b d fee : ℚ)
    (largest : ∀ i, x i ≤ g 0)
    (sorted : ∀ i < k, g (i+1) ≤ g i)
    (last : a ≤ g k)
    (excluded : ∀ i < k, tail w x (g (i+1)) ≤ b + i*d)
    (finalMass : tail w x a ≤ b + k*d)
    (budget : ∑ i ∈ Finset.range k, g (i+1) ≤ fee + k*a)
    (step : 0 ≤ d) :
    hinge w x a ≤ (g 0 - a)*b + fee*d := by
  have walk (i : ℕ) (hi : i ≤ k) :
      hinge w x (g i) + (b + i*d)*g i ≤
        b*g 0 + d*∑ j ∈ Finset.range i, g (j+1) := by
    induction i with
    | zero =>
      have h : hinge w x (g 0) = 0 := by
        unfold hinge mean
        apply Finset.sum_eq_zero
        intro j _
        simp only [max_eq_right (sub_nonpos.mpr (largest j)), mul_zero]
      simp [h]
    | succ i ih =>
      have h : i < k := hi
      have q := mul_le_mul_of_nonneg_left (excluded i h) (sub_nonneg.mpr (sorted i h))
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [q, ih h.le, decrement w x (g (i+1)) (g i)]
  have q := mul_le_mul_of_nonneg_left finalMass (sub_nonneg.mpr last)
  linarith only [walk k le_rfl, decrement w x a (g k), q, mul_le_mul_of_nonneg_left budget step]

end PooledCost.EndQuantile
