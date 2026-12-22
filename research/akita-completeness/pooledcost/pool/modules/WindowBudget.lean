import Pool.PooledColumns

namespace PooledCost.WindowBudget

variable {m n : ℕ}

theorem ceiling (d : Reached m n) (e : Fin m → ℚ)
    (he : ∀ j, 0 ≤ e j)
    (price : ∀ j, let h := d.history j
      mean h.raw (pooled h) ≤ 16 * V h + 151286476018 + e j)
    (budget : ∑ j, d.mass j * e j ≤ 12411228849) :
    10^9 * expected d ≤ 12168762862 := by
  have h : expected d ≤ gamma / gap * 5 *
      (scale - (alpha + beta) * (180356761991/8) + (alpha + beta) * (12411228849/16)) := by
    apply PooledColumns.integrate d (1/2) 16 _ _ (fun j => e j / 16)
    · norm_num
    · norm_num
    · norm_num [alpha, beta]
    · norm_num [alpha, scale]
    · norm_num [alpha, beta, scale]
    · exact fun j => div_nonneg (he j) (by norm_num)
    · intro j
      exact (price j).trans (le_of_eq (by dsimp [scale]; ring))
    · simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right budget (by norm_num)
  exact (mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ 10^9 by norm_num)).trans
    (by norm_num [alpha, beta, gamma, gap, scale])

end PooledCost.WindowBudget
