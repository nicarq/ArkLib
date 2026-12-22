import Pool.AlignedEnergy

namespace PooledCost.AlignedBudget

variable {m n : ℕ}

theorem ceiling (d : Reached m n) (error : Fin m → ℚ) (he : ∀ j, 0 ≤ error j)
    (price : ∀ j, let h := d.history j
      mean h.raw (pooled h) ≤ 8 * V h - 7813954196 + error j)
    (budget : ∑ j, d.mass j * error j ≤
      1000421/10^6 * (187551327903+7813954196) + (scale+7813954196) * (123016351/10^12)) :
    10^9 * expected d ≤ 11893411201 := by
  have h : expected d ≤ gamma / gap * 5 *
      (scale - (alpha + beta) * (129953488549/2) + (alpha + beta) * 24438934563) := by
    apply PooledColumns.integrate d (1/2) 8 _ _ (fun j => error j / 8)
    · norm_num
    · norm_num
    · norm_num [alpha, beta]
    · norm_num [alpha, scale]
    · norm_num [alpha, beta, scale]
    · exact fun j => div_nonneg (he j) (by norm_num)
    · intro j
      exact (price j).trans (le_of_eq (by dsimp [scale]; ring))
    · simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right budget (by norm_num : (0:ℚ) ≤ (8:ℚ)⁻¹)).trans
        (by norm_num [scale])
  exact (mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ 10^9 by norm_num)).trans
    (by norm_num [alpha, beta, gamma, gap, scale])

end PooledCost.AlignedBudget
