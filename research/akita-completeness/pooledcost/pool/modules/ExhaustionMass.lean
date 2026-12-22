import Pool.CappedGroups

namespace PooledCost.ExhaustionMass

open Independent EventPlanes

theorem tail {n : ℕ} (w : Raw n) (u x : Fin n → ℚ) (t : ℚ)
    (pos : ∀ i, 0 ≤ u i) (cap : ∀ i, u i ≤ 1) :
    mean w (fun i => u i * x i) ≤ t * mean w u + mean w (fun i => max (x i - t) 0) := by
  rw [← mean_scale, ← mean_add]
  apply average_le
  intro i
  have h := mul_le_mul_of_nonneg_left (le_max_left (x i - t) 0) (pos i)
  have b := mul_le_of_le_one_left (le_max_right (x i - t) 0) (cap i)
  linarith only [h, b]

theorem charge (v w t e c : ℚ) (covered : c ≤ t*v + e)
    (large : w ≤ v) (positive : 0 < w) (error : 0 ≤ e) :
    c ≤ (t+e/w)*v := by
  rw [add_mul, div_mul_eq_mul_div]
  exact covered.trans (add_le_add le_rfl ((le_div_iff₀ positive).mpr
    (mul_le_mul_of_nonneg_left large error)))

theorem finish (v w b q t a e c h : ℚ)
    (price : q*v ≤ e + a*(b*v+c)) (bound : w < v → c ≤ t*v)
    (gap : 0 < q-a*(b+t)) (pos : 0 ≤ a)
    (budget : e ≤ (q-a*(b+t))*w) (joint : h ≤ 1/250-w+v) :
    h ≤ 1/250 := by
  by_cases h₁ : w < v
  · have h₂ := mul_lt_mul_of_pos_left h₁ gap
    linarith only [h₂, price, budget, mul_le_mul_of_nonneg_left (bound h₁) pos]
  linarith only [joint, le_of_not_gt h₁]

end PooledCost.ExhaustionMass
