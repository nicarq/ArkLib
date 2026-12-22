import Pool.RetryGate

namespace PooledCost.JointRetry

open Independent EventPlanes

theorem split_fourth (x y : ℚ) :
    (x + y)^4 ≤ (1205 : ℚ)^3 / 492^3 * x^4 + (1205 : ℚ)^3 / 713^3 * y^4 := by
  have h : (x + y)^2 ≤ 1205 * (x^2 / 492 + y^2 / 713) := by
    nlinarith only [sq_nonneg (713 * x - 492 * y)]
  have h' : (x^2 / 492 + y^2 / 713)^2 ≤ 1205 * (x^4 / 492^3 + y^4 / 713^3) := by
    nlinarith only [sq_nonneg (713^2 * x^2 - 492^2 * y^2)]
  have h'' := mul_self_le_mul_self (sq_nonneg _) h
  linarith only [h', h'']

theorem fourth_column {n : ℕ} (w : Raw n) (d H x : Fin n → ℚ)
    (hX : ∀ j, 0 ≤ x j) (hH : ∀ j, H j ≤ 966 + x j)
    (high : mean w (fun j => x j ^ 4) ≤ 713^4)
    (low : mean w (fun j => max (d j - 2034) 0 ^ 4) ≤ 492^4) :
    mean w (fun j => max (d j + H j - 3000) 0 ^ 4) ≤ 1205^4 := by
  have pt (j : Fin n) : max (d j + H j - 3000) 0 ≤ max (d j - 2034) 0 + x j := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) (hX j))
    linarith only [hH j, le_max_left (d j - 2034) 0]
  have h := average_le w fun j =>
    (pow_le_pow_left₀ (le_max_right _ _) (pt j) 4).trans
      (split_fourth (max (d j - 2034) 0) (x j))
  rw [mean_add, mean_scale, mean_scale] at h
  linarith only [high, low, h]

theorem sufficient (joint moment : ℚ)
    (bound : joint ≤ 205/10^12 + 1000421/995000 * (1/65536 + moment / 4804^4))
    (raw : moment ≤ 1205^4) :
    joint ≤ 1/250 := by linarith only [bound, raw]

end PooledCost.JointRetry
