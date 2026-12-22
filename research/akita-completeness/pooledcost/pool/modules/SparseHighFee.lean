import Pool.AdaptiveResponse

namespace PooledCost.SparseHighFee

theorem fourth (H h s z : ℚ) (gap : h < s) (major : H ≤ h + z) :
    729 * (s-h)^2 * (max (H-s) 0)^4 ≤ 16 * z^6 := by
  rcases le_total H s with low|high
  · rw [max_eq_right (sub_nonpos.mpr low)]
    simpa using (show 0 ≤ 16 * z^6 by positivity)
  rw [max_eq_left (sub_nonneg.mpr high)]
  have nonneg := sub_nonneg.mpr high
  have hb := sub_pos.mpr gap
  have relation : 27*(s-h)*(H-s)^2 ≤ 4*((H-s)+(s-h))^3 := by
    have p : 0 ≤ ((H-s)-2*(s-h))^2 * (4*(H-s)+(s-h)) := by positivity
    linarith only [p]
  have order : (H-s)+(s-h) ≤ z := by linarith only [major]
  have step := relation.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) order 3) (show (0:ℚ) ≤ 4 by norm_num))
  have final := pow_le_pow_left₀ (by positivity) step 2
  linarith only [final]

theorem scale (moment w factor : ℚ) (hw : 0 ≤ w)
    (hyp : moment ≤ factor * (254725/1000)^4) :
    w * moment / (254725/1000)^4 ≤ factor * w := by
  rw [div_le_iff₀ (by norm_num : (0:ℚ) < (254725/1000)^4)]
  linarith only [mul_le_mul_of_nonneg_left hyp hw]

theorem joint (p : ℚ) (bound : p ≤ 1/10^9 + 200/199 *
    (1/65536 + 402393/10^9 + 14364/10^9 + 1000421/1000000 * (58/10^6))) :
    10^9 * p ≤ 492504 := by
  linarith only [bound]

end PooledCost.SparseHighFee
