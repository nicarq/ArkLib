import Pool.RawCost

namespace PooledCost.MiddleComparison

theorem factor (a b x : ℚ) (ha : 0 ≤ a) (hab : a ≤ b) :
    a - (b-a)*x - 5*b*x^2 ≤ multiplier x * (a-b*x) := by
  have hb := ha.trans hab
  unfold multiplier
  split
  · rename_i hx
    have h : 1 ≤ 5*x^2 := by nlinarith
    linarith only [hab, mul_le_mul_of_nonneg_left h hb,
      mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ x by linarith)]
  · rename_i hx
    split
    · rename_i h
      rw [div_mul_eq_mul_div, one_mul]
      apply (le_div_iff₀ (show 0 < 1-x by linarith)).mpr
      have t : 0 ≤ a + (4-5*x)*b := by
        exact add_nonneg ha (mul_nonneg (by linarith) hb)
      linarith only [mul_nonneg t (sq_nonneg x)]
    · rename_i h
      have u : 0 ≤ 4-x := by linarith
      have v : 0 ≤ (5*x-4)*x := mul_nonneg (by linarith) (by linarith)
      linarith only [mul_nonneg u ha, mul_nonneg v hb]

theorem lower {n : ℕ} (h : Prefix n) (a b r : ℚ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hr : 0 ≤ r) (tail : a - b*h.xD - r ≤ mean h.raw (proposal h) - credit h) :
    gamma / gap * (a - (b-a)*h.xD - 5*b*h.xD^2 - 5*r) ≤ response h := by
  have m := RawCost.mult_limits h.xD
  have hm := mul_le_mul_of_nonneg_left (tail.trans (le_max_left _ 0)) m.1
  unfold response
  rw [mul_assoc (gamma / gap)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num [gamma,gap,scale,alpha])
  linarith only [hm, factor a b h.xD ha hab, mul_le_mul_of_nonneg_right m.2 hr]

end PooledCost.MiddleComparison
