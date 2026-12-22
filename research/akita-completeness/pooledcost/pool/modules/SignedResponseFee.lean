import Pool.SparseHighFee

namespace PooledCost.SignedResponseFee

theorem price (p y r a m b c z u l h k d v : ℚ)
    (hy : p ≤ y) (ha : 0 < a) (hm : 0 < m) (cap : m ≤ 44) (hd : 0 ≤ d)
    (hk : 0 ≤ k) (hh : 0 ≤ h)
    (support : u*l + m*c ≤ k)
    (upper : r ≤ a*(b+c+z+d) + a/m*h + v) :
    p ≤ k + 44*d + h + min y (max 0 (y + m*(b+z) - u*l + m/a*(v-r))) := by
  have step := mul_le_mul_of_nonneg_left upper (div_pos hm ha).le
  rw [show m/a * (a*(b+c+z+d) + a/m*h + v) =
      m*(b+c+z+d) + h + m/a*v by field_simp] at step
  rw [← sub_le_iff_le_add']
  refine le_min ?_ (le_max_of_le_right ?_)
  · linarith only [hy, hk, hd, hh]
  rw [mul_sub (m/a) v r]
  linarith only [step, support, hy, mul_le_mul_of_nonneg_right cap hd]

theorem combine (p k h d f : ℚ) (hp : p ≤ 1) (hk : 0 ≤ k) (hh : 0 ≤ h)
    (hd : 0 ≤ d) (hf : 0 ≤ f) (upper : p ≤ k + 44*d + h + f) :
    p ≤ min 1 k + min 1 (44*d) + h + f := by
  have s := AdaptiveResponse.peak k (h+f) (44*d) p hp hk (add_nonneg hh hf)
    (mul_nonneg (by norm_num) hd) (by linarith only [upper])
  linarith only [s]

theorem sufficient (p w f : ℚ)
    (bound : p ≤ 1/10^9 + 200/199*(1/65536 + 402393/10^9 + 14364/10^9 +
       1000421/1000000*(w + f)))
    (charges : 1000421000*(w+f) ≤ 3547983) :
    p ≤ 1/250 := by
  linarith only [bound, charges]

end PooledCost.SignedResponseFee
