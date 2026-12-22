import Pool.RetryEntropy
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace PooledCost.PointRetry

theorem inverse (p q x r : ℝ)
    (hp : 0 < p) (hr : 0 < r) (root : r^4096 = p)
    (lower : p*r ≤ q)
    (upper : 3397*q ≤ p*(x - 3397*(117655/4194304)*Real.log p)) :
    p ≤ Real.exp ((x-3397)/(403152563/4194304)) := by
  have payment : 3397*r ≤ x - 3397*(117655/4194304)*Real.log p := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [lower,upper]
  have logp : Real.log p = 4096 * Real.log r := by
    rw [← root, Real.log_pow]
    norm_num
  have h := Real.log_le_sub_one_of_pos hr
  rw [← Real.log_le_log_iff hp (Real.exp_pos _), Real.log_exp]
  linarith only [payment,logp,h]

theorem chord (p d c z a b : ℝ) (hd : 0 < d) (hc : 0 < c) (hz : 0 ≤ z)
    (one : p ≤ 1) (bound : p ≤ Real.exp ((z-d)/c))
    (left : Real.exp (-d/c) ≤ a) (right : 1 ≤ a+b*d) (hb : 0 ≤ b) :
    p ≤ a+b*z := by
  rcases le_total d z with h | h
  · exact one.trans (right.trans (by gcongr))
  have hx := div_nonneg hz hd.le
  have hy := sub_nonneg.mpr ((div_le_one hd).mpr h)
  have k := convexOn_exp.2 (Set.mem_univ (-d/c)) (Set.mem_univ (0:ℝ)) hy hx (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at k
  rw [show (1-z/d)*(-d/c) = (z-d)/c by field_simp; ring] at k
  have xl := mul_le_mul_of_nonneg_left left hy
  have xr := mul_le_mul_of_nonneg_left right hx
  have ident : z/d*(a+b*d) = z/d*a+b*z := by field_simp
  linarith only [k,bound,xl,xr,ident]

theorem square (p d c z a : ℝ) (hd : 0 < d) (hc : 0 < c)
    (one : p ≤ 1) (bound : p ≤ Real.exp ((z-d)/c))
    (left : Real.exp ((2*c-d)/c) ≤ a) :
    p ≤ a+(z/d)^2 := by
  have ha := (Real.exp_pos _).le.trans left
  rcases le_total z (2*c) with h | h
  · have k : Real.exp ((z-d)/c) ≤ Real.exp ((2*c-d)/c) :=
      Real.exp_le_exp.mpr (by gcongr)
    exact (bound.trans (k.trans left)).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hz : 0 < z := by linarith only [hc,h]
  rcases le_total d z with k | k
  · have v := (one_le_div hd).mpr k
    nlinarith only [one,ha,v,sq_nonneg (z/d-1)]
  have log := Real.log_le_sub_one_of_pos (div_pos hd hz)
  rw [Real.log_div hd.ne' hz.ne'] at log
  have e : (z-d)/c ≤ 2*(1-d/z) := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr h)]
  have k' : Real.exp ((z-d)/c) ≤ (z/d)^2 := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp,
      Real.log_pow, Real.log_div hz.ne' hd.ne']
    norm_num
    linarith only [e,log]
  exact (bound.trans k').trans (le_add_of_nonneg_left ha)

theorem allocate (d t z g : ℝ) (hd : 0 < d) (ht : 0 ≤ t) (hg : 0 ≤ g) :
    t*(2*d-t)*min 1 (((z+g)/d)^2) ≤ z^2+2*t*g := by
  rcases le_total t (2*d) with k | k
  · have h := mul_nonneg ht (sub_nonneg.mpr k)
    rcases le_total d (z+g) with hz | hz
    · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) h).trans
      nlinarith only [sq_nonneg (z-t),mul_nonneg ht (sub_nonneg.mpr hz)]
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) h).trans
    have hm := mul_nonneg (mul_nonneg ht hg) (sub_nonneg.mpr ((div_le_one hd).mpr hz))
    have ident : z^2+2*t*g - t*(2*d-t)*((z+g)/d)^2 =
        (z-t*((z+g)/d))^2 + 2*(t*g*(1-(z+g)/d)) := by
      field_simp
      ring
    linarith only [sq_nonneg (z-t*((z+g)/d)),hm,ident]
  have h := mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr k)
  exact (mul_nonpos_of_nonpos_of_nonneg h (le_min zero_le_one (sq_nonneg _))).trans
    (by positivity)

end PooledCost.PointRetry
