import Pool.CoveredTail
import Mathlib.Tactic.Linarith

namespace PooledCost.HingeCharge

theorem excess (x r t b c : ℚ) (hc : 0 < c)
    (ht : c*(1-t)=1) (hr : r ≤ b) :
    multiplier (x+r) - c ≤ multiplier (x+r) * (c * max (x-(t-b)) 0) := by
  have h : c*(x+r-t) ≤ c*max (x-(t-b)) 0 :=
    mul_le_mul_of_nonneg_left (by linarith only [hr,le_max_left (x-(t-b)) 0]) hc.le
  unfold multiplier
  split
  · linarith only [hc]
  split
  · rename_i low
    have hp : 0 < 1-(x+r) := by linarith only [low]
    rw [div_mul_eq_mul_div,one_mul,sub_le_iff_le_add,div_le_iff₀ hp]
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [h,ht]
  · rename_i high
    linarith only [h,ht,mul_le_mul_of_nonneg_left (le_of_not_ge high) hc.le]

theorem raw (x r t b c y : ℚ) (hc : 0 < c)
    (ht : c*(1-t)=1) (hr : r ≤ b) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    multiplier (x+r)*y ≤ c*y + 5*c*max (x-(t-b)) 0 := by
  have hm : multiplier (x+r) ≤ 5 := by
    unfold multiplier
    split
    · norm_num
    split
    · rename_i h
      apply (div_le_iff₀ (by linarith only [h])).mpr
      linarith only [h]
    exact le_rfl
  have a := excess x r t b c hc ht hr
  have e := mul_nonneg hc.le (le_max_right (x-(t-b)) 0)
  have p := mul_le_mul_of_nonneg_right hm e
  linarith only [mul_le_mul_of_nonneg_right (a.trans p) hy,
    mul_le_mul_of_nonneg_left hy' (mul_nonneg (show (0 : ℚ) ≤ 5 by norm_num) e)]

theorem clipped (x r t b c u : ℚ) (hc : 0 < c)
    (ht : c*(1-t)=1) (hr : r ≤ b) (hu : 0 ≤ u) :
    min 1 (multiplier (x+r)*u) ≤ c*u + c*max (x-(t-b)) 0 := by
  let m := multiplier (x+r)
  have a : m-c ≤ m*(c*max (x-(t-b)) 0) := excess x r t b c hc ht hr
  have e := mul_nonneg hc.le (le_max_right (x-(t-b)) 0)
  rcases le_total (m*u) 1 with low | high
  · refine le_trans (min_le_right _ _) ?_
    change m*u ≤ _
    linarith only [mul_le_mul_of_nonneg_right a hu,mul_le_mul_of_nonneg_right low e]
  · refine le_trans (min_le_left _ _) ?_
    have hm : 0 < m := by
      by_contra! h
      linarith only [high,mul_nonpos_of_nonpos_of_nonneg h hu]
    apply le_of_mul_le_mul_left _ hm
    linarith only [a,mul_le_mul_of_nonneg_left high hc.le]

end PooledCost.HingeCharge
