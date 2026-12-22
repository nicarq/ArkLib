import Pool.HingeReserve
import Mathlib.Tactic.Linarith

namespace PooledCost.CoveredTail

theorem tangent (x v s y m d e : ℚ) (hm : 0 < m) (hd : 0 < d) (he : 0 ≤ e)
    (hv : v ≤ x+e) (line : s ≤ x → m*(x-s)+d ≤ y) :
    max (v-s) 0 ≤ y^2/(4*m*d)+e := by
  have h : 0 < 4*m*d := mul_pos (mul_pos (by norm_num) hm) hd
  have hp := div_nonneg (sq_nonneg y) h.le
  refine max_le ?_ (add_nonneg hp he)
  rcases le_total x s with small | big
  · linarith only [hp,hv,small]
  have p : 0 ≤ m*(x-s)+d := add_nonneg (mul_nonneg hm.le (sub_nonneg.mpr big)) hd.le
  have t : x-s ≤ y^2/(4*m*d) := by
    apply (le_div_iff₀ h).mpr
    linarith only [sq_nonneg (m*(x-s)-d),pow_le_pow_left₀ p (line big) 2]
  linarith only [hv,t]

theorem cover {I : Type} [Fintype I] (w v a : I → ℚ) (x t s e : ℚ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i ≤ 1) (hs : 0 ≤ s)
    (hc : ∀ i, max (v i - s) 0 ≤ a i)
    (hx : x ≤ (∑ i, w i * v i) + e) (high : t ≤ x) :
    t-s-e ≤ ∑ i, w i*a i := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left ((le_max_left (v i-s) 0).trans (hc i)) (hw i))
  simp_rw [mul_sub] at h
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  linarith only [h,hx,high,mul_le_mul_of_nonneg_right hm hs]

theorem level (x r y c t p : ℚ) (hy : 0 ≤ y)
    (hc : 0 < c) (hc' : c ≤ 5) (ht : c*(1-t)=1)
    (hp : 0 ≤ p) (large : t ≤ x+r → y ≤ p) :
    multiplier (x+r)*y ≤ c*y+(5-c)*p := by
  rcases le_total t (x+r) with high | low
  · have up : multiplier (x+r) ≤ 5 := by
      unfold multiplier
      split
      · norm_num
      split
      · rename_i h
        apply (div_le_iff₀ (by linarith only [h])).mpr
        linarith only [h]
      exact le_rfl
    linarith only [mul_le_mul_of_nonneg_right up hy,
      mul_le_mul_of_nonneg_left (large high) (sub_nonneg.mpr hc')]
  have lt : t ≤ 4/5 := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [ht,hc']
  have lower : multiplier (x+r) ≤ c := by
    unfold multiplier
    rw [ite_eq_right (by linarith only [low,lt]),ite_eq_left (low.trans lt)]
    apply (div_le_iff₀ (by linarith only [low,lt])).mpr
    linarith only [ht,mul_le_mul_of_nonneg_left low hc.le]
  linarith only [mul_le_mul_of_nonneg_right lower hy,mul_nonneg (sub_nonneg.mpr hc') hp]

end PooledCost.CoveredTail
