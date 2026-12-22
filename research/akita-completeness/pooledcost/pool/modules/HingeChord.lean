import Pool.CappedEnergy

namespace PooledCost.HingeChord

open Independent EventPlanes

variable {n m : ℕ}

theorem split (K : ℚ → ℚ) (z u t cap a b fee : ℚ)
    (ht : 0 < t) (hc : t < cap) (hu : 0 ≤ u) (hcap : u ≤ cap)
    (lower : u ≤ t → t * K (z + u) ≤ (t-u) * K z + u * K (z+t))
    (upper : t ≤ u → (cap-t) * K (z+u) ≤ (cap-u) * K (z+t) + (u-t) * K (z+cap))
    (left : K z ≤ fee) (knot : K (z+t) - a*t ≤ fee)
    (right : K (z+cap) - a*cap - b*(cap-t) ≤ fee) :
    K (z+u) ≤ fee + a*u + b*max (u-t) 0 := by
  rcases le_total u t with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, add_zero]
    exact CappedEnergy.endpoint K z u t a fee ht hu h (lower h) left knot
  rw [max_eq_left (sub_nonneg.mpr h)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hc)
  linarith only [upper h, mul_le_mul_of_nonneg_left knot (sub_nonneg.mpr hcap),
    mul_le_mul_of_nonneg_left right (sub_nonneg.mpr h)]

theorem moment (u v t : ℚ) :
    4 * (t-v) * max (u-t) 0 ≤ (u-v)^2 := by
  rcases le_total u t with ht | ht
  · rw [max_eq_right (sub_nonpos.mpr ht), mul_zero]
    exact sq_nonneg _
  rw [max_eq_left (sub_nonneg.mpr ht)]
  nlinarith only [sq_nonneg (u+v-2*t)]

theorem average (w : Raw n) (u : Fin n → ℚ) (v t h : ℚ) (hv : v < t)
    (hm : mean w (fun i => (u i-v)^2) ≤ 4 * (t-v) * h) :
    mean w (fun i => max (u i-t) 0) ≤ h := by
  have hx := average_le w fun i => moment (u i) v t
  rw [mean_scale] at hx
  exact le_of_mul_le_mul_left (hx.trans hm) (by linarith)

theorem invoice (d : Reached m n) (e : Fin m → ℚ) (he : ∀ j, 0 ≤ e j)
    (price : ∀ j, let h := d.history j
      mean h.raw (pooled h) ≤ (39/8) * V h - 62000000000 + e j)
    (budget : ∑ j, d.mass j * e j ≤ 202300110764) :
    10^9 * expected d ≤ 11369547943 := by
  have h := CarryBudget.affine d e (39/8) _ (by norm_num) he price budget
  exact (mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ 10^9 by norm_num)).trans
    (by norm_num [alpha,beta,gamma,gap,scale])

end PooledCost.HingeChord
