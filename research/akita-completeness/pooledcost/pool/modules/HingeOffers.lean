import Pool.HingeReserve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.HingeOffers

theorem square (x s b : ℚ) (hb : 0 < b) :
    max (x-s) 0 ≤ (x-s+b)^2/(4*b) := by
  have h : 0 < 4*b := by linarith only [hb]
  rw [le_div_iff₀ h]
  rcases le_total (x-s) 0 with small | big
  · rw [max_eq_right small,zero_mul]
    exact sq_nonneg _
  rw [max_eq_left big]
  linarith only [sq_nonneg (x-s-b)]

theorem quartic (v x e s a b z m d : ℚ) (he : 0 ≤ e) (hv : v ≤ x+e)
    (hm : m = 2*z+b-a) (hd : d = (z-a)*(z+b)-m*(z-s))
    (pm : 0 < m) (pd : 0 < d) :
    max (v-s) 0 ≤ ((x-a)*(x+b))^2/(4*m*d)+e := by
  have pos : 0 < 4*m*d := mul_pos (mul_pos (by norm_num) pm) pd
  have hn := div_nonneg (sq_nonneg ((x-a)*(x+b))) pos.le
  refine max_le ?_ (add_nonneg hn he)
  rcases le_total x s with small | big
  · linarith only [hv,small,hn]
  have hp : 0 ≤ d+m*(x-s) :=
    add_nonneg pd.le (mul_nonneg pm.le (sub_nonneg.mpr big))
  have hl : d+m*(x-s) ≤ (x-a)*(x+b) := by
    rw [hd,hm]
    linarith only [sq_nonneg (x-z)]
  have h : x-s ≤ ((x-a)*(x+b))^2/(4*m*d) := by
    rw [le_div_iff₀ pos]
    linarith only [pow_le_pow_left₀ hp hl 2, sq_nonneg (d-m*(x-s))]
  linarith only [h,hv]

def sixth (a b x : ℚ) : ℚ :=
  (x-a)^2*(x-b)^2*((x+a+b)^2+a*b)/(2*(a+b)^3*a*b)

theorem sixth_nonneg (a b x : ℚ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ sixth a b x := by
  unfold sixth
  exact div_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (sq_nonneg _) (mul_nonneg ha.le hb.le)))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg (add_nonneg ha.le hb.le) _)) ha.le) hb.le)

theorem shifted (a b x : ℚ) (ha : 0 < a) (hb : 0 < b) :
    max x 0 ≤ x + sixth a b x / 2 := by
  have pos : 0 < 2*(a+b)^3*a*b :=
    mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos (add_pos ha hb) _)) ha) hb
  have h : x + sixth a b x / 2 = sixth a b (-x)/2 := by
    unfold sixth
    field_simp
    ring
  refine max_le ?_ ?_
  · linarith only [sixth_nonneg a b x ha hb]
  rw [h]
  linarith only [sixth_nonneg a b (-x) ha hb]

end PooledCost.HingeOffers
