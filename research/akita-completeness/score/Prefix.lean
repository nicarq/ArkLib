import Mathlib

open Finset

namespace AkitaPrefix

theorem cubicSign (even odd : ℝ) (he : 0 ≤ even) (ho : 0 ≤ odd) :
    0 ≤ (even * 7104 + odd * 3072) := by positivity

theorem cancelled (x a : ℝ) (hx : 0 ≤ x) (ha : a ≤ 0) : x*a ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hx ha

theorem fourthExpansion (x a : ℝ) :
    (x+a)^4 = x^4 + 4*x^3*a + 6*x^2*a^2 + 4*x*a^3 + a^4 := by ring

theorem fourthBudget (qx qa mixed cubic other cs direct : ℝ)
    (hcs : cubic ≤ cs) (hd : cubic ≤ direct) :
    qx+4*cubic+6*mixed+4*other+qa ≤ qx+qa+6*mixed+4*min cs direct+4*other := by
  linarith only [le_min hcs hd]

theorem thirdTransfer (grid lost keep residual obs : ℝ)
    (hkeep : 0 < keep) (hg : lost + keep*residual < grid)
    (hobs : grid - lost ≤ keep*(obs+residual)) : 0 < obs := by
  by_contra! h
  linarith only [hg,hobs,mul_nonpos_of_nonneg_of_nonpos hkeep.le h]

theorem thirdCorrection (x a point cap err : ℝ)
    (hx : x ≤ cap) (ha : a ≤ 0) (he : 0 ≤ cap)
    (hp : 0 ≤ point) (herr : point ≤ err) :
    4*(x+a)*point ≤ 4*cap*err := by
  linarith only [mul_le_mul_of_nonneg_right (show x+a ≤ cap by linarith) hp,
    mul_le_mul_of_nonneg_left herr he]

theorem columnPrice (p w h u v a b : ℝ) (hp : p ≤ w*(a+b*h))
    (hw : 0 ≤ w) (hb : 0 ≤ b) (hl : h ≤ u+v) :
    p ≤ a*w+b*w*(u+v) := by
  linarith only [hp,mul_le_mul_of_nonneg_left hl (mul_nonneg hb hw)]

theorem moveCenter (e t u v r y : ℝ) (h : e ≤ t+u+r+|y|) :
    e ≤ t+v+r+(|y|+max 0 (u-v)) := by
  linarith only [h,le_max_right 0 (u-v)]

theorem chargeExtra (p cap q need : ℝ) (hp : 0 ≤ p) (hc : p ≤ cap) (hq : 0 < q) :
    p*need/q ≤ p + cap*max 0 (need-q)/q := by
  rw [div_le_iff₀ hq, add_mul, div_mul_cancel₀ _ hq.ne']
  linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (need-q)) hp,
    mul_le_mul_of_nonneg_right hc (le_max_left 0 (need-q))]

def envelope (p c d : ℝ) : ℝ := p+c*(d+3*d^2)+12*d^6

theorem nonnegative (p c d : ℝ) (hp : c/12 ≤ p) (hc : 0 ≤ c) :
    0 ≤ envelope p c d := by
  unfold envelope
  linarith only [hp,mul_nonneg hc (sq_nonneg (6*d+1)),sq_nonneg (d^3)]

theorem normalize (k a b m del w p : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hg : 0 < k-a*m) (hw : w ≤ m+del)
    (h : (k-a*w)*p ≤ b*w) :
    (1-a*del/(k-a*m))*(p-b*m/(k-a*m)) ≤
      b*k/(a*(k-a*m)) * (a*del/(k-a*m)) := by
  have bound : (k-a*(m+del))*p ≤ b*(m+del) := by
    linarith only [h,mul_le_mul_of_nonneg_left hw hb,
      mul_le_mul_of_nonneg_left hw (mul_nonneg ha.le hp)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right bound hg.le]

theorem reciprocal (p c d z : ℝ) (hp : c/12 ≤ p) (hc : 0 ≤ c)
    (hz : z ≤ 1) (h : (1-d)*(z-p) ≤ c*d) : z ≤ envelope p c d := by
  rcases le_total d (2/3) with hd|hd
  · have hm : 0 < 1-d := by linarith
    have extra := mul_nonneg (mul_nonneg hc (sq_nonneg d)) (show 0 ≤ 2-3*d by linarith)
    have bound : z ≤ p+c*(d+3*d^2) := by
      apply le_of_mul_le_mul_left _ hm
      linarith only [extra,h]
    exact bound.trans (le_add_of_nonneg_right (by positivity))
  · have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3) hd 6
    have nonneg := mul_nonneg hc (show 0 ≤ d+3*d^2 by nlinarith)
    unfold envelope
    linarith only [hz,h6,nonneg,hp,hc]

theorem support (p c x y : ℝ) (hc : 0 ≤ c) :
    envelope p c y + (c*(1+6*y)+72*y^5)*(x-y) ≤ envelope p c x := by
  have hs : 0 ≤ (x^2+x*y)^2 + 2*(x*y+y^2)^2 + 3*(y^2)^2 := by positivity
  unfold envelope
  linarith only [mul_nonneg (sq_nonneg (x-y)) hs,mul_nonneg hc (sq_nonneg (x-y))]

theorem separate {ι : Type*} [Fintype ι] (p c : ℝ) (w d : ι → ℝ)
    (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    envelope p c (∑ i, w i*d i) ≤ ∑ i, w i*envelope p c (d i) := by
  let y := ∑ i, w i*d i
  let t := c*(1+6*y)+72*y^5
  calc
    envelope p c y = (∑ i, w i)*(envelope p c y-t*y) + (∑ i, w i*d i)*t := by
      rw [hs]
      change _ = 1*(envelope p c y-t*y)+y*t
      ring
    _ = ∑ i, w i*(envelope p c y+t*(d i-y)) := by
      rw [sum_mul,sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (support p c (d i) y hc) (hw i)

theorem prefixToParts {ι : Type*} [Fintype ι]
    (k a b m w p : ℝ) (weight d : ι → ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : 0 < k-a*m) (hc : 0 ≤ b*k/(a*(k-a*m)))
    (hbase : b*k/(a*(k-a*m))/12 ≤ b*m/(k-a*m))
    (hw : ∀ i, 0 ≤ weight i) (hs : ∑ i, weight i = 1)
    (hcost : w ≤ m+∑ i, weight i*d i)
    (h : (k-a*w)*p ≤ b*w) :
    p ≤ ∑ i, weight i*envelope (b*m/(k-a*m)) (b*k/(a*(k-a*m))) (a*d i/(k-a*m)) := by
  have bound := reciprocal _ _ _ _ hbase hc hp' (normalize k a b m _ w p ha hb hp hg hcost h)
  have eq : a*(∑ i, weight i*d i)/(k-a*m) =
      ∑ i, weight i*(a*d i/(k-a*m)) := by
    rw [mul_sum, sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [eq] at bound
  exact bound.trans (separate _ _ weight (fun i => a*d i/(k-a*m)) hc hw hs)

theorem onePart {ι : Type*} [Fintype ι] (p c a b h : ℝ) (w d : ι → ℝ)
    (hc : 0 ≤ c) (hs : ∑ i, w i = 1)
    (h₁ : ∑ i, w i*d i ≤ a) (h₂ : ∑ i, w i*(d i)^2 ≤ b)
    (h₆ : ∑ i, w i*(d i)^6 ≤ h) :
    ∑ i, w i*envelope p c (d i) ≤ p+c*(a+3*b)+12*h := by
  calc
    _ = p*(∑ i, w i)+c*((∑ i, w i*d i)+3*(∑ i, w i*(d i)^2))+
        12*(∑ i, w i*(d i)^6) := by
      simp only [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold envelope; ring
    _ ≤ _ := by
      rw [hs]
      linarith only [mul_le_mul_of_nonneg_left h₁ hc,
        mul_le_mul_of_nonneg_left h₂ hc,h₆]

theorem floorOption (p c d base : ℝ) (hb : p < base) (hc : 0 ≤ c) :
    max base (envelope p c d) ≤ base+(3*c+c^2/(4*(base-p)))*d^2+12*d^6 := by
  have gap : 0 < base-p := sub_pos.mpr hb
  have h : p+c*d ≤ base+c^2/(4*(base-p))*d^2 := by
    field_simp
    linarith only [sq_nonneg (2*(base-p)-c*d)]
  apply max_le
  · have hx := mul_nonneg (show 0 ≤ 3*c+c^2/(4*(base-p)) by positivity) (sq_nonneg d)
    linarith only [hx,sq_nonneg (d^3)]
  · unfold envelope
    linarith only [h]

theorem conditional (w p : ℝ) (hp : 0 ≤ p) (hw : w ≤ 505000000000)
    (h : (509440000000-18/25*w)*p ≤ 200/199*(7/2500)*w) :
    p ≤ 9745/1000000 := by
  linarith only [h,hw,mul_le_mul_of_nonneg_right hw hp]

theorem localTargets (p q : ℝ)
    (hp : p ≤ (9546+100)/10^6 + ((9000000000:ℝ)/(490000000000-464738597680))^8)
    (hq : q ≤ (9527+100)/10^6 + ((5500000000:ℝ)/(480000000000-464738597680))^8) :
    p ≤ 9906/10^6 ∧ q ≤ 9912/10^6 := by
  exact ⟨hp.trans (by norm_num),hq.trans (by norm_num)⟩

end AkitaPrefix
