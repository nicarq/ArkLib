import Pool.ScaledLine

namespace PooledCost.ReducedPrice

def quartic (a b c d x : ℚ) : ℚ := a + b*x + c*x^2 + d*x^4

def slope (b c d x : ℚ) : ℚ := b + 2*c*x + 4*d*x^3

theorem tangent (a b c d x y : ℚ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    quartic a b c d y + slope b c d y * (x-y) ≤ quartic a b c d x := by
  have v : 0 ≤ (x-y)^2 * (c+d*((x+y)^2+2*y^2)) := by positivity
  unfold quartic slope
  linarith only [v]

theorem lower (a b c d r s t : ℚ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (major : ∀ y : ℚ, s*y + t ≤ a + b*y + c*y^2 + d*y^6)
    (left : slope b c (r^2*d) (-r) ≤ s)
    (right : s ≤ slope b c (r^2*d) r) (x : ℚ) :
    s*x + t ≤ quartic a b c (r^2*d) x := by
  have h := tangent a b c (r^2*d) x (hc := hc) (hd := by positivity)
  rcases le_total x (-r) with hx | hx
  · have s₁ := mul_le_mul_of_nonpos_right left (sub_nonpos.mpr hx)
    have s₂ := h (-r)
    unfold quartic at s₂ ⊢
    linarith only [major (-r), s₁, s₂]
  rcases le_total r x with hr | hr
  · have s₁ := mul_le_mul_of_nonneg_right right (sub_nonneg.mpr hr)
    have s₂ := h r
    unfold quartic at s₂ ⊢
    linarith only [major r, s₁, s₂]
  have gap : 0 ≤ (r-x)*(r+x) * (d * x^4) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (by linarith only [hx])) (by positivity)
  unfold quartic
  linarith only [major x, gap]

theorem nine (joint x y : ℚ)
    (bound : joint ≤ 2307/10^9 + 200/199 * (1/65536 + x + y))
    (response : 10^9*x ≤ 548724) (images : 10^9*y ≤ 387439) :
    10^9*joint ≤ 958510 := by
  linarith only [bound, response, images]

theorem ten (joint x y : ℚ)
    (bound : joint ≤ 2307/10^9 + 200/199 * (1/65536 + x + y))
    (ordinary : 10^9*x ≤ 548724 ∧ 10^9*y ≤ 570439 ∨
      10^9*x ≤ 805402 ∧ 10^9*y ≤ 642984 ∨
      10^9*x ≤ 805402 ∧ 10^9*y ≤ 1422541) :
    10^9*joint ≤ 2256782 := by
  rcases ordinary with ⟨r,s⟩ | ⟨r,s⟩ | ⟨r,s⟩ <;> linarith only [bound, r, s]

end PooledCost.ReducedPrice
