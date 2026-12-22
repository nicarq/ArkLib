import Pool.MaskSample
import Pool.JointScore

namespace PooledCost.TaperPrice

theorem upper (x y t z : ℝ) (lo : x ≤ y) (hi : x ≤ z)
    (pos : 0 ≤ t) (cap : t ≤ 1) :
    x ≤ (1-t)*y+t*z := by
  have a := mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr cap)
  have b := mul_le_mul_of_nonneg_left hi pos
  linarith only [a,b]

theorem interpolate (f f₀ f₁ p p₀ p₁ s t E : ℝ)
    (pos : 0 ≤ t) (cap : t ≤ 1)
    (price : f ≤ (1-t)*f₀+t*f₁)
    (curve : (1-t)*p₀+t*p₁ ≤ p+E)
    (left : f₀ ≤ s+p₀) (right : f₁ ≤ s+p₁)
    (x : 0 ≤ p₀) (y : 0 ≤ p₁) :
    0 ≤ p+E ∧ f ≤ s+(p+E) := by
  have a := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr cap)
  have b := mul_le_mul_of_nonneg_left right pos
  exact ⟨(upper 0 p₀ t p₁ x y pos cap).trans curve, by linarith only [price,a,b,curve]⟩

theorem integrate (u f s p q : ℝ) (mass : 0 ≤ u) (cap : u ≤ 1)
    (left : 0 ≤ p) (right : 0 ≤ q)
    (bound : f ≤ ((s+p)+(s+q))/2) :
    u*f ≤ s*u+(p+q)/2 := by
  have a := mul_le_mul_of_nonneg_left bound mass
  have b := mul_le_mul_of_nonneg_right cap (add_nonneg left right)
  linarith only [a,b]

theorem partners (f y z r s : ℚ)
    (price : y ≤ z) (envelope : z ≤ r+64*f+(3/10)*(s-4*r)) :
    (y-r)/512 ≤ f/8+(3/2)*((s-4*r)/(512*5)) := by linarith

theorem all (v p z : ℚ)
    (line : v*(317832282129/200960000000) -
      (100521/78500)*(v*(19190611/32000000)+z) ≤
      (200/199)*(919375/1000000000))
    (image : z ≤ (331508287/1000000000)*v+(110375259/1000000000)*(3982/1000000))
    (retained : p ≤ 18364940/1000000000000+v) :
    p ≤ 3839219/1000000000 := by linarith

theorem middle (v p z : ℚ)
    (line : v*(317832282129/167680000000) -
      (104463/65500)*(v*(19190611/32000000)+z) ≤
      (200/199)*(919375/1000000000))
    (image : z ≤ (211728345/1000000000)*v+(72041252/1000000000)*(3982/1000000))
    (retained : p ≤ 18364940/1000000000000+v) :
    p ≤ 2315717/1000000000 := by linarith

theorem large (v p z : ℚ)
    (line : v*(316682331443/127142400000) -
      (1355/602)*(v*(19190611/32000000)+z) ≤
      (200/199)*(919375/1000000000))
    (image : z ≤ (147149749/1000000000)*v+(53614582/1000000000)*(3982/1000000))
    (retained : p ≤ 18364940/1000000000000+v) :
    p ≤ 1752952/1000000000 := by linarith

end PooledCost.TaperPrice
