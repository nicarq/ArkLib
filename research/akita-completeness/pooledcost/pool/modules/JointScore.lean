import Pool.WindowMeans
import Pool.BitFiber

namespace PooledCost.JointScore

theorem split (x y z a b h k u : ℚ)
    (base : 0 < h) (step : 0 < k) (correction : 0 ≤ z)
    (mass : 0 ≤ u) (cap : u ≤ 1) (bound : b ≤ a+x+y+z) :
    u*b ≤ u*(a+3*h/4+k/2) + x^4/(4*h^3) + y^2/(2*k) + z := by
  have hx := WindowMeans.four x h base
  have hy := WindowMeans.two y k step
  have pos : 0 ≤ x^4/(4*h^3) + y^2/(2*k) + z := by positivity
  have h₁ : b ≤ a+3*h/4+k/2 + (x^4/(4*h^3) + y^2/(2*k) + z) := by
    linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ mass
  rw [mul_add] at h₂
  linarith only [h₂, mul_le_mul_of_nonneg_right cap pos]

theorem integrate (v p q r b a z t m f e : ℚ)
    (line : v*q - r*(v*b+z) ≤ t*m)
    (image : z ≤ a*v+f) (nonneg : 0 ≤ r)
    (retained : p ≤ e+v)
    (gap : 0 < q-r*(b+a)) :
    p ≤ e+(t*m+r*f)/(q-r*(b+a)) := by
  apply retained.trans
  apply add_le_add le_rfl
  rw [le_div_iff₀ gap]
  linarith only [line, mul_le_mul_of_nonneg_left image nonneg]

theorem large (v p z : ℚ)
    (line : v*(317832282129/200960000000) -
      (100521/78500)*(v*(19190611/32000000)+z) ≤
      (200/199)*(919375/1000000000))
    (image : z ≤ (402026625/1000000000)*v+(39704832/1000000000)*(3982/1000000))
    (retained : p ≤ 17923467/1000000000000+v) :
    p ≤ 3787487/1000000000 := by linarith

theorem middle (v p z : ℚ)
    (line : v*(53092956091/50240000000) -
      (25041/31400)*(v*(19190611/32000000)+z) ≤
      (200/199)*(919375/1000000000))
    (image : 4/1000 < v → z ≤ (485502564/1000000000)*v+(39234160/1000000000)*(3982/1000000))
    (retained : p ≤ 17923467/1000000000000+v) :
    p ≤ 5497876/1000000000 := by
  by_cases h : 4/1000 < v
  · linarith [image h]
  · linarith

theorem general (v p z : ℚ)
    (line : v*(318833789921/435200000000) -
      (360739/680000)*(v*(19190611/32000000)+z) ≤
      (200/199)*(919375/1000000000))
    (image : 4/1000 < v → z ≤ (643616513/1000000000)*v+(39234160/1000000000)*(3982/1000000))
    (retained : p ≤ 17923467/1000000000000+v) :
    p ≤ 13804438/1000000000 := by
  by_cases h : 4/1000 < v
  · linarith [image h]
  · linarith

end PooledCost.JointScore
