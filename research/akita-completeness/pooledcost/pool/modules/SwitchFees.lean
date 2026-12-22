import Pool.LogSegments

namespace PooledCost.SwitchFees

theorem linear (p a x b h d : ℝ) (hd : 0 < d)
    (bound : b+d*(p-a) ≤ x+h) :
    p ≤ a+(max (x-b) 0 + h)/d := by
  have hmax : x-b ≤ max (x-b) 0 := le_max_left _ _
  rw [← sub_le_iff_le_add', le_div_iff₀ hd]
  linarith only [bound,hmax]

theorem selected (p v g : ℝ)
    (actual : p ≤ 2306/10^9+(1000421/995000)*v)
    (paid : v ≤ 360/10^6+(3590/10^6)*g)
    (high : g ≤ 1) :
    p ≤ 3973826553/10^12 := by
  linarith only [actual,paid,high]

theorem sufficient (p v z g : ℝ)
    (actual : p ≤ 2306/10^9+(1000421/995000)*v)
    (paid : v ≤ 1/10^7+(z+1200000*g)/3310)
    (high : g ≤ (319372/10^7)^4)
    (upper : z ≤ 11911891011/10^9) :
    p ≤ 4/1000 := by
  linarith only [actual,paid,high,upper]

theorem moment (p v z g : ℝ)
    (actual : p ≤ 2306/10^9+(1000421/995000)*v)
    (paid : v ≤ 1/10^7+z/11310000+1200000*g/1850)
    (high : g ≤ (319372/10^7)^4)
    (upper : z ≤ 37335415598/10^6) :
    p ≤ 4/1000 := by
  linarith only [actual,paid,high,upper]

theorem divide (x y b t d : ℝ) (hd : 0 < d) :
    min d (max (x+y-b) 0) ≤ min d (max (x-t) 0)+min d (max (y-(b-t)) 0) := by
  let u := max (x-t) 0
  let v := max (y-(b-t)) 0
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := le_max_right _ _
  change _ ≤ min d u + min d v
  have h := min_le_left d (max (x+y-b) 0)
  rcases le_total d u with m|m
  · rw [min_eq_left m]
    exact h.trans (le_add_of_nonneg_right (le_min hd.le hv))
  rcases le_total d v with n|n
  · rw [min_eq_left n]
    exact h.trans (le_add_of_nonneg_left (le_min hd.le hu))
  rw [min_eq_right m, min_eq_right n]
  apply (min_le_right _ _).trans
  apply max_le _ (add_nonneg hu hv)
  have i : x-t ≤ u := le_max_left _ _
  have j : y-(b-t) ≤ v := le_max_left _ _
  linarith only [i,j]

end PooledCost.SwitchFees
