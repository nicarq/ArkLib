import Pool.TaperPrice

namespace PooledCost.FewLabels

theorem live (n d k : ℕ) (loss : d ≤ 23) (budget : 14*k ≤ d)
    (count : n+k = 43) : 42 ≤ n := by omega

theorem lastSix (h t r : ℕ) (cost : t+h ≤ 8694)
    (rank : 8192 ≤ 4*r+t) :
    (h ≤ 2700 ∧ 4096+4*h+2500 ≤ 32*1024) ∨
      (2700 < h ∧ 4096+4*h+2500 ≤ 32*r) := by omega

theorem addPartners (s u c e t v : ℝ)
    (nonneg : 0 ≤ u) (total : s ≤ c*u+e)
    (limit : c ≤ 3*t) (charge : e ≤ 10*v) :
    2*s ≤ 6*(t*u)+20*v := by
  have b := mul_le_mul_of_nonneg_right limit nonneg
  linarith only [b,total,charge]

theorem price (v p z : ℝ)
    (line : v*(158746444329/160000000000) -
      (79548/100000)*(v*(19190611/32000000)+z) ≤
      (64/100)*(200/199)*(977330/1000000000))
    (image : z ≤ (336802374/1000000000)*v+(109509149/1000000000)*(3982/1000000))
    (retained : p ≤ 18364940/1000000000000+v) :
    p ≤ 3964768/1000000000 := by linarith

end PooledCost.FewLabels
