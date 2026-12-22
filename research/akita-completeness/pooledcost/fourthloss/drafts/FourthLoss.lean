import Pool.ThirdLoss

namespace PooledCost.FourthLoss

theorem high (h t r : ℕ) (budget : t+h ≤ 10742) (rank : 8192 ≤ 4*r+t) :
    (h ≤ 6650 ∧ 4096+4*h+2000 ≤ 32*1024) ∨
    (6650 < h ∧ 4096+4*h+2000 ≤ 32*r) := by omega

theorem cases (x y w : ℕ) (ranks : x+y ≤ 4) (budget : w+1024*(x+y) ≤ 11506) :
    (min x y ≤ 1 ∧ x+y ≤ 2 ∧ w ≤ 11506) ∨
    (min x y ≤ 2 ∧ 3 ≤ x+y ∧ w ≤ 8434) := by omega

theorem heavy (a b n : ℕ) (large : 3 ≤ n) (total : n+a+b ≤ 4) :
    a = 0 ∨ b = 0 := by omega

theorem excluded (c m z : ℝ)
    (prior : c ≤ 17923467/10^12) (masks : m ≤ 441175/10^12)
    (square : z ≤ 2147/10^12) :
    c+m+z ≤ 1836685/10^11 := by linarith

theorem price (v p z : ℝ)
    (line : v*(158746444329/160000000000) -
      (79548/100000)*(v*(19190611/32000000)+z) ≤
      (64/100)*(200/199)*(977330/10^9))
    (image : z ≤ (352594191/10^9)*v+(89156027/10^9)*(3982/10^6) ∨
      z ≤ (347708520/10^9)*v+(85613622/10^9)*(3982/10^6) ∨
      z ≤ (302482443/10^9)*v+(95731961/10^9)*(3982/10^6))
    (retained : p ≤ 1836685/10^11+v) :
    p ≤ 3901284/10^9 := by
  rcases image with h | h | h <;> linarith

theorem active (v p z : ℝ)
    (line : v*(158746444329/160000000000) -
      (79548/100000)*(v*(19190611/32000000)+z) ≤
      (64/100)*(200/199)*(919375/10^9))
    (image : z ≤ (352594191/10^9)*v+(89156027/10^9)*(3982/10^6) ∨
      z ≤ (347708520/10^9)*v+(85613622/10^9)*(3982/10^6) ∨
      z ≤ (302482443/10^9)*v+(95731961/10^9)*(3982/10^6))
    (retained : p ≤ 1836685/10^11+v) :
    p ≤ 3742406/10^9 := by
  rcases image with h | h | h <;> linarith

end PooledCost.FourthLoss
