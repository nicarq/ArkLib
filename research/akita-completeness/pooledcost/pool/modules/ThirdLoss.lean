import Pool.FewLabels
import Pool.DigitOverlap
import Pool.MixedLane

namespace PooledCost.ThirdLoss

theorem remaining (p q h b : ℕ) (native : h ≤ 9718) (part : p ≤ q+b)
    (discard : q ≤ h) (binary : b ≤ 255) :
    p + (h-q) ≤ 9973 := by omega

theorem available (n k : ℕ) (count : n+k=43) (unavailable : 13*k ≤ 23) :
    42 ≤ n := by omega

theorem high (h t r : ℕ) (range : t+h ≤ 9718) (rank : 8192 ≤ 4*r+t) :
    (h ≤ 5100 ∧ 4096+4*h+2500 ≤ 32*1024) ∨
      (5100 < h ∧ 4096+4*h+2500 ≤ 32*r) := by omega

theorem alternative (p q m : ℕ)
    (cap : m ≤ 3) (projection : p ≤ 1024*m)
    (complement : q+1024*m ≤ 10482) :
    (p ≤ 2048 ∧ q ≤ 10482) ∨ (m=3 ∧ q ≤ 7410) := by omega

theorem widths (m s : ℕ) (cap : 2850*m+s ≤ 10482) :
    m ≤ 3 ∧ (m=3 → s < 2250) := by omega

theorem price (v p z : ℝ)
    (line : v*(158746444329/160000000000) -
      (79548/100000)*(v*(19190611/32000000)+z) ≤
      (64/100)*(200/199)*(977330/1000000000))
    (image : z ≤ (347276971/1000000000)*v+(97104203/1000000000)*(3982/1000000) ∨
      z ≤ (348795053/1000000000)*v+(91757077/1000000000)*(3982/1000000))
    (retained : p ≤ 18364866/1000000000000+v) :
    p ≤ 3937927/1000000000 := by
  rcases image with h | h <;> linarith

theorem active (v p z : ℝ)
    (line : v*(158746444329/160000000000) -
      (79548/100000)*(v*(19190611/32000000)+z) ≤
      (64/100)*(200/199)*(919375/1000000000))
    (image : z ≤ (347276971/1000000000)*v+(97104203/1000000000)*(3982/1000000) ∨
      z ≤ (348795053/1000000000)*v+(91757077/1000000000)*(3982/1000000))
    (retained : p ≤ 18364866/1000000000000+v) :
    p ≤ 3781862/1000000000 := by
  rcases image with h | h <;> linarith

end PooledCost.ThirdLoss
