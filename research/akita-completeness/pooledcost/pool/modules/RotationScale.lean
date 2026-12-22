import Pool.BridgePrice
import Pool.CyclicPrices

namespace PooledCost.RotationScale

open Independent EventPlanes

theorem pass (p d a x y : ℚ) (hp : 0 ≤ p) (hd : 0 ≤ d)
    (price : p * (997296/10^6 - 8/1000 - 832/1000*d - 832/1000*a*x) ≤
      832/1000 * y) :
    p * (997296/10^6 - d - a*(839/1000*x)) ≤ 839/1000 * y := by
  linarith only [price, hp, mul_nonneg hp hd]

theorem merge (l m b r a u c v z : ℚ)
    (covered : u*(l+m*a)+m*c ≤ v)
    (rest : (1-839/1000*u)*l + m*(839/1000*(b+r-u*a)) ≤ z) :
    l + m*(839/1000*(b+c+r)) ≤ 839/1000*v+z := by
  linarith only [covered, rest]

theorem surrogate (y : ℚ) (cost : ℚ) (quote : y ≤ 1) (large : 606 ≤ cost) :
    512 + 832/1000*y ≤ cost := by
  linarith only [quote, large]

theorem mass (x e k l : ℚ) (tests : x + e ≤ k) (loss : e ≤ l) :
    839/1000*x+e ≤ 839/1000*k + 161/1000*l := by
  linarith only [tests, loss]

theorem combine {n : ℕ} (w : Raw n) (p x y k z : Fin n → ℚ) (joint : ℚ)
    (earlier : joint ≤ 2306/10^9 + 200/199 * (1/65536 + mean w p))
    (price : ∀ i, p i ≤ x i + y i)
    (split : ∀ i, y i ≤ k i + z i) :
    joint ≤ 2306/10^9 + 200/199 * (1/65536 + mean w x + mean w k + mean w z) := by
  have s := average_le w price
  have t := average_le w split
  rw [mean_add] at s t
  linarith only [s, t, earlier]

theorem sufficient (joint x k z : ℚ)
    (bound : joint ≤ 2306/10^9 + 200/199 * (1/65536 + x + k + z))
    (covered : 10^9*k ≤ 742297) (remaining : 10^9*(x+z) ≤ 3220149) :
    joint ≤ 1/250 := by
  linarith only [bound, covered, remaining]

theorem zero_fee (r : ℚ) (small : 10^6*r ≤ 88565) :
    (839/1000*(19190611/32000000+r-3/5))/(161/1000) ≤ 23/50 := by
  linarith only [small]

end PooledCost.RotationScale
