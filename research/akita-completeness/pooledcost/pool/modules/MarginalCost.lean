import Pool.MarginalRepair
import Pool.SeparateRetry

namespace PooledCost.MarginalCost

open MarginalRepair

theorem weight (F b B x z : ℚ) (lo : 0 ≤ b) (hi : b ≤ B) :
    (F-b)*x + b*z ≤ F*x + B * max 0 (z-x) := by
  linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (z-x)) lo,
    mul_le_mul_of_nonneg_right hi (le_max_left 0 (z-x))]

theorem restore {k n : ℕ} (w : Raw n) (f : Fin k → Fin n → ℚ) (y : Fin n → ℚ)
    (hi : ∀ j i, f j i ≤ 1) (cap : ∀ i, y i ≤ 1)
    (onGood : mean w (fun i => retain f i * y i) + 1/2^48 ≤ 1511781/10^9)
    (loss : (∑ j, mean w (fun i => 1 - f j i)) ≤ 1/2^59) :
    10^9 * mean w y ≤ 1511781 := by
  linarith only [recover w f y hi cap, onGood, loss]

theorem combine {n : ℕ} (w : Raw n) (p x y : Fin n → ℚ) (joint : ℚ)
    (earlier : joint ≤ 1/10^9 + 200/199 * (1/65536 + mean w p))
    (price : ∀ i, p i ≤ x i + y i)
    (response : 10^9 * mean w x ≤ 1463949)
    (image : 10^9 * mean w y ≤ 1511781) :
    10^9 * joint ≤ 3006020 := by
  linarith only [SeparateRetry.combine w p x y joint earlier price, response, image]

theorem small {n : ℕ} (w : Raw n) (p x y : Fin n → ℚ) (joint : ℚ)
    (earlier : joint ≤ 1/10^9 + 200/199 * (1/65536 + mean w p))
    (price : ∀ i, p i ≤ x i + y i)
    (response : 10^9 * mean w x ≤ 1060207)
    (image : 10^9 * mean w y ≤ 1511781) :
    10^9 * joint ≤ 2600250 := by
  linarith only [SeparateRetry.combine w p x y joint earlier price, response, image]

end PooledCost.MarginalCost
