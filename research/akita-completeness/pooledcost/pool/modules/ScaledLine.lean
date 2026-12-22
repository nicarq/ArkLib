import Pool.BridgePrice

namespace PooledCost.ScaledLine

theorem support {n : ℕ} (w v e f : Fin n → ℚ)
    (l m a b r c p α : ℚ)
    (line : 0 ≤ m) (slope : m ≤ 44)
    (low : 0 ≤ α) (high : α ≤ 1)
    (mass : (∑ i, w i) ≤ 1)
    (center : l + (m * α) * a ≤ p)
    (input : c ≤ ∑ i, (v i + e i))
    (correction : ∀ i, 0 ≤ e i)
    (prices : ∀ i, w i * (l + (m * α) * a) + (m * α) * v i ≤ f i) :
    l + m * (α * (b + c + r)) ≤ p * (1-∑ i, w i) +
      (∑ i, (f i + 44 * e i)) + 44 * α * max 0 (b + r - a) := by
  have residual : m * α * (b+r-a) ≤ 44 * α * max 0 (b+r-a) := by
    exact le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg line low))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right slope low) (le_max_left _ _))
  have h := BridgePrice.support w v e f l (m*α) a 1 b r c p
    (44*α*max 0 (b+r-a)) (mul_nonneg line low)
    (by linarith only [slope,mul_le_mul_of_nonneg_left high line])
    mass (by simpa using center) input correction
    (fun i => by simpa using prices i) (by simpa using residual)
  linarith only [h]

theorem eight (joint x y : ℚ)
    (hx : 10^9 * x ≤ 548724) (hy : 10^9 * y ≤ 333996)
    (bound : joint ≤ 2307/10^9 + 200/199 * (1/65536 + x + y)) :
    10^9 * joint ≤ 904799 := by
  linarith only [hx,hy,bound]

theorem seven (joint x y : ℚ)
    (hx : 10^9 * x ≤ 548724) (hy : 10^9 * y ≤ 311648)
    (bound : joint ≤ 2307/10^9 + 200/199 * (1/65536 + x + y)) :
    10^9 * joint ≤ 882338 := by
  linarith only [hx,hy,bound]

end PooledCost.ScaledLine
