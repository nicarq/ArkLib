import Pool.SeparateRetry

namespace PooledCost.BridgePrice

open Independent EventPlanes

theorem support {n : ℕ} (w v e f : Fin n → ℚ)
    (l m a u b r c p z : ℚ) (lo : 0 ≤ m) (hi : m ≤ 44)
    (mass : (∑ i, w i) ≤ 1) (center : u * (l + m*a) ≤ u*p)
    (input : c ≤ ∑ i, (v i + e i)) (correction : ∀ i, 0 ≤ e i)
    (prices : ∀ i, w i * (u * (l + m*a)) + m * v i ≤ f i)
    (residual : (1-u)*l + m*(b + r - u*a) ≤ z) :
    l + m*(b+c+r) ≤ u*p*(1-∑ i, w i) + (∑ i, (f i + 44*e i)) + z := by
  have cells : (∑ i, (w i * (u * (l + m*a)) + m * (v i + e i))) ≤
      ∑ i, (f i + 44*e i) := by
    apply Finset.sum_le_sum
    intro i _
    linarith only [prices i, mul_le_mul_of_nonneg_right hi (correction i)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at cells
  linarith only [cells, residual, mul_le_mul_of_nonneg_left input lo,
    mul_le_mul_of_nonneg_right center (sub_nonneg.mpr mass)]

theorem combine {n : ℕ} (w : Raw n) (p x y k z : Fin n → ℚ) (joint : ℚ)
    (earlier : joint ≤ 1/10^9 + 200/199 * (1/65536 + mean w p))
    (price : ∀ i, p i ≤ x i + y i)
    (split : ∀ i, y i ≤ k i + z i) :
    joint ≤ 1/10^9 + 200/199 * (1/65536 + mean w x + mean w k + mean w z) := by
  have b := average_le w split
  rw [mean_add] at b
  linarith only [SeparateRetry.combine w p x y joint earlier price, b]

theorem sufficient (joint x k z : ℚ)
    (bound : joint ≤ 1/10^9 + 200/199 * (1/65536 + x + k + z))
    (covered : 10^9*k ≤ 841939) (remaining : 10^9*(x+z) ≤ 3122801) :
    joint ≤ 1/250 :=
  SeparateRetry.sufficient joint x (k+z) (by linarith only [bound])
    (by linarith only [covered, remaining])

theorem cutoff (joint x k z : ℚ)
    (bound : joint ≤ 1/10^9 + 200/199 * (1/65536 + x + k + z))
    (covered : 10^9*k ≤ 2480094) (response : 10^9*x ≤ 1463949)
    (small : z ≤ 0) :
    10^9*joint ≤ 3979199 := by
  linarith only [bound, covered, response, small]

end PooledCost.BridgePrice
