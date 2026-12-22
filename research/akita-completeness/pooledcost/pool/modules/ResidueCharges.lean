import Pool.SignedCarryCost

namespace PooledCost.ResidueCharges

open SignedCarryCost

variable {A : Type} [Fintype A]

theorem split (n u : A → ℚ) :
    ∑ r, (62 - n r) * u r =
    217/4 * ∑ r, u r + ∑ r, (31/4 - n r) * u r := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem diagonal (energy edge old : ℚ) (h : 62 * energy + edge ≤ old) :
    217/4 * energy + edge ≤ 7/8 * old + edge/8 := by
  linarith only [h]

theorem weighted (v : A → ℚ) (z : A → ℤ) (q a b : ℚ)
    (hv : ∀ i, 0 ≤ v i) (hq : 0 < q) (hb : 0 < b) (hab : q * a ≤ b^2)
    (raw : ∑ i, v i * (z i : ℚ)^2 ≤ q)
    (digits : ∑ i, v i * (low (z i) : ℚ)^2 ≤ a) :
    256 * ∑ i, v i * (middle (z i) : ℚ)^2 ≤ q + a + 2*b := by
  have pos := mul_pos hq hb
  apply le_of_mul_le_mul_left _ pos
  have main : (q*b)* (256 * ∑ i, v i * (middle (z i) : ℚ)^2) ≤
      (q*b + b^2) * ∑ i, v i * (z i : ℚ)^2 +
      (q*b + q^2) * ∑ i, v i * (low (z i) : ℚ)^2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (carried (z i)) (mul_nonneg pos.le (hv i))
    have k := mul_nonneg (hv i) (sq_nonneg (b*(z i : ℚ) + q*(low (z i) : ℚ)))
    linarith only [h, k]
  have h₁ := mul_le_mul_of_nonneg_left raw (add_nonneg pos.le (sq_nonneg b))
  have h₂ := mul_le_mul_of_nonneg_left digits (add_nonneg pos.le (sq_nonneg q))
  have h₃ := mul_le_mul_of_nonneg_left hab hq.le
  linarith only [main,h₁,h₂,h₃]

end PooledCost.ResidueCharges
