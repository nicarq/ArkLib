import Pool.BridgePrice
import Pool.RotationScale

namespace PooledCost.ColumnPartners

theorem replace {n : ℕ} (e p : Fin n → ℚ) (b c s h r limit : ℚ)
    (hn : 0 < (n : ℚ)) (hc : 0 ≤ c)
    (cap : s ≤ limit + ∑ i, e i)
    (support : ∀ i, b + c * (limit + (n : ℚ)*e i - s) ≤ h + (n : ℚ)*r*p i) :
    b ≤ h + r * ∑ i, p i := by
  have each (i : Fin n) :
      (b + c * limit - c*s) + ((n : ℚ)*c) * e i ≤ h + ((n : ℚ)*r)*p i := by
    linarith only [support i]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  apply le_of_mul_le_mul_left _ hn
  linarith only [total, mul_le_mul_of_nonneg_left cap (mul_nonneg hn.le hc)]

theorem center {n : ℕ} (p : Fin n → ℚ) (h r v : ℚ) :
    h + r * ∑ i, p i =
      v + (h + (r * n - 1) * v) + r * ∑ i, (p i - v) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem weights {n : ℕ} (w v e f : Fin n → ℚ) (l m a b c p σ : ℚ)
    (lo : 0 ≤ m) (hi : m ≤ 44) (cut : 0 ≤ σ)
    (mass : σ * (∑ i, w i) ≤ 1) (base : σ * b ≤ a) (centered : l + m*a ≤ p)
    (input : c ≤ ∑ i, (v i + e i)) (correction : ∀ i, 0 ≤ e i)
    (prices : ∀ i, w i * (l + m*a) + m * v i ≤ f i) :
    l + m*(σ*(b+c)) ≤ p*(1-σ*(∑ i, w i)) + σ*(∑ i, (f i + 44*e i)) := by
  have step := BridgePrice.support (fun i => σ*w i) (fun i => σ*v i)
    (fun i => σ*e i) (fun i => σ*f i) l m a 1 (σ*b) 0 (σ*c) p 0 lo hi
    (by rw [← Finset.mul_sum]; exact mass)
    (by simpa only [one_mul] using centered)
    (by simp only [← mul_add, ← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left input cut)
    (fun i => mul_nonneg cut (correction i))
    (fun i => by linarith only [mul_le_mul_of_nonneg_left (prices i) cut])
    (by linarith only [mul_le_mul_of_nonneg_left base lo])
  have split (i : Fin n) : σ * f i + 44 * (σ * e i) = σ * (f i + 44 * e i) := by ring
  simp only [split, ← Finset.mul_sum] at step
  linarith only [step]

theorem localize (d a b : ℕ) (cap : d ≤ 6) (disjoint : a + b ≤ d) :
    b ≤ 5 ∨ (b = 6 ∧ a = 0) := by omega

theorem budget (joint x y : ℚ)
    (bound : joint ≤ 2306/10^9 + 200/199 * (1/65536 + x + y))
    (hx : 10^9*x ≤ 788861) :
    (10^9*y ≤ 2022503 → 10^9*joint ≤ 2843133) ∧
    (10^9*y ≤ 2771649 → 10^9*joint ≤ 3596044) ∧
    (10^9*y ≤ 2696001 → 10^9*joint ≤ 3520016) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith only [bound, hx, h]

end PooledCost.ColumnPartners
