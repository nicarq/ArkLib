import Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.JointEnergyTail

theorem square {x y w t q : ℚ} (hw : 0 ≤ w) (hu : w ≤ 1)
    (hq : 0 ≤ q) (h : x ≤ t + q * y^2) : w*x ≤ w*t + q*y^2 := by
  have hz := mul_le_mul_of_nonneg_right hu (mul_nonneg hq (sq_nonneg y))
  linarith only [mul_le_mul_of_nonneg_left h hw, hz]

theorem event {I : Type*} [Fintype I] (m w l z : I → ℚ) (u a b c d p : ℚ)
    (hm : ∀ i, 0 ≤ m i) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, 0 < w i → u ≤ l i + z i)
    (hl : ∑ i, m i * w i * l i ≤ a * ∑ i, m i * w i + b)
    (hz : ∑ i, m i * w i * z i ≤ c * ∑ i, m i * w i + d)
    (hgap : 0 < u-a-c) (hpay : b+d ≤ (u-a-c)*p) :
    ∑ i, m i * w i ≤ p := by
  have lower : u * ∑ i, m i * w i ≤
      ∑ i, (m i * w i * l i + m i * w i * z i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (hw i).eq_or_lt with he | hpos
    · simp [← he]
    rw [← mul_add, mul_comm u]
    exact mul_le_mul_of_nonneg_left (h i hpos) (mul_nonneg (hm i) (hw i))
  rw [Finset.sum_add_distrib] at lower
  apply le_of_mul_le_mul_left _ hgap
  linarith only [hl, hz, lower, hpay]

end PooledCost.JointEnergyTail
