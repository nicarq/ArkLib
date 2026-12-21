import Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace PooledCost.Variance

theorem quarter {n : ℕ} (w : Raw n) (z : Fin n → ℚ) (a : ℚ) (_ha : mean w z < a) :
    4 * (a - mean w z) * mean w (fun i => max (z i - a) 0) ≤ variance w z := by
  have pointwise (x μ : ℚ) : 4 * (a - μ) * max (x - a) 0 ≤ (x - μ) ^ 2 := by
    rcases le_total a x with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      linarith only [sq_nonneg (x - μ - 2 * (a - μ))]
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
      exact sq_nonneg _
  unfold variance mean
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pointwise (z i) (mean w z)) (w.nonneg i)

end PooledCost.Variance
