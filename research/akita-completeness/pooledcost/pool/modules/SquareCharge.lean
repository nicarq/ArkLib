import Pool.RawCost
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace PooledCost.SquareCharge

variable {n : ℕ}

theorem majorant (x a l : ℚ) :
    4 * l * max (x - a) 0 ≤ (x - a + l) ^ 2 := by
  rcases le_total (x - a) 0 with hx | hx
  · rw [max_eq_right hx, mul_zero]
    exact sq_nonneg _
  · rw [max_eq_left hx]
    nlinarith only [sq_nonneg (x - a - l)]

theorem shift (w : Raw n) (z : Fin n → ℚ) (a l : ℚ) :
    mean w (fun i => (z i - a + l) ^ 2) =
      variance w z + (mean w z - a + l) ^ 2 := by
  let m := mean w z
  have centered : ∑ i, w.mass i * (z i - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w.total, one_mul]
    exact sub_self m
  have expand (i : Fin n) :
      w.mass i * (z i - a + l) ^ 2 =
        w.mass i * (z i - m) ^ 2 +
        w.mass i * (z i - m) * (2 * (m - a + l)) +
        w.mass i * (m - a + l) ^ 2 := by ring
  change ∑ i, w.mass i * (z i - a + l) ^ 2 = _
  simp only [expand, Finset.sum_add_distrib, ← Finset.sum_mul, centered,
    zero_mul, add_zero, w.total, one_mul]
  rfl

theorem inequality (h : Prefix n) (l : ℚ) :
    4 * l * mean h.raw (proposal h) ≤
      variance h.raw (pooled h) + (mean h.raw (pooled h) - allowance h + l) ^ 2 := by
  rw [← shift]
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [RawCost.identity, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (majorant _ _ l) (h.raw.nonneg i)

end PooledCost.SquareCharge
