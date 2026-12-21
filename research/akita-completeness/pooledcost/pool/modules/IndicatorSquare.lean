import Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.Independent

def above (a x : ℚ) : ℚ := if a < x then 1 else 0

theorem indicator_square (a x μ t p : ℚ) :
    2 * t * max (x - a) 0 + (x - μ - t * (above a x - p)) ^ 2 =
      (x - μ) ^ 2 + 2 * t * p * (x - μ) +
      (t ^ 2 * (1 - 2 * p) - 2 * t * (a - μ)) * above a x + t ^ 2 * p ^ 2 := by
  unfold above
  split
  · rename_i h
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    ring
  · rename_i h
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    ring

end PooledCost.Independent
