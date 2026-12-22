import Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PooledCost.PositiveSixth

def envelope (c t : ℚ) : ℚ :=
  t ^ 6 + (850 / 1331) * c * t ^ 2 * (t - 6 * c / 5) ^ 2 * (t + 23 * c / 34)

theorem reflect (c t : ℚ) : envelope c (-t) =
    (t-c)^2 * t^2 * (t^2 + (1812/1331) * c * t + (828/1331) * c^2) := by
  unfold envelope
  ring

theorem majorant (c t : ℚ) (hc : 0 ≤ c) : (max t 0)^6 ≤ envelope c t := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht]
    unfold envelope
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_right ht, zero_pow (by decide : 6 ≠ 0)]
    have hu : 0 ≤ -t := neg_nonneg.mpr ht
    have h := reflect c (-t)
    rw [neg_neg] at h
    rw [h]
    positivity

end PooledCost.PositiveSixth
