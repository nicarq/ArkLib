import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace PooledCost.RetryIntervals

open Real

theorem supporting (p z : ℝ) (hp : 0 < p) (hz : 0 < z) :
    p * (log z - log p) ≤ z - p := by
  have h := log_le_sub_one_of_pos (div_pos hz hp)
  rw [log_div hz.ne' hp.ne'] at h
  have t := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul (z / p), div_mul_cancel₀ z hp.ne'] at t
  linarith only [t]

theorem endpoints (l u p g h d : ℝ)
    (lo : 0 < l) (less : l < u) (left : l ≤ p) (right : p ≤ u) (posg : 0 ≤ g)
    (x : l * h ≤ d + g * log l) (y : u * h ≤ d + g * log u) :
    p * h ≤ d + g * log p := by
  have pos := lt_of_lt_of_le lo left
  have a := mul_le_mul_of_nonneg_left (supporting p l pos lo)
    (mul_nonneg posg (sub_nonneg.mpr right))
  have b := mul_le_mul_of_nonneg_left (supporting p u pos (lt_trans lo less))
    (mul_nonneg posg (sub_nonneg.mpr left))
  have c := mul_le_mul_of_nonneg_left x (mul_nonneg pos.le (sub_nonneg.mpr right))
  have e := mul_le_mul_of_nonneg_left y (mul_nonneg pos.le (sub_nonneg.mpr left))
  apply le_of_mul_le_mul_left _ (mul_pos pos (sub_pos.mpr less))
  linarith only [a,b,c,e]

theorem combine (p δ outside cost unit : ℝ) (pos : 0 < unit)
    (out : p ≤ δ + outside) (base : 0 ≤ δ) (pay : 0 ≤ cost)
    (test : δ < p → p * unit ≤ cost) :
    p ≤ δ + min outside (cost / unit) := by
  rw [min_def]
  split
  · exact out
  rcases le_or_gt p δ with h | h
  · exact le_add_of_le_of_nonneg h (div_nonneg pay pos.le)
  exact le_add_of_nonneg_of_le base ((le_div_iff₀ pos).mpr (test h))

end PooledCost.RetryIntervals
