import Statement
import Mathlib.Tactic.Linarith

namespace PooledCost.PairedQuartic

theorem paired (x a b v : ℚ) (hv : 0 ≤ v) :
    2 * (max ((max (x + a + b) 0) ^ 2 - v) 0) ^ 2 ≤
      ((x + 2 * a) ^ 2 - v) ^ 2 + ((x + 2 * b) ^ 2 - v) ^ 2 := by
  have h₀ := add_nonneg (sq_nonneg ((x + 2 * a) ^ 2 - v)) (sq_nonneg ((x + 2 * b) ^ 2 - v))
  rcases le_total (x + a + b) 0 with h | h
  · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0), max_eq_right (by linarith),
        zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact h₀
  rw [max_eq_left h]
  rcases le_total ((x + a + b) ^ 2 - v) 0 with hs | hs
  · rw [max_eq_right hs, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact h₀
  rw [max_eq_left hs]
  have k : 0 ≤ 3 * (x + a + b) ^ 2 - v := by linarith
  linarith only [mul_nonneg k (sq_nonneg (a - b)), sq_nonneg ((a - b) ^ 2)]

theorem price (x a b v onset t : ℚ) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (htop : t ≤ onset) (hon : onset ≤ x + a + b) (hw : v ≤ t ^ 2) :
    2 * (t ^ 2 - v) ^ 2 ≤
      ((x + 2 * a) ^ 2 - v) ^ 2 + ((x + 2 * b) ^ 2 - v) ^ 2 := by
  apply le_trans _ (paired x a b v hv)
  have hu : t ≤ max (x + a + b) 0 := (htop.trans hon).trans (le_max_left _ _)
  have h₁ := pow_le_pow_left₀ ht hu 2
  have h₂ : t ^ 2 - v ≤ max ((max (x + a + b) 0) ^ 2 - v) 0 :=
    le_trans (by linarith only [h₁]) (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hw) h₂ 2) (by norm_num)

end PooledCost.PairedQuartic
