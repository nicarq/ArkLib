module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace AkitaSparse

theorem sides_second (x a b : ℝ) :
    2 * (x + a + b) ^ 2 ≤ (x + 2 * a) ^ 2 + (x + 2 * b) ^ 2 := by
  linarith only [sq_nonneg (a - b)]

theorem sides_fourth (x a b : ℝ) :
    2 * (x + a + b) ^ 4 ≤ (x + 2 * a) ^ 4 + (x + 2 * b) ^ 4 := by
  have hs := mul_nonneg (sq_nonneg (x + a + b)) (sq_nonneg (a - b))
  linarith only [hs, sq_nonneg ((a - b) ^ 2)]

theorem four_blocks (a b c d : ℝ) :
    4 * (a * b * c * d) ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  linarith only [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2),
    sq_nonneg (a * b - c * d)]

theorem lift_two (x y e : ℝ) (he : 0 ≤ e) :
    (x * y + e) ^ 2 ≤ (x ^ 2 + e) * (y ^ 2 + e) := by
  linarith only [mul_nonneg he (sq_nonneg (x - y))]

theorem lift_three (x y z e : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (he : 0 ≤ e) :
    (x * y * z + e) ^ 3 ≤ (x ^ 3 + e) * (y ^ 3 + e) * (z ^ 3 + e) := by
  have am (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
    have hs := mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
      (add_nonneg (add_nonneg (sq_nonneg (a-b)) (sq_nonneg (b-c))) (sq_nonneg (c-a)))
    linarith only [hs]
  have h₁ := mul_le_mul_of_nonneg_right (am x y z hx hy hz) (sq_nonneg e)
  have h₂ := mul_le_mul_of_nonneg_right
    (am (x*y) (y*z) (z*x) (mul_nonneg hx hy) (mul_nonneg hy hz) (mul_nonneg hz hx)) he
  linarith only [h₁, h₂]

theorem lift_four (x y z w e : ℝ) (he : 0 ≤ e) :
    (x * y * z * w + e) ^ 4 ≤
      (x ^ 4 + e) * (y ^ 4 + e) * (z ^ 4 + e) * (w ^ 4 + e) := by
  have h := lift_two (x * y) (z * w) e he
  have left := lift_two (x ^ 2) (y ^ 2) e he
  have right := lift_two (z ^ 2) (w ^ 2) e he
  rw [← pow_mul, ← pow_mul, ← mul_pow] at left right
  have h₁ := pow_le_pow_left₀ (sq_nonneg _) h 2
  have h₂ := mul_le_mul left right (sq_nonneg _) ((sq_nonneg _).trans left)
  calc
    _ = ((x * y * (z * w) + e) ^ 2) ^ 2 := by ring
    _ ≤ _ := h₁
    _ = _ := mul_pow _ _ 2
    _ ≤ _ := h₂
    _ = _ := by ring

end AkitaSparse
