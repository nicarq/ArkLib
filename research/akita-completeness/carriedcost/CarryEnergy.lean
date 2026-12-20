import Mathlib

open Finset

namespace AkitaCarryEnergy

theorem remainderIdentity (x y d z : ℝ) (hz : z = x + 16 * y + 256 * d) :
    272 * (5 * z ^ 2 + 315 * (16 * y ^ 2 + x ^ 2) - 258048 * d ^ 2) =
      (17 * z + 63 * (x + 16 * y)) ^ 2 + 80640 * (x - y) ^ 2 := by
  subst z
  ring

theorem digit (x y d z : ℝ) (hz : z = x + 16 * y + 256 * d) :
    d ^ 2 ≤ 5 / 258048 * z ^ 2 + 5 / 4096 * (16 * y ^ 2 + x ^ 2) := by
  have h := remainderIdentity x y d z hz
  linarith [sq_nonneg (17 * z + 63 * (x + 16 * y)), sq_nonneg (x - y)]

theorem weighted {ι : Type*} [Fintype ι] (w x y d z : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, z i = x i + 16 * y i + 256 * d i) :
    ∑ i, w i * (d i) ^ 2 ≤
      5 / 258048 * ∑ i, w i * (z i) ^ 2 +
        5 / 4096 * (16 * ∑ i, w i * (y i) ^ 2 + ∑ i, w i * (x i) ^ 2) := by
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (digit _ _ _ _ (hz i)) (hw i)
  linarith

theorem centered (H Q M L U A B I Y X : ℝ)
    (hh : H ≤ 5 / 258048 * Q + 5 / 4096 * (16 * M + L))
    (hq : 5 / 258048 * Q ≤ 5 / 258048 * (54408 / 1000) * U + A + B + I)
    (hm : M = 9632 + Y) (hl : L ≤ 9856 + X) :
    H ≤ 6405 / 32 + 2267 / 2150400 * U + A + B + I + 5 / 4096 * (16 * Y + X) := by
  linarith

theorem normAllowance (m l f : ℝ) (hm : m ≤ f) (hl : l ≤ f) :
    5 / 4096 * (16 * m + l) ≤ 85 / 4096 * f := by
  linarith

end AkitaCarryEnergy
