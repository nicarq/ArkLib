import Normalized
import Mathlib.Tactic.Linarith

noncomputable section

namespace AkitaOriginal.Stock

theorem rotated_pair (d e p q : ℝ) :
    (d * p - e * q) ^ 2 + (e * p + d * q) ^ 2 = (d ^ 2 + e ^ 2) * (p ^ 2 + q ^ 2) := by
  ring

theorem weighted_rotation {I : Type} [Fintype I] (w u v : I → ℝ) (d e : ℝ) :
    (∑ i, w i * ((d * u i - e * v i) ^ 2 + (e * u i + d * v i) ^ 2)) =
      (d ^ 2 + e ^ 2) * ∑ i, w i * (u i ^ 2 + v i ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rotated_pair]
  ring

theorem pair_second_price (p v : ℝ) (h : p ^ 2 + (1 - p) ^ 2 ≤ 13 / 25) :
    (p ^ 2 + (1 - p) ^ 2) * ((1 + v ^ 4) / 2) + 2 * p * (1 - p) * v ^ 2 ≤
      13 / 25 * ((1 + v ^ 4) / 2) + 12 / 25 * v ^ 2 := by
  have a := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (1 - v ^ 2))
  linarith only [a]

end AkitaOriginal.Stock
