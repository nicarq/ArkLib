import Statement
import Pool.IndicatorAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PooledCost.WeightedTail

variable {n m : ℕ}

theorem mean_product_lower (w : Raw n) (f g : Fin n → ℚ)
    (s t : ℚ) (hs : 0 < s) (ht : 0 < t)
    (hf : mean w (fun i => f i ^ 2) ≤ s ^ 2)
    (hg : mean w (fun i => g i ^ 2) ≤ t ^ 2) :
    -(s * t) ≤ mean w (fun i => f i * g i) := by
  have h : 0 ≤ mean w (fun i => t ^ 2 * (f i ^ 2) +
      s ^ 2 * (g i ^ 2) + 2 * s * t * (f i * g i)) := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (w.nonneg i)
    linarith only [sq_nonneg (t * f i + s * g i)]
  rw [Independent.mean_add, Independent.mean_add, Independent.mean_scale,
      Independent.mean_scale, Independent.mean_scale] at h
  apply le_of_mul_le_mul_left _ (mul_pos hs ht)
  linarith only [h, mul_le_mul_of_nonneg_left hf (sq_nonneg t),
    mul_le_mul_of_nonneg_left hg (sq_nonneg s)]

def high (u : ℚ) : ℚ := 14 + 2424 / 1000000 * u + max (1286 / 1000000 * u - 104) 0
def rate : ℚ := 1480 * 1580 ^ 3 / (1600 ^ 4 * 480 ^ 3)
def slope : ℚ := 4 * rate * 655 ^ 3 * (371 / 100000)

theorem high_tangent (u : ℚ) : 1480 + slope * (u - 201000) ≤ rate * high u ^ 4 := by
  have hk : 371 / 100000 * u - 90 ≤ high u := by
    unfold high
    linarith only [le_max_left (1286 / 1000000 * u - 104) 0]
  have h := mul_nonneg (sq_nonneg (high u - 655))
    (add_nonneg (sq_nonneg (high u + 655)) (by norm_num : (0:ℚ) ≤ 2 * 655 ^ 2))
  norm_num [slope, rate]
  linarith only [h, hk]

theorem point (W U : Fin m → ℚ) (T : ℚ) (hw : ∀ j, 0 ≤ W j)
    (hW : ∑ j, W j ≤ 850 * 10 ^ 9)
    (hT : ∑ j, W j * (rate * high (U j) ^ 4) ≤ (∑ j, W j) * T) :
    slope * (∑ j, W j * (U j - 201000)) ≤
      (850 * 10 ^ 9) * max (T - 1480) 0 := by
  have ht : ∑ j, (1480 * W j + slope * (W j * (U j - 201000))) ≤
      ∑ j, W j * (rate * high (U j) ^ 4) := by
    apply Finset.sum_le_sum
    intro j _
    linarith only [mul_le_mul_of_nonneg_left (high_tangent (U j)) (hw j)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at ht
  have h0 : 0 ≤ ∑ j, W j := Finset.sum_nonneg fun j _ => hw j
  linarith only [ht, hT, mul_le_mul_of_nonneg_left (le_max_left (T - 1480) 0) h0,
    mul_le_mul_of_nonneg_right hW (le_max_right (T - 1480) 0)]

theorem excess (w : Raw n) (W U : Fin n → Fin m → ℚ) (T : Fin n → ℚ)
    (hw : ∀ i j, 0 ≤ W i j) (hW : ∀ i, ∑ j, W i j ≤ 850 * 10 ^ 9)
    (hT : ∀ i, ∑ j, W i j * (rate * high (U i j) ^ 4) ≤ (∑ j, W i j) * T i)
    (hU : 448 * 10 ^ 12 ≤ mean w (fun i => ∑ j, W i j * (U i j - 201000))) :
    17 < mean w (fun i => max (T i - 1480) 0) := by
  have h : mean w (fun i => slope * (∑ j, W i j * (U i j - 201000))) ≤
      mean w (fun i => (850 * 10 ^ 9) * max (T i - 1480) 0) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (point (W i) (U i) (T i) (hw i) (hW i) (hT i)) (w.nonneg i)
  rw [Independent.mean_scale, Independent.mean_scale] at h
  norm_num [slope, rate] at h
  linarith only [h, hU]

end PooledCost.WeightedTail
