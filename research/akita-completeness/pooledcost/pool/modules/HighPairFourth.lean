import Pool.ColumnRetry
import Pool.WeightedTail

namespace PooledCost.HighPairFourth

open Independent EventPlanes

variable {n : ℕ}

theorem projection (H c d x : ℚ) (cover : H ≤ c + d + x) :
    max (H - c) 0 ^ 4 ≤ x ^ 4 + (-4) * (-(x ^ 2) * (d * x)) +
      6 * (d * x)^2 + 4 * (d ^ 3 * x) + d ^ 4 := by
  apply le_trans (b := (d + x)^4)
  · rcases le_total (H - c) 0 with hl | hl
    · rw [max_eq_right hl, zero_pow (by decide : 4 ≠ 0)]
      rw [show 4 = 2 * 2 by decide, pow_mul]
      exact sq_nonneg _
    rw [max_eq_left hl]
    exact pow_le_pow_left₀ hl (by linarith only [cover]) _
  · exact le_of_eq (by ring)

theorem shifted (w : Raw n) (H d x : Fin n → ℚ) (c k b a : ℚ)
    (hk : 0 < k) (hb : 0 < b)
    (cover : ∀ i, H i ≤ c + d i + x i)
    (center : mean w (fun i => d i ^ 3 * x i) = 0)
    (f : mean w (fun i => x i ^ 4) ≤ k ^ 4)
    (cross : mean w (fun i => (d i * x i) ^ 2) ≤ b ^ 2)
    (shift : mean w (fun i => d i ^ 4) ≤ a ^ 4) :
    mean w (fun i => max (H i - c) 0 ^ 4) ≤ k ^ 4 + 4 * k ^ 2 * b + 6 * b ^ 2 + a ^ 4 := by
  have fx : mean w (fun i => (-(x i ^ 2))^2) ≤ (k^2)^2 := by
    simpa only [neg_sq, ← pow_mul] using f
  have prod := WeightedTail.mean_product_lower w (fun i => -(x i ^ 2))
    (fun i => d i * x i) (k^2) b (pow_pos hk _) hb fx cross
  have h := average_le w fun i => projection (H i) c (d i) (x i) (cover i)
  simp only [mean_add, mean_scale] at h
  linarith only [center, f, cross, shift, prod, h]

theorem at_966 (w : Raw n) (H d x : Fin n → ℚ)
    (cover : ∀ i, H i ≤ 966 + d i + x i)
    (center : mean w (fun i => d i ^ 3 * x i) = 0)
    (f : mean w (fun i => x i ^ 4) ≤ 510 ^ 4)
    (cross : mean w (fun i => (d i * x i)^2) ≤ (282*222)^2)
    (shift : mean w (fun i => d i ^ 4) ≤ 222 ^ 4) :
    mean w (fun i => max (H i - 966) 0 ^ 4) ≤ 632 ^ 4 := by
  exact (shifted w H d x 966 510 (282*222) 222 (by norm_num) (by norm_num)
    cover center f cross shift).trans (by norm_num)

end PooledCost.HighPairFourth
