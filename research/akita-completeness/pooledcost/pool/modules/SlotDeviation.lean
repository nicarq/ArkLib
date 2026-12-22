import Pool.EventPlanes

namespace PooledCost.SlotDeviation

open Independent EventPlanes
variable {n : ℕ}

theorem price (w : Raw n) (x u : Fin n → ℚ) (a b σ e f : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < σ)
    (size : σ^2 ≤ 4*a*b) (hu : ∀ i, u i = 0 ∨ u i = 1)
    (hx : mean w x ≤ e) (he : 0 ≤ e) (hf : 0 ≤ f)
    (second : mean w (fun i => x i ^ 2) ≤ σ^2 + f) :
    mean w (fun i => u i * x i) ≤ (a-b)*mean w u + b + e + f/(4*σ) := by
  have hab : σ ≤ a+b := by nlinarith only [hs, ha, hb, size, sq_nonneg (a-b)]
  have h := average_le w fun i => second_point a b (x i) (u i) (hu i)
  rw [mean_add,mean_const,mean_scale,mean_add,mean_add,mean_scale,mean_scale,
    mean_add,mean_scale,mean_const] at h
  have h₁ : f ≤ 4*(a+b)*(f/(4*σ)) := by
    have hm := mul_le_mul_of_nonneg_right (show 4*σ ≤ 4*(a+b) by linarith)
      (div_nonneg hf (show 0 ≤ 4*σ by linarith))
    rwa [mul_div_cancel₀ _ (show 4*σ ≠ 0 by linarith)] at hm
  apply le_of_mul_le_mul_left _ (show 0 < 4*(a+b) by linarith)
  linarith only [h, h₁, second, size, mul_nonneg ha he, mul_le_mul_of_nonneg_left hx hb]

theorem any_high (w : Raw n) (x : Fin 16 → Fin n → ℚ)
    (u : Fin n → ℚ) (hu : ∀ i, u i = 0 ∨ (u i = 1 ∧ ∃ j, 6000 ≤ 4816 + x j i))
    (norm : ∀ j, mean w (fun i => x j i ^ 2) ≤ (676/1000)^2) :
    1000421/1000000 * (mean w u + 16 / 2^199) ≤ 5218/1000000000 := by
  have step (i : Fin n) : 1184^2 * u i ≤ ∑ j, x j i ^ 2 := by
    rcases hu i with h | ⟨h,j,hj⟩
    · rw [h, mul_zero]
      exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
    · rw [h, mul_one]
      exact le_trans (by nlinarith only [hj, sq_nonneg (x j i - 1184)] :
        (1184:ℚ)^2 ≤ x j i ^ 2)
        (Finset.single_le_sum (f := fun k => x k i ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ j))
  have bound := average_le w step
  rw [mean_scale] at bound
  have rhs : mean w (fun i => ∑ j, x j i ^ 2) ≤ 16 * (676/1000)^2 := by
    unfold mean
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa [mean] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => norm j)
  linarith only [bound, rhs]

end PooledCost.SlotDeviation
