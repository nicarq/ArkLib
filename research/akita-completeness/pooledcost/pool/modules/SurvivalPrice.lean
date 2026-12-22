import Pool.CycleScore

namespace PooledCost.CycleScore

variable {m n k : ℕ}

def increment (h : Prefix n) (i : Fin n) :=
  gamma / gap * multiplier h.xD * (proposal h i - credit h)

theorem upper_step (h : Prefix n) (hv : 7726610880 ≤ V h) (i : Fin n) :
    increment h i ≤ 99 / 8 := by
  have htop : proposal h i - credit h ≤ scale - (alpha + beta) * 7726610880 := by
    rw [sub_le_iff_le_add]
    refine (Absolute.proposal_cap h i).trans (max_le ?_ ?_) <;>
      simp only [allowance, credit, scale, alpha, beta] <;> linarith
  have hf := mul_le_mul_of_nonneg_left (RawCost.mult_limits h.xD).2
      (show 0 ≤ gamma / gap by norm_num [gamma, gap, scale, alpha])
  exact ((mul_le_mul_of_nonneg_left htop (RawCost.factor_nonneg h.xD)).trans
    (mul_le_mul_of_nonneg_right hf (by norm_num [scale, alpha, beta]))).trans
    (by norm_num [gamma, gap, scale, alpha, beta])

theorem drift (h : Prefix n) : response h = max (mean h.raw (increment h)) 0 := by
  have hf := RawCost.factor_nonneg h.xD
  have inc : mean h.raw (increment h) =
      gamma / gap * multiplier h.xD * (mean h.raw (proposal h) - credit h) := by
    unfold increment
    simp only [Independent.mean_scale, sub_eq_add_neg,
      Independent.mean_add, Independent.mean_const]
  rw [inc, response]
  rcases le_total (mean h.raw (proposal h) - credit h) 0 with hp | hp
  · rw [max_eq_right hp, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hf hp)]
  · rw [max_eq_left hp, max_eq_left (mul_nonneg hf hp)]

theorem response_walk (h : Prefix n) (w : Raw k) (s : Fin k → ℕ → ℚ) (N : ℕ)
    (z : Fin k → ℚ) (period : ∀ j i, s j (i+N+1) = s j i + z j)
    (rot : ∀ i, i < N+1 →
      mean w (fun j => max (least (s j) (i+1) N - s j i) 0) =
        mean w (fun j => max (least (s j) 1 N - s j 0) 0))
    (total : mean w z = ((N : ℚ)+1) * mean h.raw (increment h)) :
    response h ≤ mean w (fun j => max (least (s j) 1 N - s j 0) 0) := by
  rw [drift]
  have pos : (0 : ℚ) < N + 1 := by positivity
  apply max_le
  · apply le_of_mul_le_mul_left _ pos
    rw [average w s N z period rot, ← total]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (le_max_left _ _) (w.nonneg j)
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (w.nonneg j) (le_max_right _ _)

theorem raw_target (d : Reached m n) (p : Fin m → ℚ) (tail : ℚ)
    (quoted : ∀ j, response (d.history j) ≤ 99 / 8 * p j)
    (early : ∑ j, d.mass j * p j ≤ 1003291 / 10^6 * tail)
    (small : 10^9 * tail ≤ 8079) :
    10^9 * expected d ≤ 100309 := by
  have h : expected d ≤ 99 / 8 * ∑ j, d.mass j * p j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (quoted j) (d.nonneg j)]
  linarith only [h, early, small]

end PooledCost.CycleScore
