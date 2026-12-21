import Pool.ResponseCap

namespace PooledCost.Absolute

theorem response_cap {n : ℕ} (h : Prefix n) (hv : 7726610880 ≤ V h) :
    response h ≤ gamma / gap * 5 * (scale - (alpha + beta) * 7726610880) := by
  have hf : gamma / gap * multiplier h.xD ≤ gamma / gap * 5 :=
    mul_le_mul_of_nonneg_left (RawCost.mult_limits h.xD).2
      (by norm_num [gamma, gap, scale, alpha])
  apply mul_le_mul hf _ (le_max_right _ _) (by norm_num [gamma, gap, scale, alpha])
  apply max_le _ (by norm_num [scale, alpha, beta])
  rw [sub_le_iff_le_add]
  refine (mean_cap h).trans (max_le ?_ ?_) <;>
    simp only [allowance, credit, scale, alpha, beta] <;> linarith

end PooledCost.Absolute
