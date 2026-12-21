import Pool.SquareCharge

namespace PooledCost.SquareCharge

variable {n : ℕ}

theorem conditional_budget (h : Prefix n) (target : ℚ)
    (ht : 0 < credit h + target)
    (hm : mean h.raw (pooled h) ≤ allowance h + credit h + target)
    (hv : variance h.raw (pooled h) ≤
      4 * (credit h + target) * (allowance h + credit h + target - mean h.raw (pooled h))) :
    mean h.raw (proposal h) ≤ credit h + target := by
  let l := allowance h - mean h.raw (pooled h) + 2 * (credit h + target)
  have pos : 0 < 4 * l := by unfold l; linarith
  apply le_of_mul_le_mul_left _ pos
  refine (inequality h l).trans ?_
  refine (add_le_add_left hv _).trans ?_
  unfold l
  exact le_of_eq (by ring)

theorem target (h : Prefix n) (t : ℚ)
    (hc : 0 < credit h) (ht : 0 ≤ t)
    (hm : mean h.raw (pooled h) ≤ allowance h + credit h + t)
    (hv : variance h.raw (pooled h) ≤
      4 * (credit h + t) * (allowance h + credit h + t - mean h.raw (pooled h))) :
    response h ≤ gamma / gap * multiplier h.xD * t := by
  exact mul_le_mul_of_nonneg_left
    (max_le (sub_le_iff_le_add'.mpr (conditional_budget h t (add_pos_of_pos_of_nonneg hc ht) hm hv)) ht)
    (RawCost.factor_nonneg _)

theorem zero_cost (h : Prefix n) (hc : 0 < credit h)
    (hv : variance h.raw (pooled h) ≤
      4 * credit h * (allowance h + credit h - mean h.raw (pooled h))) :
    response h = 0 := by
  have hn : 0 ≤ variance h.raw (pooled h) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h.raw.nonneg i) (sq_nonneg _)
  have hm : mean h.raw (pooled h) ≤ allowance h + credit h := by
    by_contra! ha
    exact (not_lt_of_ge (le_trans hn hv))
      (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr ha))
  have hraw := conditional_budget h 0 (by simpa using hc) (by simpa using hm) (by simpa using hv)
  rw [add_zero] at hraw
  rw [response, max_eq_right (sub_nonpos.mpr hraw), mul_zero]

end PooledCost.SquareCharge
