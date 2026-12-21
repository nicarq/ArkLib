import Statement
import Pool.IndicatorAverage
import Pool.RawCost

namespace PooledCost.Independent

variable {n : ℕ}

theorem positive_part_transfer (h : Prefix n) (z : Fin n → ℚ) :
    mean h.raw (proposal h) ≤ mean h.raw (fun i => max (pooled h i - z i) 0) +
      mean h.raw (fun i => max (z i - allowance h) 0) := by
  rw [← mean_add]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h.raw.nonneg i)
  rw [RawCost.identity]
  refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  exact (sub_add_sub_cancel (pooled h i) (z i) (allowance h)).symm.le.trans
    (add_le_add (le_max_left _ _) (le_max_left _ _))

theorem indicator_charge (h : Prefix n) (z : Fin n → ℚ) (t : ℚ) (ht : 0 < t)
    (hcost : let p := mean h.raw (fun i => above (allowance h) (z i))
             t * p * (1 - p) ≤ 2 * ((allowance h - mean h.raw z) * p + credit h)) :
    max (mean h.raw (proposal h) - credit h) 0 ≤
      mean h.raw (fun i => max (pooled h i - z i) 0) + variance h.raw z / (2 * t) := by
  let p := mean h.raw (fun i => above (allowance h) (z i))
  have hsq : 0 ≤ mean h.raw (fun i =>
      (z i - mean h.raw z - t * (above (allowance h) (z i) - p)) ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h.raw.nonneg i) (sq_nonneg _)
  have hvar : 0 ≤ variance h.raw z :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h.raw.nonneg i) (sq_nonneg _)
  have htail : mean h.raw (fun i => max (z i - allowance h) 0) - credit h ≤
      variance h.raw z / (2 * t) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * t)).mpr
    dsimp only [p] at hsq
    linarith only [hsq, indicator_average h.raw z (allowance h) t,
      mul_le_mul_of_nonneg_left hcost ht.le]
  refine max_le ?_ (add_nonneg ?_ (div_nonneg hvar (by positivity)))
  · linarith only [htail, positive_part_transfer h z]
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (h.raw.nonneg i) (le_max_right _ _)

end PooledCost.Independent
