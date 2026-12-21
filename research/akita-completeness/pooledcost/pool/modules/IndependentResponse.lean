import Statement
import Pool.IndicatorCharge

namespace PooledCost.Independent

theorem response_bound {n : ℕ} (h : Prefix n) (z : Fin n → ℚ)
    (hz : mean h.raw z < allowance h) :
    response h ≤ charge 250000000 h z := by
  have hd := sub_pos.mpr hz
  have hc : 0 ≤ credit h :=
    mul_nonneg (by norm_num [beta]) (RawCost.V_nonneg h)
  unfold response charge
  apply mul_le_mul_of_nonneg_left _ (RawCost.factor_nonneg _)
  have hpart := indicator_charge h z (2 * (allowance h - mean h.raw z)) (by positivity)
  have hbound := hpart (by
    intro p
    linarith only [hc, mul_nonneg hd.le (sq_nonneg p)])
  refine hbound.trans_eq ?_
  congr 1
  rw [← mul_assoc, ← div_div]

  ring

theorem bound_250000000 : PooledCost.Goal 250000000 := by
  intro m n d z hz
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (response_bound (d.history j) (z j) (hz j).2) (d.nonneg j)

end PooledCost.Independent
