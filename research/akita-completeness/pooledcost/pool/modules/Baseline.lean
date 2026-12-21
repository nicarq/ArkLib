import Pool.Quarter
import Pool.Integrate

namespace PooledCost.Direct

theorem bound_250000000 : Goal 250000000 := by
  apply integrate
  intro n w z a hz ha
  have hμ : 0 ≤ mean w z :=
    Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (hz i)
  have hc : 0 ≤ 37 / 15000 * a := mul_nonneg (by norm_num) (hμ.trans ha.le)
  have hp : 0 ≤ mean w (fun i => max (z i - a) 0) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (le_max_right _ _)
  refine (max_le (sub_le_self _ hc) hp).trans ?_
  apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
  norm_num
  linarith only [Variance.quarter w z a ha]

end PooledCost.Direct
