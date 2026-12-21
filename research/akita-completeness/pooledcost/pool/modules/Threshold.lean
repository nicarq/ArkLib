import Pool.Standalone
import Pool.ClimbTarget

namespace PooledCost.Referee

theorem monotone {k l : ℕ} (kl : k ≤ l) (hk : Goal k) : Goal l := by
  intro m n d z hz
  refine (hk d z hz).trans (Finset.sum_le_sum ?_)
  intro j _
  have v : 0 ≤ variance (d.history j).raw (z j) :=
    Finset.sum_nonneg fun i _ => mul_nonneg ((d.history j).raw.nonneg i) (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (d.nonneg j)
  unfold charge
  apply mul_le_mul_of_nonneg_left _ (RawCost.factor_nonneg _)
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (hz j).2.le)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr kl) (by norm_num)) v

theorem threshold (k : ℕ) : Goal k ↔ 225199389 ≤ k := by
  constructor
  · intro h
    by_contra! lt
    exact Isolated.impossible_of_le k (Nat.le_of_lt_succ lt) h
  · exact fun hk => monotone hk ClimbA.bound_225199389

end PooledCost.Referee
