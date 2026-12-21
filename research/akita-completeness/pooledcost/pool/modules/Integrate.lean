import Pool.RawCost

namespace PooledCost.Direct

theorem mean_split {n : ℕ} (h : Prefix n) (z : Fin n → ℚ) :
    mean h.raw (proposal h) ≤
      mean h.raw (fun i => max (pooled h i - z i) 0) +
      mean h.raw (fun i => max (z i - allowance h) 0) := by
  unfold mean
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only
  rw [RawCost.identity, ← mul_add]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (h.raw.nonneg i)
  · rw [← sub_add_sub_cancel (pooled h i) (z i) (allowance h)]
    exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem integrate (k : ℕ)
    (raw : ∀ {n : ℕ} (w : Raw n) (z : Fin n → ℚ) (a : ℚ),
      (∀ i, 0 ≤ z i) → mean w z < a →
      max (mean w (fun i => max (z i - a) 0) - 37 / 15000 * a) 0 ≤
        (k : ℚ) / 10 ^ 9 * variance w z / (a - mean w z)) : Goal k := by
  intro m n d z hz
  unfold expected
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (d.nonneg j)
  let h := d.history j
  unfold response charge
  rw [RawCost.credit_ratio]
  refine mul_le_mul_of_nonneg_left ?_ (RawCost.factor_nonneg h.xD)
  have bound := raw h.raw (z j) (allowance h) (hz j).1 (hz j).2
  refine (max_le ?_ ?_).trans (add_le_add le_rfl bound)
  · refine (sub_le_sub (mean_split h (z j)) le_rfl).trans ?_
    rw [add_sub_assoc]
    exact add_le_add le_rfl (le_max_left _ _)
  · exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (h.raw.nonneg i)
      (le_max_right _ _)) (le_max_right _ _)

end PooledCost.Direct
