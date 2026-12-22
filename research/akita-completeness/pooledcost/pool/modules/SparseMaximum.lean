import Pool.MissingEnergy
import Pool.ReachTail

namespace PooledCost.SparseMaximum

open Independent EventPlanes

variable {n : ℕ}

theorem single (l r m g z : ℚ) (cap : m ≤ 28672)
    (pay : (if 16971 < l + r + m then (1:ℚ) else 0) ≤ g + z) :
    l + r + m ≤
      16971 + 23733 * (g + z) + max (l-6016) 0 + max (r-6016) 0 := by
  split at pay
  · linarith only [cap, pay, le_max_left (l-6016) 0, le_max_left (r-6016) 0]
  · rename_i small
    linarith only [small, pay, le_max_right (l-6016) 0, le_max_right (r-6016) 0]

theorem average (w : Raw n) (l r m g z : Fin n → ℚ) (fee : ℚ)
    (cap : ∀ i, m i ≤ 28672)
    (pay : ∀ i, (if 16971 < l i + r i + m i then (1:ℚ) else 0) ≤ g i + z i)
    (first : mean w (fun i => max (l i-6016) 0) ≤ 4)
    (second : mean w (fun i => max (r i-6016) 0) ≤ 4)
    (budget : mean w z ≤ 3899691 / 10^9 + fee) :
    mean w (fun i => l i + r i + m i) ≤
      16979 + 23733 * (mean w g + fee + 3899691 / 10^9) := by
  have h := average_le w (fun i => single (l i) (r i) (m i) (g i) (z i) (cap i) (pay i))
  rw [mean_add, mean_add, mean_add, mean_add, mean_add, mean_scale, mean_add] at h
  rw [mean_const] at h
  rw [mean_add, mean_add]
  linarith only [h, first, second, budget]

theorem sparse (y p f : ℚ) (hy : 17347 ≤ y)
    (h : y ≤ 16979 + 23733 * (p + f + 3899691 / 10^9)) :
    116 / 10000 < p + f := by
  linarith only [h,hy]

theorem six (y p f : ℚ) (hy : 17651 ≤ y)
    (h : y ≤ 16979 + 23733 * (p + f + 3899691 / 10^9)) :
    244 / 10000 < p + f := by
  linarith only [h,hy]

end PooledCost.SparseMaximum
