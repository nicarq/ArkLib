import Pool.ImageQuartic

namespace PooledCost.DirectCentered

theorem displacement (L M H S k B : ℝ) (hk : 50*k-49 ≤ L+M+H+S+B) :
    max (50*k-49-B-S-19264-1000) 0 ≤
      max (L+M-19264) 0 + max (H-1000) 0 := by
  apply max_le
  · linarith only [hk,le_max_left (L+M-19264) 0,le_max_left (H-1000) 0]
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem budget (v z : ℝ)
    (hp : (3397*(998651/10^6-32543373/209715200)-1920)*v ≤
      (1000421/995000)*(z+750000*(306831/10^7)^4))
    (hz : z ≤ 3079009673/10^9) :
    v ≤ PooledCost.DiscountBudget.limit 0 := by
  refine le_of_mul_le_mul_left (a := (3397*(998651/10^6-32543373/209715200)-1920)) ?_ ?_
  · refine hp.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hz _) ?_).trans ?_)
    all_goals norm_num [PooledCost.DiscountBudget.limit]
  · norm_num

theorem separate (r i : ℝ)
    (hr : r ≤ 2067529831/10^9+(79+16677+282965+14867808)/2^24)
    (hi : i ≤ 107424663/10^9) :
    r+i ≤ 3079009673/10^9 := by
  linarith

end PooledCost.DirectCentered
