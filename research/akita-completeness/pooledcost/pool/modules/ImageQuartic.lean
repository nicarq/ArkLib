import Pool.WholeImageScore

namespace PooledCost.ImageQuartic

theorem budget (v z : ℝ)
    (hp : (3397*(998651/10^6-32543373/209715200)-2025)*v ≤
      (1000421/995000)*(z+750000*(306831/10^7)^4))
    (hz : z ≤ 2663157301/10^9) :
    v ≤ PooledCost.DiscountBudget.limit 0 := by
  refine le_of_mul_le_mul_left (a := (3397*(998651/10^6-32543373/209715200)-2025)) ?_ ?_
  · refine hp.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hz _) ?_).trans ?_)
    all_goals norm_num [PooledCost.DiscountBudget.limit]
  · norm_num

theorem split (u v w : ℝ) (hu : 0 ≤ u) (hv : v ≤ w) :
    min 3397 (u + max (v-2025) 0) ≤
      min 3397 u + min 3397 (max (w-2025) 0) := by
  rcases le_total 3397 u with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right
      (le_min (by norm_num) (le_max_right _ _)))
  rw [min_eq_right h]
  rcases le_total 3397 (max (w-2025) 0) with hh | hh
  · rw [min_eq_left hh]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left hu)
  rw [min_eq_right hh]
  exact (min_le_right _ _).trans
    (add_le_add_right (max_le_max (sub_le_sub_right hv 2025) le_rfl) _)

theorem allocation (r i : ℝ)
    (hr : r ≤ 2040629241/10^9+(79+16625+286085+15024502)/2^25)
    (hi : i ≤ 165739192/10^9) :
    r+i ≤ 2663157301/10^9 := by
  linarith

end PooledCost.ImageQuartic
