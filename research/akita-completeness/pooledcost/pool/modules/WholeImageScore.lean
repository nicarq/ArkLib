import Pool.DiscountBudget

namespace PooledCost.WholeImageScore

theorem clip (p q x y g s a b : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : q ≤ a)
    (hx : 0 ≤ x) (hg : 0 ≤ g) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (h : q ≤ p*(y+x+g+s)) :
    q ≤ p*(b+s) + min a (x + max (y-b) 0) + g := by
  rcases le_total a (x + max (y-b) 0) with h' | h'
  · rw [min_eq_left h']
    linarith only [hq,hg,mul_nonneg hp (add_nonneg hb hs)]
  rw [min_eq_right h']
  have hz := mul_le_mul_of_nonneg_left (le_max_left (y-b) 0) hp
  have ht := mul_le_mul_of_nonneg_right hp'
    (add_nonneg (add_nonneg hx (le_max_right (y-b) 0)) hg)
  linarith only [h,hz,ht]

theorem budget (v z : ℝ)
    (hp : (3397*(998651/10^6-32543373/209715200)-2022371/1000)*v ≤
      (1000421/995000)*(z+750000*(306831/10^7)^4))
    (hz : z ≤ 2673569452/10^9) :
    v ≤ PooledCost.DiscountBudget.limit 0 := by
  refine le_of_mul_le_mul_left (a := (3397*(998651/10^6-32543373/209715200)-2022371/1000)) ?_ ?_
  · refine hp.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hz _) ?_).trans ?_)
    all_goals norm_num [PooledCost.DiscountBudget.limit]
  · norm_num

end PooledCost.WholeImageScore
