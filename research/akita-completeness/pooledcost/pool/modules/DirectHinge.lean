import Pool.DirectCentered

namespace PooledCost.DirectHinge

theorem pay (p q x g s a b : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : q ≤ a)
    (hg : 0 ≤ g) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (h : q ≤ p*(x+g+s)) :
    q ≤ p*(b+s) + min a (max (x-b) 0) + g := by
  simpa only [zero_add] using
    WholeImageScore.clip p q 0 x g s a b hp hp' hq le_rfl hg hs hb
      (by simpa only [add_zero] using h)

theorem endpoint (v z : ℝ)
    (hp : (3397*(998651/10^6-32543373/209715200)-2697)*v ≤
      (1000421/995000)*(z+750000*(306831/10^7)^4))
    (hz : z ≤ 1702120/10^9) :
    v ≤ DiscountBudget.limit 0 := by
  refine le_of_mul_le_mul_left (a := (3397*(998651/10^6-32543373/209715200)-2697)) ?_ ?_
  · refine hp.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hz _) ?_).trans ?_)
    all_goals norm_num [DiscountBudget.limit]
  · norm_num

theorem includeHigh (v : ℝ)
    (hp : (3397*(998651/10^6-32543373/209715200)-2865)*v ≤ 0) :
    v ≤ DiscountBudget.limit 0 := by
  have h : 0 < (3397*(998651/10^6-32543373/209715200)-2865:ℝ) := by norm_num
  have h' : v ≤ 0 := nonpos_of_mul_nonpos_right hp h
  exact h'.trans (by norm_num [DiscountBudget.limit])

end PooledCost.DirectHinge
