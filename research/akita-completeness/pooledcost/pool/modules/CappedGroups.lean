import Pool.FractionalPrice

namespace PooledCost.CappedGroups

theorem identity (x t : ℚ) : max (x-t) 0 = x-t+max (t-x) 0 := by
  rcases le_total x t with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero]

theorem interpolation (x a b t w : ℚ)
    (first : 0 ≤ w) (second : w ≤ 1) (average : x = w*a + (1-w)*b) :
    max (t-x) 0 ≤ w*max (t-a) 0 + (1-w)*max (t-b) 0 := by
  have u := sub_nonneg.mpr second
  apply max_le
  · linarith only [average, mul_le_mul_of_nonneg_left (le_max_left (t-a) 0) first,
      mul_le_mul_of_nonneg_left (le_max_left (t-b) 0) u]
  exact add_nonneg (mul_nonneg first (le_max_right _ _)) (mul_nonneg u (le_max_right _ _))

theorem hinge (v e x t h : ℚ)
    (bound : x ≤ v+e) (pos : 0 ≤ e)
    (square : 0 ≤ h) (line : v-t ≤ h) :
    max (x-t) 0 ≤ h + e :=
  max_le (by linarith only [line, bound]) (add_nonneg square pos)

theorem subset {n : ℕ} (x t : Fin n → ℚ) (s : Finset (Fin n)) (m c k : ℚ)
    (hm : 0 < m)
    (budget : m*(∑ i, max (x i - t i) 0) ≤ k)
    (cutoff : (∑ i ∈ s, min (x i) (t i)) + 1/m ≤ c) :
    1 + m*((∑ i ∈ s, x i) - c) ≤ k := by
  have a : (∑ i ∈ s, (x i - min (x i) (t i))) ≤ ∑ i, max (x i - t i) 0 := by
    refine le_trans (b := ∑ i ∈ s, max (x i - t i) 0) (Finset.sum_le_sum ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun _ _ _ => le_max_right _ _))
    intro i _
    rcases le_total (x i) (t i) with h | h
    · rw [min_eq_left h, sub_self]
      exact le_max_right _ _
    rw [min_eq_right h]
    exact le_max_left _ _
  rw [Finset.sum_sub_distrib] at a
  have b := mul_le_mul_of_nonneg_left cutoff hm.le
  rw [mul_add, mul_div_cancel₀ _ hm.ne'] at b
  linarith only [b, budget, mul_le_mul_of_nonneg_left a hm.le]

theorem price (joint k z : ℚ) (fee : 10^9*k ≤ 208194)
    (bound : joint ≤ 2307/10^9+k+200/199*(1/65536+1000421/10^6*z)) :
    10^9*joint ≤ 225837 + 10^9*(1000421/995000)*z := by
  linarith only [fee,bound]

theorem sufficient (joint k z : ℚ) (fee : 10^9*k ≤ 208194)
    (bound : joint ≤ 2307/10^9+k+200/199*(1/65536+1000421/10^6*z))
    (remaining : 10^9*z ≤ 3753712) :
    joint ≤ 1/250 := by
  linarith only [fee,bound,remaining]

end PooledCost.CappedGroups
