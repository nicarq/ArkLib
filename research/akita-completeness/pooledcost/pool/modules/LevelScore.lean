import Pool.SplitScore

namespace PooledCost.LevelScore

variable {n : ℕ}

theorem balance (p x : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    max (x - p) 0 ≤ (1 - p) * x ∧
    (1 - p) * x^2 ≤ max (x - p) 0 + (1 - p) * p^2 := by
  constructor
  · exact max_le (by linarith [mul_nonneg hp (sub_nonneg.mpr hx')])
      (mul_nonneg (sub_nonneg.mpr hp') hx)
  rcases le_total x p with h | h
  · have hz : x^2 ≤ p^2 := by linarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hp hx)]
    exact (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hp')).trans
      (le_add_of_nonneg_left (le_max_right _ _))
  have hc : (1 - p) * (x + p) ≤ 1 := by
    linarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hx'), sq_nonneg p]
  linarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h), le_max_left (x - p) 0]

theorem adjust (w : Raw n) (B C : Fin n → ℚ) (q : ℚ) (hq : 0 < q) :
    q * mean w (fun i => B i - C i / q) = q * mean w B - mean w C := by
  have h : ∀ i, q * (B i - C i / q) = q * B i - C i := by
    intro i
    rw [mul_sub, mul_div_cancel₀ _ hq.ne']
  rw [← Independent.mean_scale]
  simp only [h, mean, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem second (w : Raw n) (B C : Fin n → ℚ) (q : ℚ) (hq : 0 < q)
    (hb : ∀ i, 0 ≤ B i) (hc : ∀ i, 0 ≤ C i) :
    q * mean w (fun i => (B i - C i / q)^2) ≤
      q * mean w (fun i => (B i)^2) + mean w (fun i => (C i)^2) / q := by
  rw [div_eq_mul_inv (mean w (fun i => (C i)^2))]
  simp only [mean, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : (B i - C i / q)^2 ≤ (B i)^2 + (C i / q)^2 := by
    linarith [mul_nonneg (hb i) (div_nonneg (hc i) hq.le)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (w.nonneg i)) hq.le).trans ?_
  apply le_of_eq
  rw [← div_eq_mul_inv]
  rw [div_pow, mul_add, mul_add, ← mul_div_assoc, ← mul_div_assoc, sq q]
  congr 1
  exact mul_div_mul_left _ _ hq.ne'

theorem telescope (N : ℕ) (q H cost : ℕ → ℚ)
    (hq : ∑ j ∈ Finset.range N, q j = 1)
    (hc : ∀ j, j < N → q j * cost j = q j * H 0 - (H j - H (j+1))) :
    ∑ j ∈ Finset.range N, q j * cost j = H N := by
  have hs : ∀ k : ℕ, ∑ j ∈ Finset.range k, (H j - H (j+1)) = H 0 - H k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Finset.sum_congr rfl (fun j hj => hc j (Finset.mem_range.mp hj)),
    Finset.sum_sub_distrib, ← Finset.sum_mul, hq, hs]
  ring

end PooledCost.LevelScore
