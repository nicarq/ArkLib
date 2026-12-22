import Pool.IndicatorAverage

namespace PooledCost.ColexOffset

variable {n d : ℕ}

theorem affine_average (w : Raw n) (f : Fin n → ℚ) (x : Fin d → Fin n → ℚ)
    (a b : Fin d → ℚ) (c : ℚ)
    (pos : ∀ j, 0 ≤ a j)
    (support : ∀ i, f i ≤ c + ∑ j, a j * x j i)
    (bounds : ∀ j, mean w (x j) ≤ b j) :
    mean w f ≤ c + ∑ j, a j * b j := by
  calc
    _ ≤ mean w (fun i => c + ∑ j, a j * x j i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (support i) (w.nonneg i)
    _ = c + ∑ j, mean w (fun i => a j * x j i) := by
      rw [Independent.mean_add, Independent.mean_const]
      simp only [mean, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro j _
      rw [Independent.mean_scale]
      exact mul_le_mul_of_nonneg_left (bounds j) (pos j)

theorem fixed_offset (w : Raw n) (p : Fin n → Bool)
    (loss omitted : Fin d → Fin n → ℚ) (base : Bool → Fin d → ℚ)
    (slope budget : Fin d → ℚ) (cap : ℚ)
    (pos : ∀ j, 0 ≤ slope j)
    (common : ∀ t, ∑ j, base t j ≤ cap)
    (line : ∀ j i, loss j i ≤ base (p i) j + slope j * omitted j i)
    (count : ∀ j, mean w (omitted j) ≤ budget j) :
    mean w (fun i => ∑ j, loss j i) ≤ cap + ∑ j, slope j * budget j := by
  apply affine_average _ _ _ _ _ _ pos _ count
  intro i
  refine le_trans (Finset.sum_le_sum fun j _ => line j i) ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add_left (common (p i)) _

theorem restricted_power (w : Raw n) (weight f x : Fin n → ℚ)
    (a b : Fin d → ℚ) (c : ℚ)
    (pos : ∀ j, 0 ≤ a j)
    (guard : ∀ i, weight i ≤ 1)
    (nonneg : ∀ i, 0 ≤ f i)
    (majorant : ∀ i, f i ≤ c + ∑ j, a j * x i ^ (j.val+1))
    (moments : ∀ j, mean w (fun i => x i ^ (j.val+1)) ≤ b j) :
    mean w (fun i => weight i * f i) ≤ c + ∑ j, a j * b j := by
  apply affine_average w _ (fun j i => x i ^ (j.val+1)) _ _ _ pos _ moments
  exact fun i => le_trans (mul_le_of_le_one_left (nonneg i) (guard i)) (majorant i)

end PooledCost.ColexOffset
