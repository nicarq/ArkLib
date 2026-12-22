import Pool.NarrowEnergy

namespace PooledCost.TwoDigitProjection

variable {m n k : ℕ}

def kernel (x y : ℚ) : ℚ := (224 * x - 4640) * (224 * y - 4640)

theorem same_plane (w : Raw n) (x : Fin n → ℚ) :
    mean w (fun i => mean w (fun j => kernel (x i) (x j))) =
      (224 * mean w x - 4640)^2 := by
  let f := fun i => 224 * x i - 4640
  have h : mean w f = 224 * mean w x - 4640 := by
    unfold mean
    dsimp [f]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w.total, one_mul]
    rw [Finset.mul_sum]
    exact congrArg (· - 4640) (Finset.sum_congr rfl fun i _ => by ring)
  have hmul (i : Fin n) : mean w (fun j => kernel (x i) (x j)) = f i * mean w f := by
    unfold mean
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold kernel; dsimp [f]; ring
  rw [← h, pow_two]
  unfold mean
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  exact congrArg (w.mass i * ·) (hmul i)

theorem variation (p q t : Fin k → ℚ)
    (h : ∑ i, p i = ∑ i, q i)
    (lower : ∀ i, -44989440 ≤ t i)
    (upper : ∀ i, t i ≤ 94012416) :
    ∑ i, p i * t i ≤ ∑ i, q i * t i + 139001856 * ∑ i, max (p i - q i) 0 := by
  have z : ∑ i, (p i - q i) * (-44989440) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, h, sub_self, zero_mul]
  conv_rhs =>
    rw [← add_zero ((∑ i, q i * t i) + 139001856 * ∑ i, max (p i - q i) 0)]
    arg 2
    rw [← z]
  rw [Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have ht := sub_nonneg.mpr (lower i)
  have ha := mul_le_mul_of_nonneg_right (le_max_left (p i - q i) 0) ht
  have hb := mul_le_mul_of_nonneg_left (upper i) (le_max_right (p i - q i) 0)
  linarith only [ha,hb]

theorem pooled (d : Reached m n) (a r : Fin m → ℚ)
    (p q t : Fin k → ℚ)
    (h : ∑ i, p i = ∑ i, q i)
    (lower : ∀ i, -44989440 ≤ t i)
    (upper : ∀ i, t i ≤ 94012416)
    (grid : ∑ i, q i * t i ≤ 188328)
    (tv : ∑ i, max (p i - q i) 0 ≤ 2250 / 10^6)
    (hx : ∀ j, ResidualProjection.residual (d.history j).xD (a j) (r j))
    (ha : ∑ j, d.mass j * a j ≤ 1736226 / 1000000000)
    (hr : ∑ j, d.mass j * r j ≤ 1000421 / 10^6 * 992 * 375 * ∑ i, p i * t i) :
    ∑ j, d.mass j * multiplier (d.history j).xD ≤ 3962484074 / 10^9 := by
  have v := variation p q t h lower upper
  have b : ∑ j, d.mass j * r j ≤ 186481044954 := by linarith only [v,grid,tv,hr]
  refine (ResidualProjection.average d a r _ hx ha b).trans ?_
  norm_num [ResidualProjection.coefficient, ResidualProjection.reserve,
    ResidualProjection.knownWeight, ImageReserve.baseline, ImageReserve.rate,
    gamma, beta, scale, gap, alpha]

end PooledCost.TwoDigitProjection
