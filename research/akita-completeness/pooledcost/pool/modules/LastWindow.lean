import Pool.SharedError

namespace PooledCost.LastWindow

open Independent EventPlanes

variable {m n : ℕ}

theorem event (w : Raw n) (x u : Fin n → ℚ) (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (size : 425^2 ≤ 4*a*b)
    (hu : ∀ i, u i = 0 ∨ u i = 1) :
    mean w (fun i => u i * x i) ≤
      (4+a-b)*mean w u + b +
      SharedError.extra (mean w x) (mean w (fun i => x i^2) - 157352) := by
  let μ := mean w x
  let ν := mean w (fun i => x i^2)
  let y := fun i => x i + (-μ)
  have hy : mean w y = 0 := by
    dsimp [y]
    rw [mean_add, mean_const]
    exact add_neg_cancel _
  have hν : mean w (fun i => y i ^ 2) = ν - μ^2 := by
    have hform : (fun i => y i ^ 2) =
        (fun i => x i^2 + (-2*μ)*x i + μ^2) := by
      funext i
      dsimp [y]
      ring
    rw [hform, mean_add, mean_const, mean_add, mean_scale]
    dsimp [ν, μ]
    ring
  let f := max (ν - 157352 - 23273) 0
  have hsize : mean w (fun i => y i^2) ≤ 425^2 + f := by
    rw [hν]
    linarith only [sq_nonneg μ, show ν - 157352 - 23273 ≤ f from le_max_left _ _]
  have ht := SlotDeviation.price w y u a b 425 0 f ha hb (by norm_num)
    size hu hy.le le_rfl (le_max_right _ _) hsize
  have hform : (fun i => u i * y i) = (fun i => u i * x i + (-μ)*u i) := by
    funext i
    dsimp [y]
    ring
  rw [hform, mean_add, mean_scale] at ht
  have hp : 0 ≤ mean w u := Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i)
    (by rcases hu i with h | h <;> norm_num [h])
  have hq : mean w u ≤ 1 := by
    rw [← mean_const w 1]
    exact average_le w fun i => by rcases hu i with h | h <;> norm_num [h]
  have hz : (μ-4)*mean w u ≤ max (μ-4) 0 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ 0) hp).trans
      (mul_le_of_le_one_right (le_max_right _ _) hq)
  change _ ≤ _ + (max (μ-4) 0 + f/1700)
  linarith only [ht,hz]

theorem universal (d : Reached m n) (e : Fin m → ℚ) (he : ∀ j, 0 ≤ e j)
    (price : ∀ j, let h := d.history j
      mean h.raw (pooled h) ≤ 8 * V h - 62000000000 + e j)
    (budget : ∑ j, d.mass j * e j ≤
      (5000000001/5000000000) * (145656343244+62000000000) +
      (scale+62000000000) * (216/10^12)) :
    10^9 * expected d ≤ 11816314924 := by
  have h : expected d ≤ gamma / gap * 5 *
      (scale - (alpha + beta) * 71750000000 + (alpha + beta) * (207656343410/8)) := by
    apply PooledColumns.integrate d (1/2) 8 _ _ (fun j => e j / 8)
    · norm_num
    · norm_num
    · norm_num [alpha,beta]
    · norm_num [alpha,scale]
    · norm_num [alpha,beta,scale]
    · exact fun j => div_nonneg (he j) (by norm_num)
    · intro j
      exact (price j).trans (le_of_eq (by dsimp [scale]; ring))
    · simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right budget (by norm_num : (0:ℚ) ≤ (8:ℚ)⁻¹)).trans
        (by norm_num [scale])
  exact (mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ 10^9 by norm_num)).trans
    (by norm_num [alpha,beta,gamma,gap,scale])

end PooledCost.LastWindow
