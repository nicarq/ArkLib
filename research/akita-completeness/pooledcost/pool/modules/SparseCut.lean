import Pool.GateTransfer

namespace PooledCost.SparseCut

variable {n r : ℕ}

def charge (h : Prefix n) (cost : Fin 512 → Fin r → ℚ) (i : Fin r) : ℚ :=
  ∑ j, (h.W j : ℚ) / 10^6 * cost j i

theorem mean_charge (h : Prefix n) (w : Raw r) (cost : Fin 512 → Fin r → ℚ)
    (profile : ∀ j, mean w (cost j) ≤ 1480) :
    mean w (charge h cost) ≤ credit h := by
  unfold mean charge credit V
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  have hk : 0 ≤ (h.W j : ℚ) / 10^6 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have he : ∑ i, w.mass i * ((h.W j : ℚ) / 10^6 * cost j i) =
      (h.W j : ℚ) / 10^6 * mean w (cost j) := by
    simp only [mean, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he]
  refine (mul_le_mul_of_nonneg_left (profile j) hk).trans (le_of_eq ?_)
  unfold beta
  ring

theorem at_history (h : Prefix n) (w : Raw r) (bill : Fin r → ℚ) (large : Fin r → Bool)
    (cost : Fin 512 → Fin r → ℚ) (floor : 7726610880 ≤ V h)
    (price : mean h.raw (proposal h) ≤ mean w bill)
    (cap : ∀ i, bill i ≤ scale - allowance h)
    (guard : ∀ i, large i = false → bill i ≤ charge h cost i)
    (nonneg : ∀ j i, 0 ≤ cost j i)
    (profile : ∀ j, mean w (cost j) ≤ 1480) :
    response h ≤ LocalPrice.slope * Mask.tail w large := by
  apply LocalPrice.raw_rate h w bill (fun _ => 0) (charge h cost) large 0
    (scale - allowance h) (credit h) price (mean_charge h w cost profile)
  · intro i hi
    exact ⟨by simpa using guard i hi, le_rfl⟩
  · intro i _
    apply (cap i).trans
    apply le_add_of_nonneg_right
    exact Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (nonneg j i)
  · simp
  · rw [sub_zero, allowance]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left floor (by norm_num [alpha])) scale

end PooledCost.SparseCut
