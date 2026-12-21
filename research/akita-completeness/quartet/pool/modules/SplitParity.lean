import Pool.TotalMass

namespace PairedLanes.SplitCount

theorem sum_parity (f : ℕ → ℕ) :
    ∑ x, weight x * f (parity x) = 112 * (f 0 + f 1) := by
  have orientations (g : Fin 16) :
      (∑ j : Fin 8, f (parity (g, j))) = 4 * (f 0 + f 1) := by
    simp [Fin.sum_univ_succ, parity]
    omega
  rw [Fintype.sum_prod_type]
  change (∑ g : Fin 16, ∑ j : Fin 8, (if g.val % 4 = 0 then 1 else 2) * f (parity (g, j))) = _
  simp only [← Finset.mul_sum, orientations, ← Finset.sum_mul]
  have groups : (∑ g : Fin 16, if g.val % 4 = 0 then 1 else 2 : ℕ) = 28 := by
    simp [Fin.sum_univ_succ]
  rw [groups, ← Nat.mul_assoc]

end PairedLanes.SplitCount
