import Pool.ExceptionalWeight

namespace PairedLanes.ExceptionalPairs

def pair (a b : Position) : ℕ := if opposite a b then weight a * weight b else 0

theorem sum_pair (f : ℕ → ℕ) :
    (∑ a, ∑ b, pair a b * f (parity a)) = 832 * (f 0 + f 1) := by
  have row (a : Position) : (∑ b, pair a b) = weight a * (4 * weight a) := by
    rw [← opposite_weight, Finset.mul_sum]
    simp [pair, mul_ite]
  have orientations (g : Fin 16) :
      (∑ j : Fin 8, f (parity (g, j))) = 4 * (f 0 + f 1) := by
    simp [Fin.sum_univ_succ, parity]
    omega
  simp only [← Finset.sum_mul, row]
  rw [Fintype.sum_prod_type]
  let w (g : Fin 16) : ℕ := if g.val % 4 = 0 then 1 else 2
  change (∑ g, ∑ j : Fin 8, w g * (4 * w g) * f (parity (g, j))) = _
  simp only [← Finset.mul_sum, orientations, ← Finset.sum_mul]
  have groups : (∑ g, w g * (4 * w g)) = 208 := by simp [w, Fin.sum_univ_succ]
  rw [groups, ← Nat.mul_assoc]

end PairedLanes.ExceptionalPairs
