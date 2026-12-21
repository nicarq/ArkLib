import Pool.MarkAltMass

namespace PairedLanes.ExceptionAlt

theorem sum_opposite (a : Position) :
    (∑ b, if opposite a b then weight b else 0) = 4 * weight a := by
  let g : Fin 16 := ⟨(a.1.val + 8) % 16, Nat.mod_lt _ (by decide)⟩
  have match_row (i : Fin 16) : (a.1.val + 8) % 16 = i.val ↔ g = i :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have same : g.val % 4 = a.1.val % 4 := by
    dsimp [g]
    omega
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [opposite, Bool.and_eq_true, beq_iff_eq, match_row, parity, weight, ite_and]
  have p : a.2.val % 2 = 0 ∨ a.2.val % 2 = 1 := by omega
  rcases p with h | h <;> by_cases w : a.1.val % 4 = 0 <;>
    simp [h, w, same, Fin.sum_univ_succ] <;> decide

theorem sum_pairs (f : ℕ → ℕ) :
    (∑ a, ∑ b, if opposite a b then weight a * weight b * f (parity a) else 0) =
      832 * (f 0 + f 1) := by
  have inner (a : Position) :
      (∑ b, if opposite a b then weight a * weight b * f (parity a) else 0) =
      weight a * (4 * weight a) * f (parity a) := by
    rw [← sum_opposite, Finset.mul_sum, Finset.sum_mul]
    simp [mul_ite, ite_mul]
  simp only [inner]
  rw [Fintype.sum_prod_type]
  have columns (i : Fin 16) : (∑ j : Fin 8, f (parity (i, j))) = 4 * (f 0 + f 1) := by
    simp [parity, Fin.sum_univ_succ]
    omega
  let w (i : Fin 16) : ℕ := if i.val % 4 = 0 then 1 else 2
  change (∑ i : Fin 16, ∑ j : Fin 8, w i * (4 * w i) * f (parity (i,j))) = _
  simp only [← Finset.mul_sum, columns, ← Finset.sum_mul]
  have rows : (∑ i : Fin 16, w i * (4 * w i)) = 208 := by
    simp [w, Fin.sum_univ_succ]
  rw [rows, ← Nat.mul_assoc]

end PairedLanes.ExceptionAlt
