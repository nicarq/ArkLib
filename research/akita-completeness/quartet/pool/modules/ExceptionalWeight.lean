import Pool.MarkMass

namespace PairedLanes.ExceptionalPairs

theorem opposite_weight (a : Position) :
    (∑ b, if opposite a b then weight b else 0) = 4 * weight a := by
  let k : Fin 16 := ⟨(a.1.val + 8) % 16, by omega⟩
  have match_group (j : Fin 16) : (a.1.val + 8) % 16 = j.val ↔ k = j :=
    by rw [Fin.ext_iff]
  have match_weight (j : Fin 8) : weight (k, j) = weight a := by
    have hg : ((a.1.val + 8) % 16) % 4 = a.1.val % 4 := by omega
    simp only [weight, k, hg]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have row (j : Fin 8) :
      (∑ g : Fin 16, if opposite a (g, j) then weight (g, j) else 0) =
        if parity a = j.val % 2 then weight a else 0 := by
    have hj (g : Fin 16) : parity (g,j) = j.val % 2 := rfl
    by_cases he : parity a = j.val % 2 <;> simp [opposite, hj, he, match_group, match_weight]
  simp only [row]
  have cases_a : parity a = 0 ∨ parity a = 1 := by unfold parity; omega
  rcases cases_a with h | h <;> simp [h, Fin.sum_univ_succ] <;> omega

end PairedLanes.ExceptionalPairs
