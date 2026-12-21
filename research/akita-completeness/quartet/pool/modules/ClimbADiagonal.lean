import Pool.MarkAltMass

namespace PairedLanes.ClimbA

theorem fourth :
    (∑ a, weight a * weight a * weight a * weight a) = 1568 := by
  rw [Fintype.sum_prod_type]
  simp [weight, Fin.sum_univ_succ]

def diagonal (a b c d : Position) := a == b && a == c && a == d

theorem diagonal_count : count diagonal = 1568 := by
  simp only [count, diagonal, Bool.and_eq_true, beq_iff_eq, ite_and,
    MarkAlt.sum_gate, Finset.sum_ite_eq, Finset.mem_univ, ite_true, fourth]

end PairedLanes.ClimbA
