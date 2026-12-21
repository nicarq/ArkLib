import Pool.FewAltMass
import Pool.MarkAltTools

namespace PairedLanes.ClimbB

open MarkAlt

theorem fourth : (∑ a, weight a * weight a * weight a * weight a) = 1568 := by
  rw [Fintype.sum_prod_type]
  simp [weight, Fin.sum_univ_succ]

theorem four_eq : count (fun a b c d => a == b && a == c && a == d) = 1568 := by
  simp only [count, Bool.and_eq_true, beq_iff_eq, ite_and, sum_gate,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, fourth]

end PairedLanes.ClimbB
