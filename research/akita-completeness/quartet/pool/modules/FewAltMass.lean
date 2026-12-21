import Pool.MarkAltMass

namespace PairedLanes.FewAlt

open MarkAlt MarkUnion

theorem three_eq :
    count (fun a b c _ => a == b && a == c) = 179200 := by
  unfold count
  simp only [Bool.and_eq_true, beq_iff_eq, ite_and, sum_gate,
    ← Finset.mul_sum, total_weight, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_mul, cubes]
  rfl

theorem two_pairs :
    count (fun a b c d => a == b && c == d) = 173056 := by
  unfold count
  simp only [Bool.and_eq_true, beq_iff_eq, ite_and, sum_gate,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have regroup (x y : ℕ) : x * x * y * y = x * x * (y * y) := Nat.mul_assoc _ _ _
  simp only [regroup, ← Finset.mul_sum, squares, ← Finset.sum_mul]
  rfl

end PairedLanes.FewAlt
