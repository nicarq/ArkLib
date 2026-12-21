import Pool.MarkMass

namespace PairedLanes

theorem weight_sum : (∑ x, weight x) = 224 := MarkUnion.total_weight

theorem total_mass : count (fun _ _ _ _ => true) = 224 ^ 4 := by
  simp only [count, ite_true, ← Finset.mul_sum, ← Finset.sum_mul, weight_sum]
  rfl

end PairedLanes
