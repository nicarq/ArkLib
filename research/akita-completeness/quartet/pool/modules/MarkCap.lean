import Pool.MarkCover

namespace PairedLanes

open MarkUnion

theorem MarkUnion.sum_cover :
    (∑ a, ∑ b, ∑ c, ∑ d, cover a b c d) = 186253312 := by
  simp only [cover, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_atPosition, sum_inGroup, total_weight]
  decide

theorem marked_cap : count marked ≤ 186253312 := by
  rw [← sum_cover]
  unfold count
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => covered a b c d

end PairedLanes
