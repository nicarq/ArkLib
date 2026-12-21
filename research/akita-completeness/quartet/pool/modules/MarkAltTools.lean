import Pool.MarkMass

namespace PairedLanes.MarkAlt

abbrev Event := Position → Position → Position → Position → Bool

theorem count_union (f g : Event) :
    count (fun a b c d => f a b c d || g a b c d) ≤ count f + count g := by
  unfold count
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
  by_cases h : f a b c d <;> simp [h]

theorem swap12 (f : Event) :
    count (fun a b c d => f b a c d) = count f := by
  unfold count
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [Nat.mul_comm (weight a) (weight b)]

theorem swap23 (f : Event) :
    count (fun a b c d => f a c b d) = count f := by
  unfold count
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by
    rw [Nat.mul_right_comm (weight a) (weight b) (weight c)]

theorem swap34 (f : Event) :
    count (fun a b c d => f a b d c) = count f := by
  unfold count
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by
    rw [Nat.mul_right_comm (weight a * weight b) (weight c) (weight d)]

end PairedLanes.MarkAlt
