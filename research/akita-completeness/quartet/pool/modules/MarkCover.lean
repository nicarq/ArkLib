import Pool.MarkMass

namespace PairedLanes.MarkUnion

theorem weight_le_two (x : Position) : weight x ≤ 2 := by
  unfold weight
  split <;> decide

theorem position_le {x y : Position} (h : x = y) : weight y ≤ atPosition x y := by
  simpa [atPosition, h] using weight_le_two y

theorem group_le {x y : Position} (h : x.1 = y.1) : weight y ≤ inGroup x y := by
  simpa [inGroup, h] using weight_le_two y

def cover (a b c d : Position) : ℕ :=
  weight a * atPosition a b * weight c * weight d +
  weight a * weight b * atPosition a c * weight d +
  weight a * weight b * weight c * atPosition a d +
  weight a * weight b * atPosition b c * weight d +
  weight a * weight b * weight c * atPosition b d +
  weight a * weight b * weight c * atPosition c d +
  weight a * inGroup a b * inGroup a c * weight d +
  weight a * inGroup a b * weight c * inGroup a d +
  weight a * weight b * inGroup a c * inGroup a d +
  weight a * weight b * inGroup b c * inGroup b d

theorem covered (a b c d : Position) :
    (if marked a b c d then weight a * weight b * weight c * weight d else 0) ≤
      cover a b c d := by
  split
  next h =>
    have extend {x y z : ℕ} (hx : weight b ≤ x) (hy : weight c ≤ y) (hz : weight d ≤ z) :
        weight a * weight b * weight c * weight d ≤ weight a * x * y * z :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hy) hz
    unfold cover
    simp only [marked, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ((((((hab | hac) | had) | hbc) | hbd) | hcd) | ⟨hab, hac | had⟩) |
      ⟨hcd, hca | hcb⟩
    · have := extend (position_le hab) le_rfl le_rfl
      omega
    · have := extend le_rfl (position_le hac) le_rfl
      omega
    · have := extend le_rfl le_rfl (position_le had)
      omega
    · have := extend le_rfl (position_le hbc) le_rfl
      omega
    · have := extend le_rfl le_rfl (position_le hbd)
      omega
    · have := extend le_rfl le_rfl (position_le hcd)
      omega
    · have := extend (group_le hab) (group_le hac) le_rfl
      omega
    · have := extend (group_le hab) le_rfl (group_le had)
      omega
    · have := extend le_rfl (group_le hca.symm) (group_le (hca.symm.trans hcd))
      omega
    · have := extend le_rfl (group_le hcb.symm) (group_le (hcb.symm.trans hcd))
      omega
  next => exact Nat.zero_le _

end PairedLanes.MarkUnion
