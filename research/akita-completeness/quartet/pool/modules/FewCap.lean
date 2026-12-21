import Pool.MarkCover
import Pool.FewAltCover

namespace PairedLanes

open MarkUnion

namespace FewCover

def charge (a b c d : Position) : ℕ :=
  weight a * atPosition a b * atPosition a c * weight d +
  weight a * atPosition a b * weight c * atPosition a d +
  weight a * weight b * atPosition a c * atPosition a d +
  weight a * weight b * atPosition b c * atPosition b d +
  weight a * atPosition a b * weight c * atPosition c d +
  weight a * weight b * atPosition a c * atPosition b d +
  weight a * weight b * atPosition b c * atPosition a d

theorem charged (a b c d : Position) :
    (if few a b c d then weight a * weight b * weight c * weight d else 0) ≤
      charge a b c d := by
  split
  next h =>
    have parts := FewAlt.cases_of_few a b c d h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at parts
    have bound {x y z : ℕ} (hx : weight b ≤ x) (hy : weight c ≤ y) (hz : weight d ≤ z) :
        weight a * weight b * weight c * weight d ≤ weight a * x * y * z :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hy) hz
    unfold charge
    rcases parts with (((((⟨ab, ac⟩ | ⟨ab, ad⟩) | ⟨ac, ad⟩) | ⟨bc, bd⟩) | ⟨ab, cd⟩) |
      ⟨ac, bd⟩) | ⟨ad, bc⟩
    · have := bound (position_le ab) (position_le ac) le_rfl
      omega
    · have := bound (position_le ab) le_rfl (position_le ad)
      omega
    · have := bound le_rfl (position_le ac) (position_le ad)
      omega
    · have := bound le_rfl (position_le bc) (position_le bd)
      omega
    · have := bound (position_le ab) le_rfl (position_le cd)
      omega
    · have := bound le_rfl (position_le ac) (position_le bd)
      omega
    · have := bound le_rfl (position_le bc) (position_le ad)
      omega
  next => exact Nat.zero_le _

theorem sum_charge :
    (∑ a, ∑ b, ∑ c, ∑ d, charge a b c d) = 7 * 224 ^ 2 * 2 ^ 2 := by
  simp only [charge, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_atPosition, total_weight]
  decide

end FewCover

theorem few_cap : count few ≤ 1404928 := by
  change count few ≤ 7 * 224 ^ 2 * 2 ^ 2
  rw [← FewCover.sum_charge]
  unfold count
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => FewCover.charged a b c d

end PairedLanes
