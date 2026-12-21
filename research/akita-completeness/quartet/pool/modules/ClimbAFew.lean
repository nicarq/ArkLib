import Pool.ClimbAIncidence
import Pool.FewAltCover

namespace PairedLanes.ClimbA

theorem few_iff (a b c d : Position) : few a b c d ↔
    a = b ∧ a = c ∨ a = b ∧ a = d ∨ a = c ∧ a = d ∨ b = c ∧ b = d ∨
    a = b ∧ c = d ∨ a = c ∧ b = d ∨ a = d ∧ b = c := by
  constructor
  · intro h
    simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using
      FewAlt.cases_of_few a b c d h
  · have pair (x y : Position) : ({x,y} : Finset Position).card ≤ 2 := by
      by_cases h : x = y <;> simp [h]
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
      simp [few, pair]

theorem few_identity (a b c d : Position) :
    hit (few a b c d) + hit (diagonal a b c d) * 6 = triples a b c d + doubles a b c d := by
  simp only [hit, few_iff, triples, doubles, diagonal, Bool.and_eq_true, beq_iff_eq]
  grind only

theorem few_mass : count few = 1226560 := by
  have balance := congrArg total (funext fun a => funext fun b => funext fun c =>
    funext fun d => few_identity a b c d)
  simp only [add_total, times_total, of_event, triples_total, doubles_total,
    diagonal_count] at balance
  exact Nat.add_right_cancel (balance.trans (by rfl))

end PairedLanes.ClimbA
