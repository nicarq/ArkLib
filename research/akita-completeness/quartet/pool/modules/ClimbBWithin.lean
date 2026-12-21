import Pool.ClimbBRows

namespace PairedLanes.ClimbB

open MarkAlt

def remaining (a b c d : Position) : Bool :=
  a.1 == d.1 && a != d && b != d && c != d

def withinRow (a b c d : Position) : Bool := fresh a b c && remaining a b c d

theorem remaining_sum (a b c : Position) (h : fresh a b c) :
    (∑ d, if remaining a b c d then weight d else 0) = 5 * weight a := by
  simp only [fresh, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨hab, hac⟩, ab⟩, ac⟩, bc⟩ := h
  have point (d : Position) :
      (if remaining a b c d then weight d else 0) + (if a = d then weight d else 0) +
        (if b = d then weight d else 0) + (if c = d then weight d else 0) =
        if a.1 = d.1 then weight d else 0 := by
    simp only [remaining, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    grind only
  have p := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => point d)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, row_sum] at p
  have hb : weight b = weight a := by simp only [weight, hab]
  have hc : weight c = weight a := by simp only [weight, hac]
  omega

theorem within_mass : count withinRow = 329280 := by
  have inner (a b c : Position) (u : ℕ) :
      (∑ d, if withinRow a b c d then u * weight d else 0) =
      if fresh a b c then u * (5 * weight a) else 0 := by
    by_cases h : fresh a b c
    · rw [← remaining_sum a b c h, Finset.mul_sum]
      simp [withinRow, h, mul_ite]
    · simp [withinRow, h]
  simp only [count, inner, fresh_sum]
  have group (x : ℕ) : x * x * x * (42 * (5 * x)) = x * x * x * x * (42 * 5) := by ac_rfl
  simp only [group, ← Finset.sum_mul, fourth]
  rfl

end PairedLanes.ClimbB
