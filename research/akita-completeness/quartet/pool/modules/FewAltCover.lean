import Statement

namespace PairedLanes.FewAlt

theorem third {s : Finset Position} (h : s.card ≤ 2) {x y z : Position}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) : x = y ∨ x = z ∨ y = z := by
  have sub : ({x, y, z} : Finset Position) ⊆ s := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hcard := (Finset.card_le_card sub).trans h
  by_cases hxy : x = y
  · exact Or.inl hxy
  by_cases hxz : x = z
  · exact Or.inr (Or.inl hxz)
  by_cases hyz : y = z
  · exact Or.inr (Or.inr hyz)
  simp [hxy, hxz, hyz] at hcard

theorem cases_of_few (a b c d : Position) (h : few a b c d) :
    ((a == b && a == c) || (a == b && a == d) ||
    (a == c && a == d) || (b == c && b == d) ||
    (a == b && c == d) || (a == c && b == d) ||
    (a == d && b == c)) = true := by
  simp only [few, decide_eq_true_eq] at h
  have abc := third h (x := a) (y := b) (z := c) (by simp) (by simp) (by simp)
  have abd := third h (x := a) (y := b) (z := d) (by simp) (by simp) (by simp)
  have acd := third h (x := a) (y := c) (z := d) (by simp) (by simp) (by simp)
  have bcd := third h (x := b) (y := c) (z := d) (by simp) (by simp) (by simp)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  grind only

end PairedLanes.FewAlt
