import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace PooledCost.SuffixComponents

theorem oriented {D A B : Type} [AddCommGroup D] [AddCommGroup A] [AddCommGroup B]
    (p : D →+ A) (n : D →+ B) (one : ∀ x, p x = 0 ∨ n x = 0) :
    (∀ x, p x = 0) ∨ (∀ x, n x = 0) := by
  by_cases h : ∀ x, p x = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨x, hx⟩ := h
  have hn := (one x).resolve_left hx
  right
  intro y
  by_contra hy
  have hp := (one y).resolve_right hy
  have ho := one (x + y)
  rw [map_add, map_add, hn, hp, add_zero, zero_add] at ho
  exact hy (ho.resolve_left hx)

theorem prune (D E a b d : ℕ)
    (first : D < 6*(a+1))
    (start : E < 8*(b+1))
    (finish : E < 5*(a+1) + 3*(b+1))
    (spent : d*(a+1) ≤ D) :
    d ≤ 5 ∧ E < d*(a+1) + (8-d)*(b+1) := by
  have hd : d < 6 := by
    by_contra h
    exact (Nat.not_lt.mpr ((Nat.mul_le_mul_right (a+1) (Nat.le_of_not_lt h)).trans spent)) first
  refine ⟨by omega, ?_⟩
  interval_cases d <;> omega

end PooledCost.SuffixComponents
