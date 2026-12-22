import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PooledCost.SuffixBoundary

def decomposition (x a b c : ℤ) : Prop :=
  x = a + 16*b + 256*c ∧ -8 ≤ a ∧ a ≤ 7 ∧ -8 ≤ b ∧ b ≤ 7

theorem translate (x y k a b c d e f : ℤ) (same : x = y + 256*k)
    (left : decomposition x a b c) (right : decomposition y d e f) :
    a = d ∧ b = e ∧ c = f + k := by
  unfold decomposition at *
  omega

theorem layers {K E V W : Type} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] {n : ℕ}
    (z : Fin n → E →ₗ[K] V) (p : Fin n → V →ₗ[K] W)
    (zero : ∀ i j, i < j → ∀ x, p i (z j x) = 0)
    (diagonal : ∀ i, Function.Injective (fun x => p i (z i x)))
    (f : (Fin n → E) →ₗ[K] V) (combine : ∀ x, f x = ∑ i, z i (x i)) :
    n * Module.finrank K E ≤ Module.finrank K V := by
  have injective : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    rw [combine] at hx
    funext i
    change x i = 0
    induction i using WellFoundedLT.induction with
    | ind i prev =>
      have current := congrArg (p i) hx
      rw [map_sum, map_zero, Finset.sum_eq_single i] at current
      · apply diagonal i
        simpa using current
      · intro j _ h
        rcases lt_or_gt_of_ne h with hj|hj
        · simp [prev j hj]
        · exact zero i j hj _
      · simp
  simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective injective

end PooledCost.SuffixBoundary
