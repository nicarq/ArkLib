import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.IntervalCollision

theorem translate {G : Type} [Fintype G] (mass : G → ℚ) (e : Equiv.Perm G) :
    (∑ i, mass i * mass (e i)) ≤ ∑ i, mass i ^ 2 := by
  have same : ∑ i, mass (e i) ^ 2 = ∑ i, mass i ^ 2 :=
    Equiv.sum_comp e (fun i => mass i ^ 2)
  have comp : ∑ i, (2 : ℚ) * (mass i * mass (e i)) ≤
      ∑ i, (mass i ^ 2 + mass (e i) ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    linarith only [sq_nonneg (mass i - mass (e i))]
  rw [Finset.sum_add_distrib, same, ← Finset.mul_sum] at comp
  linarith only [comp]

theorem conditional {G Ω : Type} [Fintype G] [Fintype Ω]
    (weight : Ω → ℚ) (mass : G → ℚ) (e : Ω → Equiv.Perm G)
    (hw : ∀ a, 0 ≤ weight a) :
    (∑ a, weight a * ∑ i, mass i * mass (e a i)) ≤
      (∑ a, weight a) * ∑ i, mass i ^ 2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (translate mass (e a)) (hw a)

end PooledCost.IntervalCollision
