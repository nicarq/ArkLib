import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.WeightedPair

variable {I : Type} [Fintype I]

theorem lower (w z : I → ℝ) (a : ℝ)
    (hw : ∀ i, 0 ≤ w i) (cap : ∀ i, 2 * w i ≤ ∑ j, w j)
    (cost : ∀ i j, i ≠ j → a ≤ z i + z j) :
    a * (∑ j, w j) ≤ 2 * ∑ j, w j * z j := by
  classical
  by_cases easy : ∀ i, a ≤ 2 * z i
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith only [mul_le_mul_of_nonneg_left (easy i) (hw i)]
  push Not at easy
  obtain ⟨i, hi⟩ := easy
  have one : i ∈ (Finset.univ : Finset I) := Finset.mem_univ _
  have many : (a-z i) * (∑ j ∈ Finset.univ.erase i, w j) ≤
      ∑ j ∈ Finset.univ.erase i, w j * z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have h := cost j i (Finset.mem_erase.mp hj).1
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) (hw j)
  rw [← Finset.sum_erase_add _ w one] at cap ⊢
  rw [← Finset.sum_erase_add _ (fun j => w j * z j) one]
  have h : 0 ≤ ((∑ j ∈ Finset.univ.erase i, w j)-w i)*(a-2*z i) := by
    apply mul_nonneg
    · linarith only [cap i]
    · linarith only [hi]
  nlinarith only [many, h]

end PooledCost.WeightedPair
