import Statement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.EventSegments

variable {I K J : Type} [Fintype I] [Fintype K]

def tail (w x : I → ℚ) (z : ℚ) (i : I) : ℚ :=
  if z < x i then w i else 0

theorem segment (w x : I → ℚ) (z cap rate : ℚ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (hz : 0 ≤ z) (hr : 0 < rate)
    (integral : (∑ i, tail w x z i * x i) ≤ cap)
    (average : (∑ i, tail w x z i * x i) ≤ rate * ∑ i, tail w x z i) :
    (∑ i, w i * max (x i - z) 0) ≤ cap * max (rate - z) 0 / rate := by
  have h (i : I) : w i * max (x i - z) 0 =
      tail w x z i * x i - z * tail w x z i := by
    unfold tail
    split
    · rename_i h
      rw [max_eq_left (sub_nonneg.mpr h.le)]
      ring
    · rename_i h
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
      ring
  have nonneg : 0 ≤ ∑ i, tail w x z i * x i := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg _ (hx i)
    unfold tail
    split
    · exact hw i
    · exact le_rfl
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, le_div_iff₀ hr]
  have a := mul_le_mul_of_nonneg_left (le_max_left (rate-z) 0) nonneg
  have b := mul_le_mul_of_nonneg_right integral (le_max_right (rate-z) 0)
  linarith only [a,b,mul_le_mul_of_nonneg_left average hz]

theorem combine (w x : I → ℚ) (z slope bill : K → ℚ) (cap rate : J → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (hz : ∀ k, 0 ≤ z k) (hs : ∀ k, 0 ≤ slope k) (hr : ∀ j, 0 < rate j)
    (cover : ∀ k, ∃ j,
      (∑ i, tail w x (z k) i * x i) ≤ cap j ∧
      (∑ i, tail w x (z k) i * x i) ≤ rate j * ∑ i, tail w x (z k) i)
    (upper : ∀ k j, cap j * max (rate j - z k) 0 / rate j ≤ bill k) :
    (∑ i, w i * ∑ k, slope k * max (x i - z k) 0) ≤ ∑ k, slope k * bill k := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  obtain ⟨j,a,b⟩ := cover k
  simp_rw [mul_left_comm (w _) (slope k)]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((segment w x (z k) (cap j) (rate j) hw hx (hz k) (hr j) a b).trans (upper k j)) (hs k)

end PooledCost.EventSegments
