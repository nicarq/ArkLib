import Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PairedLanes.MarkUnion

def atPosition (x y : Position) : ℕ := if x = y then 2 else 0

def inGroup (x y : Position) : ℕ := if x.1 = y.1 then 2 else 0

theorem sum_atPosition (x : Position) : ∑ y, atPosition x y = 2 := by
  simp [atPosition]

theorem sum_inGroup (x : Position) : ∑ y, inGroup x y = 16 := by
  rw [Fintype.sum_prod_type]
  simp only [inGroup]
  rw [Finset.sum_comm]
  simp

theorem total_weight : ∑ x, weight x = 224 := by
  rw [Fintype.sum_prod_type]
  simp [weight, Fin.sum_univ_succ]

end PairedLanes.MarkUnion
