import Pool.RawCost
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace PooledCost.Absolute

variable {n : ℕ}

theorem proposal_cap (h : Prefix n) (i : Fin n) :
    proposal h i ≤ max (scale - allowance h) 0 := by
  unfold proposal
  split
  · exact (min_le_left _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

theorem mean_cap (h : Prefix n) :
    mean h.raw (proposal h) ≤ max (scale - allowance h) 0 := by
  let cap := max (scale - allowance h) 0
  calc
    _ ≤ ∑ i, h.raw.mass i * cap :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (proposal_cap h i) (h.raw.nonneg i)
    _ = _ := by rw [← Finset.sum_mul, h.raw.total, one_mul]

end PooledCost.Absolute
