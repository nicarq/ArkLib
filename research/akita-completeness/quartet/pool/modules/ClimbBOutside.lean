import Pool.ClimbBRows

namespace PairedLanes.ClimbB

open MarkAlt MarkUnion

def outside (a b c d : Position) : Bool := fresh a b c && a.1 != d.1

theorem outside_row (a : Position) :
    (∑ d : Position, if a.1 ≠ d.1 then weight d else 0) = 224 - 8 * weight a := by
  have total : (∑ d : Position, if a.1 ≠ d.1 then weight d else 0) + 8 * weight a = 224 := by
    rw [← row_sum, ← Finset.sum_add_distrib, ← total_weight]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : a.1 = d.1 <;> simp [h]
  omega

theorem outside_mass : count outside = 6999552 := by
  have inner (a b c : Position) (u : ℕ) :
      (∑ d, if outside a b c d then u * weight d else 0) =
      if fresh a b c then u * (224 - 8 * weight a) else 0 := by
    rw [← outside_row, Finset.mul_sum]
    simp only [outside, Bool.and_eq_true, bne_iff_ne, ite_and, sum_gate, mul_ite, mul_zero]
  simp only [count, inner, fresh_sum]
  rw [Fintype.sum_prod_type]
  simp [weight, Fin.sum_univ_succ]

end PairedLanes.ClimbB
