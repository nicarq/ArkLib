import Pool.ClimbBFour

namespace PairedLanes.ClimbB

open MarkAlt MarkUnion

def fresh (a b c : Position) : Bool :=
  a.1 == b.1 && a.1 == c.1 && a != b && a != c && b != c

theorem row_pair_sum (a : Position) (f : Position → ℕ) :
    (∑ b : Position, if a.1 = b.1 then f b else 0) = ∑ j, f (a.1, j) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp

theorem fresh_sum (a : Position) (k : ℕ) :
    (∑ b, ∑ c, if fresh a b c then weight a * weight b * weight c * k else 0) =
    weight a * weight a * weight a * (42 * k) := by
  have count_cols (i : Fin 8) :
      (∑ j : Fin 8, ∑ l : Fin 8, if i ≠ j ∧ i ≠ l ∧ j ≠ l then 1 else 0 : ℕ) = 42 := by
    revert i
    decide +kernel
  rw [← count_cols a.2, Finset.sum_mul, Finset.mul_sum]
  simp only [fresh, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc, ite_and, sum_gate,
    row_pair_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp [weight, Prod.ext_iff, mul_ite, ite_mul]

end PairedLanes.ClimbB
