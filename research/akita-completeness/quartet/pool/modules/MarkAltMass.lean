import Pool.MarkMass

namespace PairedLanes.MarkAlt

open MarkUnion

theorem squares : ∑ a, weight a * weight a = 416 := by
  rw [Fintype.sum_prod_type]
  simp [weight, Fin.sum_univ_succ]

theorem cubes : ∑ a, weight a * weight a * weight a = 800 := by
  rw [Fintype.sum_prod_type]
  simp [weight, Fin.sum_univ_succ]

theorem row_sum (a : Position) :
    (∑ b : Position, if a.1 = b.1 then weight b else 0) = 8 * weight a := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  by_cases h : a.1.val % 4 = 0 <;> simp [weight, h]

theorem sum_row (a : Position) (u v : ℕ) :
    (∑ b : Position, if a.1 = b.1 then u * weight b * v else 0) = u * (8 * weight a) * v := by
  rw [← row_sum, Finset.mul_sum, Finset.sum_mul]
  simp [mul_ite, ite_mul]

theorem sum_gate (p : Prop) [Decidable p] (f : Position → ℕ) :
    (∑ x, if p then f x else 0) = if p then ∑ x, f x else 0 := by
  by_cases h : p <;> simp [h]

theorem pair :
    count (fun a b _ _ => a == b) = 20873216 := by
  unfold count
  simp only [beq_iff_eq, sum_gate, ← Finset.mul_sum,
    total_weight, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul, squares]
  rfl

theorem triple :
    count (fun a b c _ => a.1 == b.1 && a.1 == c.1) = 11468800 := by
  unfold count
  simp only [Bool.and_eq_true, beq_iff_eq, ite_and, sum_gate,
    ← Finset.mul_sum, total_weight, sum_row]
  have regroup (x : ℕ) : x * (8 * x) * (8 * x * 224) = x * x * x * (8 * 8 * 224) := by
    ac_rfl
  simp only [Nat.mul_assoc _ (8 * _) 224, sum_row, regroup, ← Finset.sum_mul, cubes]
  rfl

end PairedLanes.MarkAlt
