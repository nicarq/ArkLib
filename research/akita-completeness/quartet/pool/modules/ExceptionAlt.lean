import Pool.ExceptionPairs
import Pool.ExceptionPartition

namespace PairedLanes

namespace ExceptionAlt

theorem other_parity (a : Position) (u : ℕ) :
    (∑ c, ∑ d, if opposite c d && parity a != parity c then
      u * weight c * weight d else 0) = u * 832 := by
  let f (i : ℕ) : ℕ := if parity a != i then 1 else 0
  have p : parity a = 0 ∨ parity a = 1 := by unfold parity; omega
  have h : f 0 + f 1 = 1 := by rcases p with k | k <;> simp [f, k]
  have mass := sum_pairs f
  rw [h, Nat.mul_one] at mass
  rw [← mass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [f, ite_and, mul_ite, Nat.mul_assoc]

theorem pairing_mass : count pairing = 1384448 := by
  have expand (a b c d : Position) :
      (if pairing a b c d then weight a * weight b * weight c * weight d else 0) =
      if opposite a b then
        if opposite c d && parity a != parity c then
          weight a * weight b * weight c * weight d else 0
      else 0 := by simp only [pairing, Bool.and_assoc, Bool.and_eq_true, ite_and]
  unfold count
  simp only [expand, MarkAlt.sum_gate, other_parity]
  exact sum_pairs (fun _ => 832)

end ExceptionAlt

theorem exception_alt : count exceptional = 4153344 := by
  rw [ExceptionAlt.partition, ExceptionAlt.pairing_mass]

end PairedLanes
