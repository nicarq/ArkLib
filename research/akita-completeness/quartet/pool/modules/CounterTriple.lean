import Pool.CounterRow
import Pool.ClimbBRows

namespace PairedLanes.Counter

open ClimbB

def three (a b c d : Position) : Bool := fresh a b c && a.1 != d.1

theorem three_count : count three = 6999552 := by
  let outside (a : Position) := ∑ d ∈ Finset.univ \ row a, weight d
  have slice (a b c : Position) :
      (∑ d, if three a b c d then weight a * weight b * weight c * weight d else 0) =
        if fresh a b c then weight a * weight b * weight c * outside a else 0 := by
    by_cases h : fresh a b c
    · have out : Finset.univ \ row a = Finset.univ.filter (fun d : Position => a.1 ≠ d.1) := by
        ext d
        simp [mem_row]
      simp [three, h, outside, out, Finset.mul_sum, Finset.sum_filter]
    · simp [three, h]
  have each (a : Position) :
      weight a * weight a * weight a * (42 * outside a) +
      weight a * weight a * weight a * weight a * 336 =
      weight a * weight a * weight a * 9408 := by
    have h : outside a + 8 * weight a = 224 := outside_row a
    have eq : 42 * outside a + weight a * 336 = 9408 := by omega
    rw [Nat.mul_assoc _ (weight a) 336, ← Nat.mul_add, eq]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => each a)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, fourth, MarkAlt.cubes] at h
  simp only [count, slice, fresh_sum]
  omega

end PairedLanes.Counter
