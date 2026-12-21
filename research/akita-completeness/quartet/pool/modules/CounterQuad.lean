import Pool.CounterRow
import Pool.ClimbBRows

namespace PairedLanes.Counter

open ClimbB

def four (a b c d : Position) : Bool :=
  fresh a b c && decide (d ∈ row a \ {a,b,c})

theorem four_count : count four = 329280 := by
  have slice (a b c : Position) :
      (∑ d, if four a b c d then weight a * weight b * weight c * weight d else 0) =
        if fresh a b c then weight a * weight b * weight c * (5 * weight a) else 0 := by
    by_cases h : fresh a b c
    · rw [ite_eq_left h]
      have h' := h
      simp only [fresh, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h'
      obtain ⟨⟨⟨⟨hab, hac⟩, nab⟩, nac⟩, nbc⟩ := h'
      have hs : ({a,b,c} : Finset Position) ⊆ row a := by
        simp [Finset.insert_subset_iff, mem_row, ← hab, ← hac]
      have mass := row_fresh a {a,b,c} hs
      simp [nab, nac, nbc] at mass
      rw [← mass, Finset.mul_sum]
      simp only [four, h, Bool.true_and, decide_eq_true_eq, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext d
      simp
    · simp [four, h]
  have regroup (w : ℕ) : w * w * w * (42 * (5 * w)) = w * w * w * w * 210 := by
    change _ = w * w * w * w * (42 * 5)
    ac_rfl
  simp only [count, slice, fresh_sum, regroup, ← Finset.sum_mul, fourth]
  rfl

end PairedLanes.Counter
