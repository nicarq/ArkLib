import RetainedBudget
import SevenLaw

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock.Retained

def alive : OutputTest := fun _ _ _ => 1

theorem fresh_alive (r : Query) (n : ℕ) (u p x) :
    freshStep r n alive u p x = admission n x := by
  refine congrArg (@mean (Attempt n) _) ?_
  funext a
  cases trial x a <;> simp [paid, alive]

variable (P : Policy) (f : Coefficients) (r : Query)

theorem balance (n : ℕ) :
    law P f r n (bill P n) = law P f r n alive - law P f r (n+1) alive := by
  rw [eq_sub_iff_add_eq, law, ← add_law]
  refine congrArg (law P f r n) ?_
  funext u p x
  unfold retained
  rw [fresh_alive]
  exact conserved _ (admission_bounds n x).1

theorem total (n : ℕ) :
    (∑ i ∈ range n, law P f r i (bill P i)) = 1 - law P f r n alive := by
  simp_rw [balance]
  rw [sum_range_sub', law]
  simp [outputMean, alive, reached, paid, mean_const]

def accepted : OutputTest := fun _ _ x => 1 - miss (admission 6 x)

theorem terminal_kept : law P f r 7 alive ≤ outputMean f r 6 accepted := by
  have hc : UnitCost accepted := by
    intro u p x
    obtain ⟨hl,hu⟩ := unit_failure 6 u p x
    exact ⟨sub_nonneg.mpr hu, sub_le_self _ hl⟩
  rw [show 7 = 6+1 from rfl, law]
  refine le_trans ?_ (lower P f r 6 (by decide) hc)
  apply law_mono
  intro u p x
  unfold retained accepted
  rw [fresh_alive, ← density_mul]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (admission_bounds _ _).1

theorem once :
    mean (fun ω => if Seven.failure f r ω then 1 else 0) ≤
      ∑ i ∈ range 7, law P f r i (bill P i) := by
  rw [total, le_sub_iff_add_le]
  exact (add_le_add le_rfl (terminal_kept P f r)).trans_eq (Seven.survival f r)

end AkitaOriginal.Stock.Retained
