import Statement
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

namespace PairedLanes

theorem allowance_mono {m f M F : ℕ} (hm : m ≤ M) (hf : f ≤ F) :
    allowance 4153344 m f 944111616 ≤ allowance 4153344 M F 944111616 := by
  unfold allowance
  dsimp only
  gcongr

theorem bound_of_counts {m f ppb : ℕ}
    (exception_mass : count exceptional = 4153344)
    (marked_cap : count marked ≤ m)
    (few_cap : count few ≤ f)
    (split_mass : count PairedLanes.split = 944111616)
    (price : allowance 4153344 m f 944111616 ≤ (ppb : ℚ) / 10 ^ 9) :
    Goal ppb := by
  unfold Goal
  rw [exception_mass, split_mass]
  exact (allowance_mono marked_cap few_cap).trans price

theorem baseline_of_counts
    (exception_mass : count exceptional = 4153344)
    (marked_cap : count marked ≤ 186253312)
    (few_cap : count few ≤ 1404928)
    (split_mass : count PairedLanes.split = 944111616) :
    Goal 4000000 := by
  apply bound_of_counts exception_mass marked_cap few_cap split_mass
  norm_num [allowance, tripleRate, pairsRate]

end PairedLanes
