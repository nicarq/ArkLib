import Pool.ClimbATarget
import Pool.CounterThreshold
import Pool.Comparison
import Pool.Tariff

namespace PairedLanes.Referee

theorem threshold (n : ℕ) : Goal n ↔ 2908398 ≤ n := by
  have grow {i j : ℕ} (h : Goal i) (le : i ≤ j) : Goal j := by
    unfold Goal at *
    apply h.trans
    gcongr
  constructor
  · intro h
    by_contra less
    exact Counter.impossible_2908397 (grow h (by omega))
  · exact grow ClimbA.bound_2908398

open Comparison Pricing

theorem case_average :
    (∑ a, ∑ b, ∑ c, ∑ d, mass a b c d *
      caseRate (exceptional a b c d) (marked a b c d) (few a b c d)
        (PairedLanes.split a b c d)) / 224^4 ≤ (2908398 : ℚ) / 10^9 :=
  caseRate_average ClimbA.bound_2908398

theorem response_ceiling :
    613231 < quote response quartic ∧ quote response quartic ≤ 613232 := by
  unfold quartic
  rw [Counter.exact_allowance, response_fees]
  norm_num [quote]

theorem direct_ceiling :
    3080827 < quote direct quartic ∧ quote direct quartic ≤ 3080828 := by
  unfold quartic
  rw [Counter.exact_allowance, direct_fees]
  norm_num [quote]

theorem rounded_input :
    quote response (2908398 / 10^9) ≤ 613232 ∧ quote direct (2908398 / 10^9) ≤ 3080828 := by
  rw [response_fees, direct_fees]
  norm_num [quote]

end PairedLanes.Referee
