import ShellGrid

open AkitaFilter Finset
namespace AkitaOriginal.Stock.Incidence.Cert

theorem valid {i : ℕ} (hi : i < 8990) : good i = true := by
  simpa only [zero_add] using grid0_8990.1 i hi

theorem totals :
    (∑ i ∈ range 8990, fr i) = 92325497 ∧
    (∑ i ∈ range 8990, gr i) = 62934587 ∧
    (∑ i ∈ range 8990, bill i) = 4814988089232 := by
  simpa only [zero_add] using grid0_8990.2

theorem valid_gap {i k b : ℕ} (hi : i+k < 8990) (hk : (k,b) ∈ steps) :
    700 ≤ gap i k := by
  have h := (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp (valid (i:=i) (by omega))).2 _ hk)
  exact of_decide_eq_true h hi

theorem radius_inc {i j : ℕ} (h : i ≤ j) (hj : j < 8990) : radius i ≤ radius j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    have hp := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (valid (i:=j) (by omega))).1
    exact (ih (by omega)).trans (hp.2.2.2.2.2.2.1 hj)

end AkitaOriginal.Stock.Incidence.Cert
