import Statement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace PooledCost.DeficitLists

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem two_costs (loss : ι → ℕ) (total : ∑ i, loss i ≤ 47)
    {i j : ι} (distinct : i ≠ j) : loss i + loss j ≤ 47 := by
  have h : ∑ a ∈ ({i, j} : Finset ι), loss a ≤ ∑ a, loss a :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  simpa [distinct] using h.trans total

theorem late (loss gain : ι → ℕ) (total : ∑ i, loss i ≤ 47)
    (whole : ∀ i, 44 ≤ loss i + gain i) :
    ∃ bad : Option ι, ∀ i, some i ≠ bad → 20 ≤ gain i := by
  by_cases h : ∀ i, 20 ≤ gain i
  · exact ⟨none, fun i _ => h i⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  refine ⟨some j, ?_⟩
  intro i hij
  have distinct : i ≠ j := fun eq => hij (congrArg some eq)
  have add := two_costs loss total distinct
  have left := whole i
  have right := whole j
  omega

theorem budget (loss gain : ι → ℕ) (total : ∑ i, loss i ≤ 47)
    (whole : ∀ i, 44 ≤ loss i + gain i) :
    ∃ bad : Option ι, ∀ i, some i ≠ bad → 6 * 103 < 32 * gain i := by
  obtain ⟨bad,ok⟩ := late loss gain total whole
  refine ⟨bad, fun i h => ?_⟩
  have hi := ok i h
  omega

omit [DecidableEq ι] in
theorem anchor (loss : ι → ℕ) (total : ∑ i, loss i ≤ 47)
    (enough : 47 < Fintype.card ι) : ∃ i, loss i = 0 := by
  by_contra! h
  have le : ∑ _ : ι, 1 ≤ ∑ i, loss i := Finset.sum_le_sum (fun i _ => by
    have hi := h i
    omega)
  simp at le
  omega

theorem single_sign (a b : ℕ) (remaining : 88 ≤ a + b + 47) :
    21 ≤ max a b := by omega

end PooledCost.DeficitLists
