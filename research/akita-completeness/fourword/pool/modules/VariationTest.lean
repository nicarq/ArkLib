import Statement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FourWord.Variation

variable {α : Type*} [Fintype α] [Nonempty α]

theorem centered_test (p f : α → ℚ) (M : ℚ)
    (hp : ∑ i, p i = 1) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ M) :
    ((∑ i, p i * f i) - (∑ i, f i) / Fintype.card α) ^ 2 ≤
      (∑ i, (p i - 1 / (Fintype.card α : ℚ)) ^ 2) *
        ((Fintype.card α : ℚ) * (M / 2) ^ 2) := by
  have hn : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hsum : ∑ _ : α, 1 / (Fintype.card α : ℚ) = 1 := by
    simp [hn]
  have hcenter :
      ∑ i, (p i - 1 / (Fintype.card α : ℚ)) * (f i - M / 2) =
        (∑ i, p i * f i) - (∑ i, f i) / Fintype.card α := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_mul,
      ← Finset.mul_sum, hp, hsum]
    ring
  have hvar : ∑ i, (f i - M / 2) ^ 2 ≤ (Fintype.card α : ℚ) * (M / 2) ^ 2 := by
    calc
      _ ≤ ∑ _ : α, (M / 2) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨hl, hu⟩ := hf i
        apply sq_le_sq' <;> linarith
      _ = _ := by simp
  rw [← hcenter]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_left hvar (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end FourWord.Variation
