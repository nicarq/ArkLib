import Statement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

namespace FourWord.Variation

theorem grid_average {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    (e : α ↪ β) (f : α → ℚ) (g : β → ℚ) (c : ℚ)
    (hf : ∀ i, f i ≤ g (e i)) (hg : ∀ j, 0 ≤ g j)
    (hcard : (Fintype.card β : ℚ) ≤ c * Fintype.card α) :
    (∑ i, f i) / Fintype.card α ≤ c * ((∑ j, g j) / Fintype.card β) := by
  have hsum : ∑ i, f i ≤ ∑ j, g j := by
    calc
      _ ≤ ∑ i, g (e i) := Finset.sum_le_sum fun i _ => hf i
      _ = ∑ j ∈ Finset.univ.map e, g j := (Finset.sum_map _ e g).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ => hg j
  have : Nonempty β := Nonempty.map e ‹Nonempty α›
  have hα : 0 < (Fintype.card α : ℚ) := by exact_mod_cast Fintype.card_pos
  have hβ : 0 < (Fintype.card β : ℚ) := by exact_mod_cast Fintype.card_pos
  rw [← mul_div_assoc, div_le_div_iff₀ hα hβ]
  calc
    _ ≤ (∑ j, g j) * Fintype.card β := mul_le_mul_of_nonneg_right hsum hβ.le
    _ ≤ (∑ j, g j) * (c * Fintype.card α) :=
      mul_le_mul_of_nonneg_left hcard (Finset.sum_nonneg fun j _ => hg j)
    _ = _ := by ring

end FourWord.Variation
