import Statement
import Pool.VariationTest

namespace FourWord.Variation

variable {α : Type*} [Fintype α] [Nonempty α]

theorem bounded_test (p f : α → ℚ) (M : ℚ)
    (hn : Fintype.card α ≤ 4294967197 ^ 4)
    (hp : ∑ i, p i = 1)
    (h₂ : ∑ i, (p i - 1 / (Fintype.card α : ℚ)) ^ 2 ≤ (9 / (4294967197 : ℚ) ^ 4) ^ 2)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ M) :
    ∑ i, p i * f i ≤ (∑ i, f i) / Fintype.card α + 9 / (2 * (4294967197 : ℚ) ^ 2) * M := by
  have hcard : (Fintype.card α : ℚ) ≤ (4294967197 : ℚ) ^ 4 := by exact_mod_cast hn
  obtain ⟨i⟩ := ‹Nonempty α›
  have hM := (hf i).1.trans (hf i).2
  rw [add_comm, ← sub_le_iff_le_add]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) hM)
  calc
    _ ≤ _ := centered_test p f M hp hf
    _ ≤ (9 / (4294967197 : ℚ) ^ 4) ^ 2 * ((4294967197 : ℚ) ^ 4 * (M / 2) ^ 2) :=
      mul_le_mul h₂ (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

end FourWord.Variation
