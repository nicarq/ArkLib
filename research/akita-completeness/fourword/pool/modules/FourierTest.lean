import Statement
import Pool.FourierVariation
import Pool.VariationBound

namespace FourWord.Parseval

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem prime_variation (p : G → ℚ) (hp : ∑ i, p i = 1)
    (hψ : ∀ ψ : AddChar G ℂ, ψ ≠ 0 →
      ‖∑ i, (p i : ℂ) * ψ i‖ ≤ 9 / (4294967197 : ℝ) ^ 4) :
    ∑ i, (p i - 1 / (Fintype.card G : ℚ)) ^ 2 ≤ (9 / (4294967197 : ℚ) ^ 4) ^ 2 := by
  apply variation p _ hp
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using hψ

theorem bounded_test (p f : G → ℚ) (M : ℚ)
    (hn : Fintype.card G ≤ 4294967197 ^ 4)
    (hp : ∑ i, p i = 1)
    (hψ : ∀ ψ : AddChar G ℂ, ψ ≠ 0 →
      ‖∑ i, (p i : ℂ) * ψ i‖ ≤ 9 / (4294967197 : ℝ) ^ 4)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ M) :
    ∑ i, p i * f i ≤ (∑ i, f i) / Fintype.card G + 9 / (2 * (4294967197 : ℚ) ^ 2) * M :=
  Variation.bounded_test p f M hn hp (prime_variation p hp hψ) hf

end FourWord.Parseval
