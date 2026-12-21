import Pool.FourierVariation
import Pool.VariationGrid
import Pool.VariationBound
import Mathlib.Tactic.IntervalCases

namespace FourWord.Price

def ratio : ℚ := ((2 : ℚ) ^ 32 / 4294967197) ^ 4
def bias : ℚ := 9 / (4294967197 : ℚ) ^ 4
def error : ℚ := 9 / (2 * (4294967197 : ℚ) ^ 2)

theorem test {G D : Type} [AddCommGroup G] [Fintype G] [Fintype D]
    (e : G ↪ D) (p f : G → ℚ) (g : D → ℚ) (M : ℚ)
    (hn : Fintype.card G ≤ 4294967197 ^ 4)
    (hcard : (Fintype.card D : ℚ) ≤ ratio * Fintype.card G)
    (hp : ∑ i, p i = 1)
    (hψ : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖∑ i, (p i : ℂ) * ψ i‖ ≤ (bias : ℝ))
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ M)
    (hs : ∀ i, f i ≤ g (e i)) (hg : ∀ j, 0 ≤ g j) :
    ∑ i, p i * f i ≤ ratio * ((∑ j, g j) / Fintype.card D) + error * M := by
  have h₂ := Parseval.variation p bias hp hψ
  exact (Variation.bounded_test p f M hn hp h₂ hf).trans
    (add_le_add_left (Variation.grid_average e f g ratio hs hg hcard) _)

theorem sizes (k : ℕ) (hk : k ≤ 4) :
    4294967197 ^ k ≤ (4294967197 : ℕ) ^ 4 ∧
    ((2 ^ 32 : ℕ) ^ k : ℚ) ≤ ratio * ((4294967197 ^ k : ℕ) : ℚ) := by
  interval_cases k <;> norm_num [ratio]

end FourWord.Price
