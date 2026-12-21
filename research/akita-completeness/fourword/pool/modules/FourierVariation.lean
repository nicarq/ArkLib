import Statement
import Pool.FourierEnergy

namespace FourWord.Parseval

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem variation (p : G → ℚ) (B : ℚ) (hp : ∑ i, p i = 1)
    (hψ : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖∑ i, (p i : ℂ) * ψ i‖ ≤ (B : ℝ)) :
    ∑ i, (p i - 1 / (Fintype.card G : ℚ)) ^ 2 ≤ B ^ 2 := by
  let d (i : G) := p i - 1 / (Fintype.card G : ℚ)
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd : ∑ i, d i = 0 := by
    simp [d, Finset.sum_sub_distrib, hp, hn]
  have hsq (ψ : AddChar G ℂ) :
      ‖∑ i, (d i : ℂ) * ψ i‖ ^ 2 ≤ (B : ℝ) ^ 2 := by
    by_cases h : ψ = 0
    · subst ψ
      simpa [← Rat.cast_sum, hd] using sq_nonneg (B : ℝ)
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa [d, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      AddChar.sum_eq_zero_iff_ne_zero.mpr h] using hψ ψ h
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun ψ _ => hsq ψ
  have henergy := energy fun i => (d i : ℝ)
  simp only [Complex.ofReal_ratCast] at henergy
  rw [henergy, Finset.sum_const, Finset.card_univ, AddChar.card_eq, nsmul_eq_mul] at hsum
  have hcard : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hreal := le_of_mul_le_mul_left hsum hcard
  change ∑ i, d i ^ 2 ≤ B ^ 2
  exact_mod_cast hreal

end FourWord.Parseval
