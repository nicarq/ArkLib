import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace AkitaProjection

theorem shortPair {a b : ℤ}
    (ha : -16 ≤ a ∧ a ≤ 16) (hb : -16 ≤ b ∧ b ≤ 16)
    (h : (4294967197 : ℤ) ∣ a^2 + b^2) : a = 0 ∧ b = 0 := by
  obtain ⟨k, hk⟩ := h
  have h₁ : a^2 ≤ 256 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ha.1)]
  have h₂ : b^2 ≤ 256 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hb.1)]
  have h₃ := sq_nonneg a
  have h₄ := sq_nonneg b
  have hz : k = 0 := by omega
  rw [hz, mul_zero] at hk
  exact ⟨by nlinarith, by nlinarith⟩

theorem omittedCost {ι : Type*} (lost : Finset ι) (old fresh : ι → ℝ)
    (h₀ : ∀ i ∈ lost, 0 ≤ fresh i) (h₁ : ∀ i ∈ lost, old i ≤ 3072) :
    ∑ i ∈ lost, old i ≤ ∑ i ∈ lost, fresh i + 3072 * lost.card := by
  have h : (∑ i ∈ lost, old i) ≤ ∑ i ∈ lost, (fresh i + 3072) := by
    apply sum_le_sum
    intro i hi
    linarith [h₀ i hi, h₁ i hi]
  simpa [sum_add_distrib, mul_comm] using h

theorem anyRank {ι : Type*} [Fintype ι] (tail : ι → ℝ)
    (h : ∀ i, tail i ≤ (1:ℝ)/2^206) (n : Fintype.card ι ≤ 12) :
    ∑ i, tail i ≤ (1:ℝ)/2^201 := by
  have h' : ∑ i, tail i ≤ ∑ _i : ι, (1:ℝ)/2^206 := sum_le_sum fun i _ ↦ h i
  simp only [sum_const, card_univ, nsmul_eq_mul] at h'
  have hn : (Fintype.card ι : ℝ) ≤ 12 := by exact_mod_cast n
  linarith

theorem integrateLeaves {ι : Type*} [Fintype ι] (μ tail : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (ht : ∑ i, μ i = 1)
    (h : ∀ i, tail i ≤ (1:ℝ)/2^201) :
    ∑ i, μ i * tail i ≤ (1:ℝ)/2^201 := by
  calc
    _ ≤ ∑ i, μ i * ((1:ℝ)/2^201) := by
      exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (hμ i)
    _ = _ := by rw [← sum_mul, ht, one_mul]

#print axioms shortPair
#print axioms omittedCost
#print axioms anyRank
#print axioms integrateLeaves
end AkitaProjection
