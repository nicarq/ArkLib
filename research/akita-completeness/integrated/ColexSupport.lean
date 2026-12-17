import OAI.Combinatorics.BalancedRyser.Probability.WithoutReplacementCoupling
import Mathlib.Combinatorics.Colex

open Finset OAI.Balanced.WithoutReplacement
open scoped BigOperators

namespace AkitaInputs

abbrev Shell (n : ℕ) := (range n).powersetCard 31

theorem shell127 : (Shell 127).card = 369451730375570166670618693575 := by
  rw [Shell, card_powersetCard, card_range, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem fits127 (A : Finset (Finset ℕ)) (ordered : Finset.Colex.IsInitSeg A 31)
    (size : A.card = 2^98) : A ⊆ Shell 127 := by
  intro s hs
  refine mem_powersetCard.mpr ⟨?_, ordered.1 hs⟩
  intro x hx
  by_contra hx'
  have allBefore : Shell 127 ⊆ A := by
    intro t ht
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp ht
    apply ordered.2 hs
    refine ⟨Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mpr
      ⟨x,hx, fun h => hx' (sub h), ?_⟩,sz⟩
    intro b hb _
    exact lt_of_lt_of_le (mem_range.mp (sub hb)) (le_of_not_gt (mt mem_range.mpr hx'))
  have impossible := card_le_card allBefore
  rw [shell127, size] at impossible
  norm_num at impossible

theorem subsetVariance {α : Type*} (A B : Finset α) (f : α → ℝ)
    (sub : A ⊆ B) (hA : A.Nonempty) (hB : B.Nonempty) :
    (A.card : ℝ) * finiteVariance A f ≤ (B.card : ℝ) * finiteVariance B f := by
  let m := 𝔼 s ∈ B, f s
  have h : finiteVariance A f ≤ 𝔼 s ∈ A, (f s - m)^2 := by
    rw [expect_sq_sub_mean_eq A hA f m]
    exact le_add_of_nonneg_right (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg A.card)).trans
  unfold finiteVariance
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hA.card_pos.ne'),
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hB.card_pos.ne')]
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _

theorem prefixVariance (A : Finset (Finset ℕ)) (ordered : Finset.Colex.IsInitSeg A 31)
    (size : A.card = 2^98) (score : Finset ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (swap : ∀ S : Finset ℕ, S ⊆ range 127 → S.card = 31 →
      ∀ a ∈ S, ∀ b ∈ range 127, b ∉ S → |score S - score (insert b (S.erase a))| ≤ c) :
    finiteVariance A score ≤ (1807/50 : ℝ) * c^2 := by
  have hA : A.Nonempty := card_pos.mp (by rw [size]; norm_num)
  have hB : (Shell 127).Nonempty := card_pos.mp (by rw [shell127]; norm_num)
  have h := subsetVariance A (Shell 127) score (fits127 A ordered size) hA hB
  have b : finiteVariance (Shell 127) score ≤ (31 : ℝ) * c^2 := by
    simpa using finiteVariance_powersetCard_le (range 127) 31 score hc (by simp) swap
  rw [size, shell127] at h
  push_cast at h
  linarith [sq_nonneg c]

theorem stripeVariance (A : Finset (Finset ℕ)) (ordered : Finset.Colex.IsInitSeg A 31)
    (size : A.card = 2^98) (energy : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (spread : ∀ i ∈ range 127, ∀ j ∈ range 127, |energy i - energy j| ≤ c) :
    finiteVariance A (fun S => ∑ i ∈ S, energy i) ≤ (1807/50 : ℝ) * c^2 := by
  refine prefixVariance A ordered size _ hc ?_
  intro S sub _ a ha b hb hbs
  have hbe : b ∉ S.erase a := fun h => hbs (mem_of_mem_erase h)
  simp only [sum_insert hbe]
  calc
    _ = |(energy a + ∑ i ∈ S.erase a, energy i) - (energy b + ∑ i ∈ S.erase a, energy i)| := by
          rw [add_sum_erase _ _ ha]
    _ ≤ c := by rw [add_sub_add_right_eq_sub]; exact spread a (sub ha) b hb

#print axioms stripeVariance
#print axioms fits127
#print axioms subsetVariance
#print axioms prefixVariance

end AkitaInputs
