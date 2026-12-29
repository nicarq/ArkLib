import ShellCharge

open Finset AkitaFilter

namespace AkitaOriginal.Stock.Incidence
noncomputable section

structure FourPositions {ι : Type} (A : Finset ι) (x : ι → ℂ) : Prop where
  size : A.card = 575360
  norm : ∀ i ∈ A, ‖x i‖ ≤ 4
  separation : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0.000007 ≤ ‖x i - x j‖
  radial : ∑ i ∈ A, radialWeight ‖x i‖ ≤ 575360 * 0.103
  inverse : ∑ i ∈ A, ∑ j ∈ A, pairWeight (x i) (x j) ≤ 575360 ^ 2 * 0.20

structure Price (L M y : ℕ) (q : ℝ) : Prop where
  positive : 0 < q
  admissible : ∃ (e : ℕ) (δ : ℝ), Even e ∧ 2 < e ∧ 2 * y < e ∧ 0.000000000002 < δ ∧
    δ ^ 2 * (16 * (e - 2 : ℝ) / 15) ^ 15 ≤ 1 ∧
    ((e / (e - 2*y) : ℕ) : ℝ) * (L * 0.103 + sliceRate δ * 575360 * 0.20) ≤ M * L * q ^ 2

private theorem pair_marginal {ι κ : Type} {A : Finset ι} {x : ι → ℂ}
    {E : Finset κ} {X : κ → Finset ι} {L : ℕ} {δ : ℝ}
    (hx : FourPositions A x) (hp : 0.000000000002 < δ)
    (hm : ∀ f : ι → ℝ, (∑ b ∈ E, ∑ i ∈ X b, f i) * A.card =
      E.card * (L : ℝ) * ∑ i ∈ A, f i) :
    ∑ b ∈ E, ∑ i ∈ X b, pairBudget A x L δ i ≤
      E.card * (L : ℝ) * (L * 0.103 + sliceRate δ * 575360 * 0.20) := by
  have hr : 0 ≤ sliceRate δ := div_nonneg (by norm_num) (sub_nonneg.mpr hp.le)
  apply le_of_mul_le_mul_right _ (show 0 < (A.card : ℝ) by rw [hx.size]; norm_num)
  rw [hm, hx.size]
  simp only [pairBudget, sum_add_distrib, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hx.radial (Nat.cast_nonneg L))
    (mul_le_mul_of_nonneg_left hx.inverse hr)) (by positivity)).trans (le_of_eq ?_)
  push_cast
  ring

private theorem arithmetic (E M L q K B : ℝ) (hE : 0 ≤ E) (hL : 0 < L) (hq : 0 < q)
    (hb : K * B ≤ M * L * q ^ 2) :
    2 / 8.99^4 * (E * M * (2 * 27^2)) +
    L * q / (6 * 27^3) * (E * M * (6 * 27^3)) +
    1 / (L*q) * (K * (E * L * B)) ≤ 2 * (E * M * L * (2 * 27^2 / (L * 8.99^4) + q)) := by
  have h : 1 / (L*q) * (K * (E * L * B)) ≤ E * M * L * q := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linear_combination E * L * hb
  refine (add_le_add le_rfl h).trans (le_of_eq ?_)
  field_simp
  ring

theorem average {ι κ : Type} {A : Finset ι} {x : ι → ℂ}
    {E : Finset κ} {X : κ → Finset ι}
    {Y : κ → Finset (Fin 32 → ℤ)} {W : κ → (Fin 32 → ℤ) → ℂ}
    {L M y : ℕ} {q : ℝ}
    (hx : FourPositions A x) (hp : Price L M y q) (hL : 0 < L)
    (hX : ∀ b ∈ E, X b ⊆ A) (hsize : ∀ b ∈ E, (X b).card = L)
    (hm : ∀ f : ι → ℝ, (∑ b ∈ E, ∑ i ∈ X b, f i) * A.card =
      E.card * (L : ℝ) * ∑ i ∈ A, f i)
    (hs : ∀ b ∈ E, ∀ a ∈ Y b, IsShell y a)
    (hi : ∀ b ∈ E, ∀ a ∈ Y b, ∀ a' ∈ Y b,
      ‖eval a (oddRoot 32 0) - eval a' (oddRoot 32 0)‖ = ‖W b a - W b a'‖)
    (h4 : (∑ b ∈ E, ∑ a ∈ Y b, (‖W b a‖ ^ 2) ^ 2) ≤ E.card * (M : ℝ) * (2 * 27^2))
    (h6 : (∑ b ∈ E, ∑ a ∈ Y b, (‖W b a‖ ^ 2) ^ 3) ≤ E.card * (M : ℝ) * (6 * 27^3)) :
    (∑ b ∈ E, ∑ a ∈ Y b, ∑ i ∈ X b, edge (x i) (W b a)) ≤
      E.card * (M : ℝ) * L * (2 * 27^2 / (L * 8.99^4) + q) := by
  obtain ⟨hq, e, δ, he, he2, hy, hδ, hsep, hb⟩ := hp
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hc := sum_le_sum (s := E) (fun b h =>
    exposure_charge (mul_pos hl hq) (hX _ h) (hsize _ h) hx.norm hx.separation
      he he2 hy hδ hsep (hs b h) (hi b h))
  simp only [sum_add_distrib, ← mul_sum] at hc
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  refine hc.trans ?_
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity))
    (mul_le_mul_of_nonneg_left h6 (by positivity)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pair_marginal hx hδ hm) (by positivity)) (by positivity))).trans ?_
  exact arithmetic _ _ _ _ _ _ (Nat.cast_nonneg _) hl hq hb

end
end AkitaOriginal.Stock.Incidence
