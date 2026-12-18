import Mathlib

open Finset
open scoped ComplexConjugate

namespace AkitaQuotientMix

variable {X S D Y : Type*}

theorem universalEnergy [Fintype X] [Fintype S] [DecidableEq X] (g : S → X → ℂ)
    (h : ∀ x z, ∑ s, g s x * conj (g s z) =
      if x = z then (Fintype.card S : ℂ) else 0) :
    ∑ s, ‖∑ x, g s x‖ ^ 2 = (Fintype.card X : ℝ) * Fintype.card S := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  simp_rw [map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  trans ∑ _ : X, (Fintype.card S : ℂ)
  · refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
    simp_rw [mul_comm (conj _), h]
    simp
  · simp

theorem affineExpansion [Fintype X] (coeff : D → ℂ) (modes : Finset D)
    (indicator f : X → ℂ) (phase : D → X → ℂ)
    (h : ∀ x, indicator x = ∑ b ∈ modes, coeff b * phase b x) :
    ∑ x, indicator x * f x = ∑ b ∈ modes, coeff b * ∑ x, phase b x * f x := by
  simp_rw [h, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem adaptiveModes (allowed modes : Finset D) (L : ℝ)
    (hsub : modes ⊆ allowed) (hsize : (modes.card : ℝ) ≤ L)
    (u v : D → ℂ) (hphase : ∀ b ∈ modes, ‖u b‖ = 1) :
    ‖∑ b ∈ modes, u b * v b‖ ^ 2 ≤ L * ∑ b ∈ allowed, ‖v b‖ ^ 2 := by
  calc
    _ ≤ (∑ b ∈ modes, ‖v b‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      apply (norm_sum_le _ _).trans
      exact sum_le_sum fun b hb => by rw [norm_mul, hphase b hb, one_mul]
    _ ≤ (modes.card : ℝ) * ∑ b ∈ modes, ‖v b‖ ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq modes (fun _ => (1 : ℝ)) (fun b => ‖v b‖)
    _ ≤ _ := by
      apply mul_le_mul hsize _ (by positivity) ((Nat.cast_nonneg _).trans hsize)
      exact sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sq_nonneg ‖v i‖

theorem averageLeakage [Fintype S] (allowed : Finset D) (outputs : Finset Y)
    (L E : ℝ) (hL : 0 ≤ L) (f : S → Y → ℝ) (v : S → Y → D → ℝ)
    (h : ∀ s y, f s y ≤ L * ∑ b ∈ allowed, v s y b)
    (hE : ∀ y b, ∑ s, v s y b ≤ E) :
    ∑ s, ∑ y ∈ outputs, f s y ≤
      (outputs.card : ℝ) * (L * ((allowed.card : ℝ) * E)) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ outputs, L * ((allowed.card : ℝ) * E) := by
      refine sum_le_sum fun y _ => ?_
      apply (sum_le_sum (s := univ) fun s _ => h s y).trans
      rw [← mul_sum, sum_comm]
      apply mul_le_mul_of_nonneg_left _ hL
      simpa using sum_le_sum (s := allowed) (fun b _ => hE y b)
    _ = _ := by simp

theorem overlap [Fintype X] (p u : X → ℝ) (hp : ∑ x, p x = 1)
    (hu : ∑ x, u x = 1) :
    1 - ∑ x, min (p x) (u x) = (∑ x, |p x - u x|) / 2 := by
  have h : ∑ x, |p x - u x| = ∑ x, (p x + u x - 2 * min (p x) (u x)) := by
    refine sum_congr rfl fun x _ => ?_
    rcases le_total (p x) (u x) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, hp, hu]
  ring

theorem restrictedPrice [Fintype X] (mass grid cost : X → ℝ)
    (hc : ∀ x, 0 ≤ cost x) (h : ∀ x, mass x ≤ grid x) :
    ∑ x, mass x * cost x ≤ ∑ x, grid x * cost x :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (hc x)

theorem commonDeletion (supports : Finset (Finset X)) (hs : supports.Nonempty)
    (hne : ∀ a ∈ supports, a.Nonempty)
    (safe : ∀ a ∈ supports, ∀ b ∈ supports, ∀ i ∈ a, ∀ j ∈ b, i ∉ b → j ∈ a) :
    ∃ i, ∀ a ∈ supports, i ∈ a := by
  obtain ⟨a, ha, hmin⟩ := exists_min_image supports Finset.card hs
  obtain ⟨i, hi⟩ := hne a ha
  use i
  intro b hb
  by_contra h
  have sub : b ⊆ a := fun j hj => safe a ha b hb i hi j hj h
  have eq := eq_of_subset_of_card_le sub (hmin b hb)
  exact h (eq.symm ▸ hi)

theorem tvSquare [Fintype Y] (d : Y → ℝ) :
    ((∑ y, |d y|)/2)^2 ≤ ((Fintype.card Y : ℝ) * ∑ y, (d y)^2)/4 := by
  rw [div_pow]
  norm_num
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Y => (1 : ℝ)) (fun y => |d y|)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa [sq_abs] using h

theorem goodRestriction [Fintype S] (g : S → ℝ) (p : S → ℝ)
    (f : S → ℝ) (h : ∀ s, 0 ≤ g s ∧ g s ≤ 1)
    (hf : ∀ s, 0 ≤ f s) (hp : ∀ s, g s ≠ 0 → p s ≤ f s) :
    ∑ s, g s * p s ≤ ∑ s, f s := by
  refine sum_le_sum fun s _ => ?_
  by_cases hs : g s = 0
  · simpa [hs] using hf s
  exact (mul_le_mul_of_nonneg_left (hp s hs) (h s).1).trans
    (mul_le_of_le_one_left (hf s) (h s).2)

theorem commonWeight (a b p : ℝ) (ha : a ≤ 1) (hb : 0 ≤ b)
    (hb' : b ≤ 1) (hp' : a*p ≤ 1) :
    a*b*p ≤ 1 ∧ 1-a*b ≤ (1-a)+(1-b) := by
  constructor
  · rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hp' hb).trans (by simpa using hb')
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb')]

theorem quotientDual {K : Type*} [CommRing K] (l h x y : K) :
    l * (x + y) + h * y = l * x + (l + h) * y := by ring

theorem pairProjection {K : Type*} [Field K] (i x y : K) (hi : i^2 = -1)
    (hx : x + i*y = 0) : x^2 + y^2 = 0 := by
  rw [eq_neg_of_add_eq_zero_left hx, neg_sq, mul_pow, hi]
  ring

theorem rankBudget (r : ℕ) (hr : 62 ≤ r) :
    4 * 6904 + 64*r + 160 ≤ 4 * 8 * 16 * r := by omega

theorem priorRankInsufficient : 4*6904 + 64*61 > 4*8*16*61 := by decide

theorem signBudget (r : ℕ) (h : r ≤ 61) : 64 + r + 2*r + 8 ≤ 255 := by omega

theorem smallVariation : (1:ℚ) / (2 * 4294967197^4) < 1/2^128 := by norm_num

theorem observationCost :
    (2047+511+255+2047+511+3*511 : ℕ) = 6904 := by decide

end AkitaQuotientMix
