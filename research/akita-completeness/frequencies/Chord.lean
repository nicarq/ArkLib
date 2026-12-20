import Mathlib

open Complex Finset

namespace AkitaChord

theorem chord (s : ℝ) (z : ℂ) (h : 0 ≤ s) (hs : s ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖(1-s) • exp (-s • z) + s • exp ((1-s) • z) - 1‖ ≤ ‖z‖^2 / 4 := by
  have hc : 0 ≤ 1-s := sub_nonneg.mpr hs
  have ha : ‖-s • z‖ = s * ‖z‖ := by rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg h]
  have hb : ‖(1-s) • z‖ = (1-s) * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have left := norm_exp_sub_one_sub_id_le (x := -s • z)
    (by rw [ha]; nlinarith)
  have right := norm_exp_sub_one_sub_id_le (x := (1-s) • z)
    (by rw [hb]; nlinarith)
  rw [ha] at left
  rw [hb] at right
  have iden :
      (1-s) • exp (-s • z) + s • exp ((1-s) • z) - 1 =
      (1-s) • (exp (-s • z) - 1 - (-s • z)) +
        s • (exp ((1-s) • z) - 1 - (1-s) • z) := by
    simp only [real_smul, ofReal_sub, ofReal_neg, ofReal_one]
    ring
  rw [iden]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, abs_of_nonneg h]
  refine (add_le_add (mul_le_mul_of_nonneg_left left hc)
    (mul_le_mul_of_nonneg_left right h)).trans ?_
  nlinarith only [mul_nonneg (sq_nonneg (s-1/2)) (sq_nonneg ‖z‖)]

theorem harmonic (a x z : ℂ) (s : ℝ) (hx : ‖exp x‖ = 1) (h : 0 ≤ s)
    (hs : s ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖(1-s) • (a*exp (x + -s • z)) + s • (a*exp (x+(1-s) • z)) - a*exp x‖ ≤
      ‖a‖*‖z‖^2/4 := by
  have eq :
      (1-s) • (a*exp (x + -s • z)) + s • (a*exp (x+(1-s) • z)) - a*exp x =
      (a*exp x)*((1-s) • exp (-s • z) + s • exp ((1-s) • z) - 1) := by
    rw [exp_add, exp_add]
    simp only [real_smul]
    ring
  rw [eq, norm_mul, norm_mul, hx, mul_one, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (chord s z h hs hz) (norm_nonneg _)

theorem segment (l r v : ℂ) (s b : ℝ) (h : 0 ≤ s) (hs : s ≤ 1)
    (err : ‖(1-s) • l + s • r - v‖ ≤ b) :
    ‖v‖ ≤ max ‖l‖ ‖r‖ + b := by
  have hi : ‖(1-s) • l + s • r‖ ≤ max ‖l‖ ‖r‖ := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr hs)]
    nlinarith only [mul_le_mul_of_nonneg_left (le_max_left ‖l‖ ‖r‖) (sub_nonneg.mpr hs),
      mul_le_mul_of_nonneg_left (le_max_right ‖l‖ ‖r‖) h]
  have ht := norm_sub_le ((1-s) • l + s • r) ((1-s) • l + s • r - v)
  rw [sub_sub_cancel] at ht
  exact ht.trans (add_le_add hi err)

theorem endpoints {ι : Type*} (terms : Finset ι) (a x z : ι → ℂ) (s : ℝ)
    (hx : ∀ i ∈ terms, ‖exp (x i)‖ = 1) (h : 0 ≤ s) (hs : s ≤ 1)
    (hz : ∀ i ∈ terms, ‖z i‖ ≤ 1) :
    ‖∑ i ∈ terms, a i * exp (x i)‖ ≤
      max ‖∑ i ∈ terms, a i * exp (x i + -s • z i)‖
          ‖∑ i ∈ terms, a i * exp (x i + (1-s) • z i)‖ +
        ∑ i ∈ terms, ‖a i‖*‖z i‖^2/4 := by
  apply segment _ _ _ s _ h hs
  rw [smul_sum, smul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro i hi
  exact harmonic (a i) (x i) (z i) s (hx i hi) h hs (hz i hi)

end AkitaChord
