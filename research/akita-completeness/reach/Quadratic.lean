import Envelope
import PaperLib.Probability.Concentration.Cantelli
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Real MeasureTheory ProbabilityTheory

namespace AkitaReach

theorem smallExp : exp (-100) ≤ 1 / 2^100 := by
  rw [exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have h : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have hh := pow_le_pow_left₀ (by norm_num) h 100
  rw [← exp_nat_mul] at hh
  norm_num at hh ⊢
  exact hh

theorem exponentialToSquare (p e x d : ℝ) (hd : 1600000 ≤ d)
    (hp : 0 ≤ p) (hu : p ≤ 1)
    (hs : e ≤ 24980000 → p ≤ 3102821/100000*e/776026197 + 1126939/1000000000 + 1/2^79)
    (he : e - 24980000 ≤ x - d) :
    p^4096 ≤ 1/2^100 + (x/d)^2 := by
  have pos : 0 < d := by linarith
  have ex := AkitaEnvelope.integrateRetries p e (163/1000000) hp hu hs (by norm_num) le_rfl
  by_cases low : x ≤ d/2
  · exact ex.trans ((exp_le_exp.mpr (by linarith : 163/1000000*(e-24980000) ≤ -100)).trans
      (smallExp.trans (le_add_of_nonneg_right (sq_nonneg _))))
  refine le_trans ?_ (le_add_of_nonneg_left (by norm_num))
  by_cases high : d ≤ x
  · have h1 : 1 ≤ x/d := (one_le_div pos).mpr high
    exact (pow_le_one₀ hp hu).trans (one_le_pow₀ h1)
  let t : ℝ := 163/2000000
  have h1 : 1 ≤ x*t := by unfold t; linarith
  have h2 : d ≤ x*exp (t*(d-x)) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (t*(d-x))) (by linarith : 0 ≤ x)
    exact le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ d-x)]) h
  have h3 : exp (t*(x-d)) ≤ x/d := by
    rw [show t*(x-d) = -(t*(d-x)) by ring, exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) pos]
    rwa [one_mul]
  refine ex.trans ?_
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le h3 2)
  rw [← exp_nat_mul, exp_le_exp]
  unfold t
  push_cast
  linarith

variable {Y : Type} [MeasurableSpace Y] [Finite Y] [MeasurableSingletonClass Y]
  {ν : Measure Y} [IsProbabilityMeasure ν]

theorem averageOpening (opening energy prob loss : Y → ℝ) (shift d : ℝ) (hd : 1600000 ≤ d)
    (live : ∀ y, 0 < loss y →
      loss y ≤ (prob y)^4096 ∧ 0 ≤ prob y ∧ prob y ≤ 1 ∧
      (energy y ≤ 24980000 → prob y ≤
        3102821/100000*energy y/776026197 + 1126939/1000000000 + 1/2^79) ∧
      energy y - 24980000 ≤ opening y - (∫ z, opening z ∂ν) + shift - d) :
    (∫ y, loss y ∂ν) ≤ 1/2^100 + (variance opening ν + shift^2)/d^2 := by
  have h : loss ≤ fun y => 1/2^100 + (opening y - (∫ z, opening z ∂ν) + shift)^2/d^2 := by
    intro y
    by_cases hy : 0 < loss y
    · obtain ⟨hl,hp,hu,hs,he⟩ := live y hy
      simpa only [div_pow] using hl.trans (exponentialToSquare _ _ _ _ hd hp hu hs he)
    · exact le_trans (le_of_not_gt hy) (by positivity)
  apply (integral_mono Integrable.of_finite Integrable.of_finite h).trans
  have ho : MemLp opening 2 ν :=
    (memLp_two_iff_integrable_sq Integrable.of_finite.aestronglyMeasurable).mpr Integrable.of_finite
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
    one_smul, integral_div, integral_sub_integral_add_sq ho]

#print axioms exponentialToSquare
#print axioms averageOpening

end AkitaReach
