import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Moments.SubGaussian

namespace AkitaAligned

open MeasureTheory Real

theorem onKeptHistories {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (weight cost : Ω → ℝ) (cap : ℝ)
    (history : StronglyMeasurable[m] weight) (positive : ∀ᵐ x ∂μ, 0 ≤ weight x)
    (hw : Integrable weight μ) (hc : Integrable cost μ)
    (hprod : Integrable (weight * cost) μ)
    (hcap : ∀ᵐ x ∂μ, 0 < weight x → μ[cost | m] x ≤ cap) :
    (∫ x, weight x * cost x ∂μ) ≤ (∫ x, weight x ∂μ) * cap := by
  have pull := condExp_mul_of_stronglyMeasurable_left history hprod hc
  have h : (μ[weight * cost | m]) ≤ᵐ[μ] fun x => weight x * cap := by
    filter_upwards [positive, hcap, pull] with x hx bound hxc
    rw [hxc]
    change weight x * μ[cost | m] x ≤ weight x * cap
    rcases hx.eq_or_lt with hzero | hpos
    · simp [← hzero]
    · exact mul_le_mul_of_nonneg_left (bound hpos) hx
  rw [← integral_mul_const]
  exact (integral_condExp hm).symm.le.trans
    (integral_mono_ae integrable_condExp (hw.mul_const _) h)

theorem retainedExponential {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (keep : Set Ω) (hk : MeasurableSet[m] keep)
    (past next : Ω → ℝ) (θ cap : ℝ) (hp : StronglyMeasurable[m] past)
    (ha : Integrable (keep.indicator fun x => exp (θ * past x)) μ)
    (hb : Integrable (fun x => exp (θ * next x)) μ)
    (hab : Integrable (keep.indicator fun x => exp (θ * (past x + next x))) μ)
    (bound : ∀ᵐ x ∂μ, x ∈ keep → μ[fun z => exp (θ * next z) | m] x ≤ cap) :
    (∫ x, keep.indicator (fun z => exp (θ * (past z + next z))) x ∂μ) ≤
    (∫ x, keep.indicator (fun z => exp (θ * past z)) x ∂μ) * cap := by
  have factor : (keep.indicator fun z => exp (θ * (past z + next z))) =
      (keep.indicator fun z => exp (θ * past z)) * fun z => exp (θ * next z) := by
    funext z
    by_cases hz : z ∈ keep <;> simp [hz, mul_add, exp_add]
  rw [factor] at hab ⊢
  apply onKeptHistories hm _ _ cap
    ((Real.continuous_exp.comp_stronglyMeasurable (hp.const_mul θ)).indicator hk) _ ha hb hab
  · filter_upwards [bound] with x h
    intro pos
    apply h
    by_contra hx
    simp [hx] at pos
  · filter_upwards with x
    by_cases hx : x ∈ keep <;> simp [hx, (exp_pos _).le]

#print axioms onKeptHistories
#print axioms retainedExponential

end AkitaAligned
