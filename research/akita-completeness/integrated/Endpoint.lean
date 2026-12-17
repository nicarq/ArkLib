import Admission
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

open MeasureTheory

namespace AkitaInputs

variable {Ξ : Type} [m : MeasurableSpace Ξ] [Finite Ξ] [MeasurableSingletonClass Ξ]
  {ν : Measure Ξ} [IsProbabilityMeasure ν] {prior : MeasurableSpace Ξ}

theorem endpointSquare (raw residual : Ξ → ℝ) (c : ℝ)
    (sub : prior ≤ m) (past : StronglyMeasurable[prior] raw)
    (centered : ν[residual | prior] =ᵐ[ν] 0) :
    (∫ x, (c * raw x + residual x)^2 ∂ν) =
      c^2 * (∫ x, (raw x)^2 ∂ν) + ∫ x, (residual x)^2 ∂ν := by
  have mixed : (∫ x, raw x * residual x ∂ν) = 0 := by
    have pull := condExp_mul_of_stronglyMeasurable_left (μ := ν) (g := residual)
      past Integrable.of_finite Integrable.of_finite
    have h : ν[raw * residual | prior] =ᵐ[ν] 0 := by
      filter_upwards [pull, centered] with x h1 h2
      simp only [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    rw [← show (∫ x, ν[raw * residual | prior] x ∂ν) = ∫ x, raw x * residual x ∂ν
      from integral_condExp sub, integral_congr_ae h]
    simp
  have expand (x : Ξ) : (c * raw x + residual x)^2 =
      c^2 * (raw x)^2 + (residual x)^2 + (2*c)*(raw x * residual x) := by ring
  simp only [expand, integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul, mixed, mul_zero, add_zero]

theorem endpointRisk (raw residual : Ξ → ℝ) (event : Set Ξ)
    (sub : prior ≤ m) (past : StronglyMeasurable[prior] raw)
    (centered : ν[residual | prior] =ᵐ[ν] 0)
    {distance : ℝ} (positive : 0 < distance)
    (gap : ∀ x ∈ event, distance < 12/(11*1024) * raw x + residual x)
    (variance : (∫ x, (residual x)^2 ∂ν) ≤ 161513356) :
    ν.real event * distance^2 ≤
      (12/(11*1024))^2 * (∫ x, (raw x)^2 ∂ν) + 161513356 := by
  let g (x : Ξ) := (12/(11*1024) * raw x + residual x)^2
  have subset : event ⊆ {x | distance^2 ≤ g x} := by
    intro x hx
    exact pow_le_pow_left₀ positive.le (gap x hx).le 2
  have markov := mul_meas_ge_le_integral_of_nonneg (μ := ν) (f := g)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) Integrable.of_finite (distance^2)
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left (measureReal_mono subset) (sq_nonneg _)).trans
  apply markov.trans
  unfold g
  rw [endpointSquare (m := m) (ν := ν) raw residual (12/(11*1024)) sub past centered]
  exact add_le_add le_rfl variance

#print axioms endpointSquare
#print axioms endpointRisk

end AkitaInputs
