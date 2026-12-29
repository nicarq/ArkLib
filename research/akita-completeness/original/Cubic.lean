import PaperLib.Probability.Concentration.RademacherComparison

open ProbabilityTheory MeasureTheory Set
open scoped NNReal

noncomputable section

namespace AkitaOriginal

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

def hinge (v : ℝ≥0) (t : ℝ) : ℝ :=
  ∫ y, callPayoff t y ^ 3 ∂gaussianReal 0 v

theorem upper_hinge (a : ι → ℝ) {ξ : ι → Ω → ℝ} (hi : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P)
    {v : ℝ≥0} (hv : (v : ℝ) = ∑ i, a i ^ 2) {t b : ℝ} (hb : t < b) :
    P.real {ω | b ≤ ∑ i, a i * ξ i ω} ≤ ((b - t) ^ 3)⁻¹ * hinge v t := by
  let S : Ω → ℝ := fun ω => ∑ i, a i * ξ i ω
  let μ := P.map S
  have hs : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum _ fun i _ => (hξ i).aemeasurable.const_mul (a i)
  have ord : IsNConvexOrder 4 μ (gaussianReal 0 v) :=
    isNConvexOrder_four_sum_mul_rademacher_gaussianReal a hi hξ hv
  obtain ⟨_, hμ, _, h3, _, _, hle⟩ := isWeakNConvexOrder_iff_callPayoff.mp ord.1
  have hint : Integrable (fun y => callPayoff t y ^ 3) μ :=
    integrable_callPayoff_pow_of_integrable_abs_pow le_rfl h3 t
  have hnn : 0 ≤ᵐ[μ] fun y => callPayoff t y ^ 3 :=
    Filter.Eventually.of_forall fun y => pow_nonneg (le_max_right _ _) _
  have hsub : Ici b ⊆ {y | (b - t) ^ 3 ≤ callPayoff t y ^ 3} := by
    intro y hy
    exact pow_le_pow_left₀ (sub_nonneg.mpr hb.le)
      ((sub_le_sub (show b ≤ y from hy) (le_refl t)).trans (le_max_left _ _)) _
  have heq : P.real {ω | b ≤ ∑ i, a i * ξ i ω} = μ.real (Ici b) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hs measurableSet_Ici]
    rfl
  rw [heq, le_inv_mul_iff₀ (pow_pos (sub_pos.mpr hb) 3)]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub)
    (pow_nonneg (sub_nonneg.mpr hb.le) 3)).trans
      ((mul_meas_ge_le_integral_of_nonneg hnn hint _).trans (hle t))

theorem l5_hinge (a : ι → ℝ) {ξ : ι → Ω → ℝ} (hi : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P)
    {v : ℝ≥0} (hv : (v : ℝ) = ∑ i, a i ^ 2) :
    P.real {ω | 2016 ≤ ∑ i, a i * ξ i ω ∨ (∑ i, a i * ξ i ω) ≤ -2081} ≤
      (((216 : ℝ) ^ 3)⁻¹ + ((281 : ℝ) ^ 3)⁻¹) * hinge v 1800 := by
  have hn : (v : ℝ) = ∑ i, (-a i) ^ 2 := by simpa only [neg_sq] using hv
  have pos := upper_hinge a hi hξ hv (show (1800 : ℝ) < 2016 by norm_num)
  have neg := upper_hinge (fun i => -a i) hi hξ hn (show (1800 : ℝ) < 2081 by norm_num)
  simp only [neg_mul, Finset.sum_neg_distrib, le_neg] at neg
  rw [add_mul, ← show (2016 : ℝ) - 1800 = 216 by norm_num,
    ← show (2081 : ℝ) - 1800 = 281 by norm_num]
  exact (measureReal_union_le _ _).trans (add_le_add pos neg)

end AkitaOriginal
