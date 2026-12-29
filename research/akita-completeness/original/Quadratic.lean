import PaperLib.Probability.Concentration.SubgaussianQuadraticForm

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator NNReal

namespace AkitaOriginal

theorem high_plane (z : ℤ) :
    42325 * (((z + 8) / 16 + 8) / 16) ^ 2 ≤ z ^ 2 + 27925 := by
  let k := |((z + 8) / 16 + 8) / 16|
  have h : 256 * k - 136 ≤ |z| := by
    unfold k
    cases abs_cases (((z + 8) / 16 + 8) / 16) <;>
      cases abs_cases z <;> omega
  rw [← sq_abs (((z + 8) / 16 + 8) / 16)]
  change 42325 * k ^ 2 ≤ _
  by_cases hk : k = 0
  · rw [hk]
    nlinarith [sq_nonneg z]
  have hp := abs_nonneg (((z + 8) / 16 + 8) / 16)
  change 0 ≤ k at hp
  have ho : 1 ≤ k := by omega
  have hv : 0 ≤ (k - 1) * (k - 2) := by
    by_cases he : k = 1
    · simp [he]
    · exact mul_nonneg (by omega) (by omega)
  have hs := pow_le_pow_left₀ (by omega) h 2
  rw [sq_abs] at hs
  nlinarith only [hs, hv, ho]

variable {H ι Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def bitScale (i : Fin 4) : ℝ := (2 : ℝ) ^ i.val / 2

theorem centered_digit {ε : Fin 4 → Ω → ℝ} (hi : iIndepFun ε μ)
    (hl : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure μ) :
    HasSubgaussianMGF (fun ω => ∑ i, bitScale i * ε i ω) (85 / 4) μ := by
  let v : Fin 4 → ℝ≥0 := fun i => ⟨bitScale i ^ 2, sq_nonneg (bitScale i)⟩
  have he : ∑ i, v i = (85 / 4 : ℝ≥0) := by
    rw [Fin.sum_univ_four]
    apply NNReal.eq
    push_cast
    norm_num [v, bitScale]
    change (1 : ℝ) / 4 + 1 + 4 + 16 = 85 / 4
    norm_num
  rw [← he]
  have hs : iIndepFun (fun i ω => bitScale i * ε i ω) μ :=
    hi.comp (fun i (x : ℝ) => bitScale i * x) (fun _ => measurable_const.mul measurable_id)
  apply HasSubgaussianMGF.sum_of_iIndepFun hs
  intro i _
  have h := (hasSubgaussianMGF_of_hasLaw_rademacherMeasure (hl i)).const_mul (bitScale i)
  change HasSubgaussianMGF _ (v i * 1) μ at h
  rwa [mul_one] at h

theorem donor_high [IsProbabilityMeasure μ] (u : ι → H) (z : H) {X : ι → Ω → ℝ}
    (hi : iIndepFun X μ) (hx : ∀ i, HasSubgaussianMGF (X i) (85 / 4) μ)
    (hn : innerGramMatrix u ≠ 0)
    (ht : (innerGramMatrix u).trace ≤ 361088)
    (hf : (innerGramMatrix u * innerGramMatrix u).trace ≤ 4000 * 361088)
    (ho : ‖innerGramMatrix u‖ ≤ 4000) (hz : ‖z‖ ≤ 4500)
    (cost : Ω → ℝ)
    (bound : ∀ ω, 42325 * cost ω ≤ ‖z + ∑ i, X i ω • u i‖ ^ 2 + 448 * 27925) :
    μ.real {ω | 3250 ≤ cost ω} ≤ Real.exp (-112) := by
  have h := hi.measureReal_quadForm_ge_le_of_hasSubgaussianMGF hx
    (innerGramMatrix_posSemidef u) (by norm_num) hn (t := 112) (by norm_num)
  refine le_trans (measureReal_mono ?_) h
  intro ω hω
  change 3250 ≤ cost ω at hω
  simp only [Set.mem_ofPred_eq]
  rw [← norm_sq_sum_smul_eq_quadForm]
  push_cast
  have hr : Real.sqrt ((innerGramMatrix u * innerGramMatrix u).trace * 112) ≤ 402220 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · linarith only [hf]
  have hc : 11120 ≤ ‖z + ∑ i, X i ω • u i‖ := by
    nlinarith only [bound ω, hω, norm_nonneg (z + ∑ i, X i ω • u i)]
  have hsum : 6620 ≤ ‖∑ i, X i ω • u i‖ := by
    linarith only [hz, hc, norm_add_le z (∑ i, X i ω • u i)]
  nlinarith only [ht, ho, hr, hsum]

end AkitaOriginal
