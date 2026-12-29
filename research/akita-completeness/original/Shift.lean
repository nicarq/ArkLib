import Quadratic

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace AkitaOriginal

variable {H ι Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

theorem subgaussian_threshold {Y : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF Y c μ) (d t : ℝ) (hd : 0 < d) (ht : 0 ≤ t) (hc : c ≤ d) :
    μ.real {ω | Real.sqrt (2 * d * t) ≤ Y ω} ≤ Real.exp (-t) := by
  let v : ℝ≥0 := ⟨d, hd.le⟩
  have h' : HasSubgaussianMGF Y v μ := by
    refine ⟨h.integrable_exp_mul, fun s => (h.mgf_le s).trans (Real.exp_le_exp.mpr ?_)⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (by norm_num)
  refine (h'.measure_ge_le (Real.sqrt_nonneg _)).trans ?_
  rw [Real.sq_sqrt (by positivity)]
  change Real.exp (-(2 * d * t) / (2 * d)) ≤ Real.exp (-t)
  rw [neg_div, mul_div_cancel_left₀ _ (by positivity)]

theorem shifted_direction {X : ι → Ω → ℝ} (u : ι → H) (z : H)
    (hi : iIndepFun X μ) (hx : ∀ i, HasSubgaussianMGF (X i) (85 / 4) μ)
    (v t : ℝ) (hv : 0 < v) (ht : 0 ≤ t)
    (hd : (85 / 4 : ℝ) * ∑ i, ⟪z, u i⟫ ^ 2 ≤ v) :
    μ.real {ω | Real.sqrt (8 * v * t) ≤ 2 * ⟪z, ∑ i, X i ω • u i⟫} ≤
      Real.exp (-t) := by
  let a i := 2 * ⟪z, u i⟫
  let c : ι → ℝ≥0 := fun i => ⟨(a i) ^ 2, sq_nonneg _⟩ * (85 / 4)
  have hi' : iIndepFun (fun i ω => a i * X i ω) μ :=
    hi.comp (fun i (x : ℝ) => a i * x) (fun _ => measurable_const.mul measurable_id)
  have hs := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) (c := c)
    hi' (fun i _ => (hx i).const_mul (a i))
  have hc : (↑(∑ i, c i) : ℝ) ≤ 4 * v := by
    simp only [c, a]
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_of_eq ?_
    change (2 * ⟪z, u i⟫) ^ 2 * (↑((85 / 4) : ℝ≥0) : ℝ) = _
    push_cast
    ring
  have h := subgaussian_threshold hs _ _ (by positivity : 0 < 4 * v) ht hc
  rw [show 2 * (4 * v) * t = 8 * v * t by ring] at h
  simpa only [a, inner_sum, real_inner_smul_right, Finset.mul_sum, mul_assoc,
    mul_left_comm, mul_comm] using h

theorem shifted_quadratic [IsProbabilityMeasure μ] [DecidableEq ι]
    {X : ι → Ω → ℝ} (u : ι → H) (z : H)
    (hi : iIndepFun X μ) (hx : ∀ i, HasSubgaussianMGF (X i) (85 / 4) μ)
    (hn : innerGramMatrix u ≠ 0)
    (v t : ℝ) (hv : 0 < v) (ht : 0 ≤ t)
    (hd : (85 / 4 : ℝ) * ∑ i, ⟪z, u i⟫ ^ 2 ≤ v) :
    let A := innerGramMatrix u
    μ.real {ω | ‖z‖ ^ 2 + Real.sqrt (8 * v * t) +
      85 / 4 * (A.trace + 2 * Real.sqrt ((A * A).trace * t) + 2 * ‖A‖ * t)
      ≤ ‖z + ∑ i, X i ω • u i‖ ^ 2} ≤ 2 * Real.exp (-t) := by
  have hq := hi.measureReal_quadForm_ge_le_of_hasSubgaussianMGF hx
    (innerGramMatrix_posSemidef u) (by norm_num) hn ht
  have hd' := shifted_direction u z hi hx v t hv ht hd
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hd' hq))
  intro ω hw
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hw ⊢
  rw [norm_add_sq_real] at hw
  rw [← norm_sq_sum_smul_eq_quadForm]
  push_cast
  by_contra! h
  linarith only [hw, h.1, h.2]

end AkitaOriginal
