import Mathlib

/-! Bernstein's inequality (Boucheron, Lugosi and Massart 2013, Corollary 2.11, in the form
`exp (-t² / (2 (V + M t / 3)))`), the bridge between `Chain.FinProb` and Mathlib measures, and the
three numeric tails of `offset/completeness-v2.md` that rest on it: `tail_LF` (Lemma 5.4 Step 2),
`tail_5` (Section 7.4) and `tail_T` (Section 7.6).

The declarations of namespace `Chain` up to `cond_le_of_forall_masks` restate
`offset/swarm/s15-lean-probability/Chain.lean` with identical text, and `AkitaOffset.uniformPr`
restates `offset/lean-plan/Target.lean`, because `lean-check.sh` checks one file. -/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical

noncomputable section

namespace Bernstein

/-! ### The scalar inequality -/

private lemma exp_mul_one_sub_le_one (y : ℝ) : Real.exp y * (1 - y) ≤ 1 := by
  have h := Real.add_one_le_exp (-y)
  have h1 : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos y).le]

private lemma hasDerivAt_psi (y : ℝ) :
    HasDerivAt (fun y : ℝ => 2 + y - Real.exp y * (2 - y)) (1 - Real.exp y * (1 - y)) y := by
  have h := ((hasDerivAt_id' y).const_add 2).sub
    ((Real.hasDerivAt_exp y).mul ((hasDerivAt_const y (2 : ℝ)).sub (hasDerivAt_id' y)))
  exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)

private lemma psi_monotone : Monotone (fun y : ℝ => 2 + y - Real.exp y * (2 - y)) :=
  monotone_of_deriv_nonneg (fun y => (hasDerivAt_psi y).differentiableAt) fun y => by
    rw [(hasDerivAt_psi y).deriv]
    linarith [exp_mul_one_sub_le_one y]

private lemma hasDerivAt_phi (y : ℝ) :
    HasDerivAt (fun y : ℝ => 1 + 2 / 3 * y + 1 / 6 * (y * y) - Real.exp y * (1 - 1 / 3 * y))
      ((2 + y - Real.exp y * (2 - y)) / 3) y := by
  have h := ((((hasDerivAt_id' y).const_mul (2 / 3 : ℝ)).const_add 1).add
      (((hasDerivAt_id' y).mul (hasDerivAt_id' y)).const_mul (1 / 6 : ℝ))).sub
    ((Real.hasDerivAt_exp y).mul
      ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id' y).const_mul (1 / 3 : ℝ))))
  exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)

private lemma phi_nonneg (y : ℝ) :
    0 ≤ 1 + 2 / 3 * y + 1 / 6 * (y * y) - Real.exp y * (1 - 1 / 3 * y) := by
  set φ : ℝ → ℝ := fun y => 1 + 2 / 3 * y + 1 / 6 * (y * y) - Real.exp y * (1 - 1 / 3 * y)
    with hφ
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hdiff : Differentiable ℝ φ := fun y => (hasDerivAt_phi y).differentiableAt
  have hderiv : ∀ y, deriv φ y = (2 + y - Real.exp y * (2 - y)) / 3 :=
    fun y => (hasDerivAt_phi y).deriv
  change 0 ≤ φ y
  rcases le_total 0 y with hy | hy
  · have hmono : MonotoneOn φ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun x hx => by
          rw [interior_Ici] at hx
          rw [hderiv]
          have h : 2 + 0 - Real.exp 0 * (2 - 0) ≤ 2 + x - Real.exp x * (2 - x) :=
            psi_monotone (le_of_lt hx)
          rw [Real.exp_zero] at h
          exact div_nonneg (by linarith) (by norm_num)
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
    linarith
  · have hanti : AntitoneOn φ (Set.Iic 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun x hx => by
          rw [interior_Iic] at hx
          rw [hderiv]
          have h : 2 + x - Real.exp x * (2 - x) ≤ 2 + 0 - Real.exp 0 * (2 - 0) :=
            psi_monotone (le_of_lt hx)
          rw [Real.exp_zero] at h
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
    have := hanti (Set.mem_Iic.2 hy) (Set.mem_Iic.2 le_rfl) hy
    linarith

/-- For `y ≤ b < 3`, `exp y ≤ 1 + y + y² / (2 (1 - b / 3))`. -/
theorem exp_le_one_add_add_sq {y b : ℝ} (hy : y ≤ b) (hb : b < 3) :
    Real.exp y ≤ 1 + y + y ^ 2 / (2 * (1 - b / 3)) := by
  have hc : 0 < 1 - y / 3 := by linarith
  have hd : 0 < 1 - b / 3 := by linarith
  have hφ := phi_nonneg y
  have h1 : Real.exp y ≤ 1 + y + y ^ 2 / (2 * (1 - y / 3)) := by
    have e : 1 + y + y ^ 2 / (2 * (1 - y / 3))
        = ((1 + y) * (1 - y / 3) + y ^ 2 / 2) / (1 - y / 3) := by
      have h3 : (3 : ℝ) - y ≠ 0 := by linarith
      field_simp
    rw [e, le_div_iff₀ hc]
    nlinarith
  have h2 : y ^ 2 / (2 * (1 - y / 3)) ≤ y ^ 2 / (2 * (1 - b / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg y) (by linarith) (by linarith)
  linarith

/-! ### Bernstein's inequality over a probability measure -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The moment generating function of a centred variable bounded above by `M`, for
`0 ≤ l < 3 / M`. -/
theorem mgf_le_of_le [IsProbabilityMeasure μ] {Y : Ω → ℝ} {M l : ℝ} (hL2 : MemLp Y 2 μ)
    (hc : ∫ ω, Y ω ∂μ = 0) (hM : ∀ ω, Y ω ≤ M) (hl : 0 ≤ l) (hlM : l * M < 3) :
    mgf Y μ l ≤ Real.exp (l ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / (2 * (1 - l * M / 3))) := by
  have hint1 : Integrable Y μ := hL2.integrable one_le_two
  have hint2 : Integrable (fun ω => Y ω ^ 2) μ := hL2.integrable_sq
  set c : ℝ := l ^ 2 / (2 * (1 - l * M / 3)) with hcdef
  have hbound : ∀ ω, Real.exp (l * Y ω) ≤ 1 + l * Y ω + c * Y ω ^ 2 := fun ω => by
    have h := exp_le_one_add_add_sq (mul_le_mul_of_nonneg_left (hM ω) hl) hlM
    have e : c * Y ω ^ 2 = (l * Y ω) ^ 2 / (2 * (1 - l * M / 3)) := by
      rw [hcdef]
      ring
    rw [e]
    exact h
  have hexp : Integrable (fun ω => Real.exp (l * Y ω)) μ := by
    refine (integrable_const (Real.exp (l * M))).mono'
      (Real.measurable_exp.comp_aemeasurable
        (hL2.aestronglyMeasurable.aemeasurable.const_mul l)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM ω) hl)
  have hR : ∫ ω, (1 + l * Y ω + c * Y ω ^ 2) ∂μ = 1 + c * ∫ ω, Y ω ^ 2 ∂μ := by
    have h1 : ∫ ω, (1 + l * Y ω + c * Y ω ^ 2) ∂μ
        = ∫ ω, (1 + l * Y ω) ∂μ + ∫ ω, c * Y ω ^ 2 ∂μ :=
      integral_add (f := fun ω => 1 + l * Y ω) (g := fun ω => c * Y ω ^ 2)
        ((integrable_const 1).add (hint1.const_mul l)) (hint2.const_mul c)
    have h2 : ∫ ω, (1 + l * Y ω) ∂μ = ∫ _ω, (1 : ℝ) ∂μ + ∫ ω, l * Y ω ∂μ :=
      integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => l * Y ω) (integrable_const 1)
        (hint1.const_mul l)
    rw [h1, h2, integral_const_mul, integral_const_mul, hc]
    simp
  calc mgf Y μ l = ∫ ω, Real.exp (l * Y ω) ∂μ := rfl
    _ ≤ ∫ ω, (1 + l * Y ω + c * Y ω ^ 2) ∂μ :=
        integral_mono hexp
          (((integrable_const 1).add (hint1.const_mul l)).add (hint2.const_mul c)) hbound
    _ = 1 + c * ∫ ω, Y ω ^ 2 ∂μ := hR
    _ ≤ Real.exp (c * ∫ ω, Y ω ^ 2 ∂μ) := by
        have := Real.add_one_le_exp (c * ∫ ω, Y ω ^ 2 ∂μ)
        linarith
    _ = Real.exp (l ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / (2 * (1 - l * M / 3))) := by
        rw [hcdef]
        ring_nf

/-- **Bernstein's inequality**, centred form: independent variables with mean zero, each bounded
above by `M`, with second moments summing to at most `V`. -/
theorem measure_sum_ge_le_centered [IsProbabilityMeasure μ] {ι : Type*} {Y : ι → Ω → ℝ}
    (s : Finset ι) {V M t : ℝ} (hindep : iIndepFun Y μ) (hL2 : ∀ i, MemLp (Y i) 2 μ)
    (hc : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 0) (hM : ∀ i ∈ s, ∀ ω, Y i ω ≤ M)
    (hV : ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ ≤ V) (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i ∈ s, Y i ω} ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  have hW0 : 0 < V + M * t / 3 := by positivity
  set W : ℝ := V + M * t / 3 with hW
  set l : ℝ := t / W with hldef
  have hl : 0 ≤ l := div_nonneg ht hW0.le
  have hlM : l * M < 3 := by
    rw [hldef, div_mul_eq_mul_div, div_lt_iff₀ hW0, hW]
    nlinarith
  have hd : 1 - l * M / 3 = V / W := by
    rw [hldef, hW]
    field_simp
    ring
  have hmeas : ∀ i, AEMeasurable (Y i) μ := fun i => (hL2 i).aestronglyMeasurable.aemeasurable
  have hmgf : mgf (∑ i ∈ s, Y i) μ l ≤ Real.exp (l ^ 2 * V / (2 * (1 - l * M / 3))) := by
    rw [hindep.mgf_sum₀ hmeas s]
    calc ∏ i ∈ s, mgf (Y i) μ l
        ≤ ∏ i ∈ s, Real.exp (l ^ 2 * (∫ ω, Y i ω ^ 2 ∂μ) / (2 * (1 - l * M / 3))) :=
          Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i hi =>
            mgf_le_of_le (hL2 i) (hc i hi) (hM i hi) hl hlM
      _ = Real.exp (∑ i ∈ s, l ^ 2 * (∫ ω, Y i ω ^ 2 ∂μ) / (2 * (1 - l * M / 3))) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (l ^ 2 * V / (2 * (1 - l * M / 3))) := by
          refine Real.exp_le_exp.2 ?_
          rw [← Finset.sum_div, ← Finset.mul_sum]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (sq_nonneg l)) ?_
          rw [hd]
          positivity
  have hint : Integrable (fun ω => Real.exp (l * (∑ i ∈ s, Y i) ω)) μ := by
    refine (integrable_const (Real.exp (l * (s.card * M)))).mono'
      (Real.measurable_exp.comp_aemeasurable
        ((Finset.aemeasurable_sum s fun i _ => hmeas i).const_mul l)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl)
    rw [Finset.sum_apply]
    calc ∑ i ∈ s, Y i ω ≤ ∑ _i ∈ s, M := Finset.sum_le_sum fun i hi => hM i hi ω
      _ = s.card * M := by simp
  have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i ∈ s, Y i) t hl hint
  have hset : {ω | t ≤ ∑ i ∈ s, Y i ω} = {ω | t ≤ (∑ i ∈ s, Y i) ω} := by
    ext ω
    simp [Finset.sum_apply]
  rw [hset]
  refine hch.trans ?_
  calc Real.exp (-l * t) * mgf (∑ i ∈ s, Y i) μ l
      ≤ Real.exp (-l * t) * Real.exp (l ^ 2 * V / (2 * (1 - l * M / 3))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-(t ^ 2) / (2 * W)) := by
        rw [← Real.exp_add, hd, hldef]
        congr 1
        field_simp
        ring

/-- **Bernstein's inequality** (Boucheron, Lugosi and Massart 2013, Corollary 2.11): independent
variables with `X i - E (X i) ≤ M`, means summing to at most `m` and variances summing to at most
`V`. -/
theorem measure_sum_ge_le [IsProbabilityMeasure μ] {ι : Type*} {X : ι → Ω → ℝ}
    (s : Finset ι) {m V M t : ℝ} (hindep : iIndepFun X μ) (hL2 : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ m) (hM : ∀ i ∈ s, ∀ ω, X i ω - ∫ ω, X i ω ∂μ ≤ M)
    (hV : ∑ i ∈ s, variance (X i) μ ≤ V) (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    μ.real {ω | m + t ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  have hYindep : iIndepFun (fun i ω => X i ω - ∫ ω, X i ω ∂μ) μ :=
    hindep.comp (fun i x => x - ∫ ω, X i ω ∂μ) fun i => measurable_id.sub_const _
  have hYL2 : ∀ i, MemLp (fun ω => X i ω - ∫ ω, X i ω ∂μ) 2 μ :=
    fun i => (hL2 i).sub (memLp_const _)
  have hYc : ∀ i ∈ s, ∫ ω, (X i ω - ∫ ω, X i ω ∂μ) ∂μ = 0 := fun i _ => by
    rw [integral_sub ((hL2 i).integrable one_le_two) (integrable_const _)]
    simp
  have hYV : ∑ i ∈ s, ∫ ω, (X i ω - ∫ ω, X i ω ∂μ) ^ 2 ∂μ ≤ V := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hV
    exact (variance_eq_integral (hL2 i).aestronglyMeasurable.aemeasurable).symm
  refine le_trans (measureReal_mono fun ω hω => ?_)
    (measure_sum_ge_le_centered s hYindep hYL2 hYc hM hYV hV0 hM0 ht)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [Finset.sum_sub_distrib]
  linarith

end Bernstein

/-! ### `Chain.lean` and `Target.lean`, restated -/

namespace AkitaOffset

/-- The probability of `A` under the uniform law on a finite nonempty type. -/
def uniformPr (Ω : Type*) [Fintype Ω] (A : Ω → Prop) [DecidablePred A] : ℝ :=
  (#(univ.filter A) : ℝ) / Fintype.card Ω

end AkitaOffset

namespace Chain

/-- A finite probability space. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  sum_one : ∑ ω, w ω = 1

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

/-- Expectation. -/
def E (X : Ω → ℝ) : ℝ := ∑ ω, P.w ω * X ω

/-- Probability of an event. -/
def Pr (A : Ω → Prop) : ℝ := P.E fun ω => if A ω then 1 else 0

lemma E_mono {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) : P.E X ≤ P.E Y :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nonneg ω)

lemma E_const (c : ℝ) : P.E (fun _ => c) = c := by
  simp [E, ← sum_mul, P.sum_one]

lemma E_mul_const (c : ℝ) (X : Ω → ℝ) : P.E (fun ω => X ω * c) = P.E X * c := by
  simp only [E, sum_mul]
  exact sum_congr rfl fun ω _ => by ring

lemma E_le_of_le {X : Ω → ℝ} {c : ℝ} (h : ∀ ω, X ω ≤ c) : P.E X ≤ c :=
  (P.E_mono h).trans_eq (P.E_const c)

section Products

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Draw `a` from `P`, then `b` from the kernel `Q a`. -/
def prod (P : FinProb α) (Q : α → FinProb β) : FinProb (α × β) where
  w p := P.w p.1 * (Q p.1).w p.2
  nonneg p := mul_nonneg (P.nonneg p.1) ((Q p.1).nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp [← mul_sum, sum_one]

lemma E_prod (P : FinProb α) (Q : α → FinProb β) (X : α × β → ℝ) :
    (P.prod Q).E X = P.E fun a => (Q a).E fun b => X (a, b) := by
  simp only [E, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

lemma Pr_prod (P : FinProb α) (Q : α → FinProb β) (A : α × β → Prop) :
    (P.prod Q).Pr A = P.E fun a => (Q a).Pr fun b => A (a, b) :=
  E_prod P Q _

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]

/-- Independent coordinates with laws `Q i`. -/
def pi (Q : ι → FinProb D) : FinProb (ι → D) where
  w x := ∏ i, (Q i).w (x i)
  nonneg x := prod_nonneg fun i _ => (Q i).nonneg (x i)
  sum_one := by
    have h := Finset.prod_univ_sum (fun _ : ι => (univ : Finset D)) fun i d => (Q i).w d
    simp only [Fintype.piFinset_univ, sum_one, prod_const_one] at h
    exact h.symm

end Products

end FinProb

/-- The supremum step of the ratio form. An attempt is `(m, o)` with `o` independent of the
masks `m`, and `A'` reads only `m`. A bound `c` on the `o`-average of `f̄` for every `m` bounds
the conditional expectation given `A'`. -/
theorem cond_le_of_forall_masks {Mk O : Type*} [Fintype Mk] [Fintype O]
    (ΛM : FinProb Mk) (ΛO : FinProb O) (A' : Mk → Prop) (fbar : Mk × O → ℝ) {c : ℝ}
    (h : ∀ m, A' m → (ΛO.E fun o => fbar (m, o)) ≤ c) :
    (ΛM.prod fun _ => ΛO).E (fun ω => if A' ω.1 then fbar ω else 0)
      ≤ (ΛM.prod fun _ => ΛO).Pr (fun ω => A' ω.1) * c := by
  rw [FinProb.E_prod, FinProb.Pr_prod, ← FinProb.E_mul_const]
  refine ΛM.E_mono fun m => ?_
  by_cases hm : A' m
  · simpa [hm, FinProb.Pr, FinProb.E_const] using h m hm
  · simp [hm, FinProb.Pr, FinProb.E_const]

/-! ### The bridge between `FinProb` and measures -/

namespace FinProb

section Bridge

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]

/-- The measure with mass `P.w ω` at `ω`. -/
def toMeasure (P : FinProb Ω) : Measure Ω := ∑ ω, ENNReal.ofReal (P.w ω) • Measure.dirac ω

instance (P : FinProb Ω) : IsProbabilityMeasure P.toMeasure :=
  ⟨by
    simp only [toMeasure, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => P.nonneg ω, P.sum_one, ENNReal.ofReal_one]⟩

variable [MeasurableSingletonClass Ω] (P : FinProb Ω)

theorem toMeasure_singleton (ω : Ω) : P.toMeasure {ω} = ENNReal.ofReal (P.w ω) := by
  simp only [toMeasure, sum_apply, smul_apply, MeasurableSet.singleton, Measure.dirac_apply',
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

theorem toMeasure_real_singleton (ω : Ω) : P.toMeasure.real {ω} = P.w ω := by
  rw [measureReal_def, toMeasure_singleton, ENNReal.toReal_ofReal (P.nonneg ω)]

/-- Expectations under `P` are integrals against `P.toMeasure`. -/
theorem integral_toMeasure (X : Ω → ℝ) : ∫ ω, X ω ∂P.toMeasure = P.E X := by
  rw [integral_fintype Integrable.of_finite]
  simp only [toMeasure_real_singleton, smul_eq_mul, E]

/-- Probabilities under `P` are measures under `P.toMeasure`. -/
theorem toMeasure_real (A : Ω → Prop) : P.toMeasure.real {ω | A ω} = P.Pr A := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_toMeasure]
  unfold Pr
  congr 1

/-- The weights of a probability measure on a finite type. -/
def ofMeasure (μ : Measure Ω) [IsProbabilityMeasure μ] : FinProb Ω where
  w ω := μ.real {ω}
  nonneg _ := measureReal_nonneg
  sum_one := by simp

theorem toMeasure_ofMeasure (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (ofMeasure μ).toMeasure = μ :=
  Measure.ext_of_singleton fun ω => by
    rw [toMeasure_singleton]
    exact ENNReal.ofReal_toReal (measure_ne_top μ {ω})

theorem ofMeasure_toMeasure : ofMeasure P.toMeasure = P := by
  obtain ⟨w, h1, h2⟩ := P
  simp only [ofMeasure, FinProb.mk.injEq]
  funext ω
  exact toMeasure_real_singleton ⟨w, h1, h2⟩ ω

/-- Integrals against a probability measure on a finite type are `FinProb` expectations. -/
theorem ofMeasure_E (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) :
    (ofMeasure μ).E X = ∫ ω, X ω ∂μ := by
  rw [← integral_toMeasure, toMeasure_ofMeasure]

/-- Measures of events under a probability measure on a finite type are `FinProb`
probabilities. -/
theorem ofMeasure_Pr (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → Prop) :
    (ofMeasure μ).Pr A = μ.real {ω | A ω} := by
  rw [← toMeasure_real, toMeasure_ofMeasure]

end Bridge

section Uniform

variable (Ω : Type*) [Fintype Ω] [Nonempty Ω]

/-- The uniform law. -/
def uniform : FinProb Ω where
  w _ := 1 / Fintype.card Ω
  nonneg _ := by positivity
  sum_one := by simp

/-- `Target.lean`'s counting probability is the probability under `uniform`. -/
theorem uniform_Pr (A : Ω → Prop) : (uniform Ω).Pr A = AkitaOffset.uniformPr Ω A := by
  simp only [Pr, E, uniform, AkitaOffset.uniformPr, mul_ite, mul_one, mul_zero,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The uniform law as a measure is Mathlib's `uniformOn Set.univ`. -/
theorem toMeasure_uniform [MeasurableSpace Ω] [MeasurableSingletonClass Ω] :
    (uniform Ω).toMeasure = uniformOn Set.univ :=
  Measure.ext_of_singleton fun ω => by
    rw [toMeasure_singleton, uniformOn_univ, Measure.count_singleton]
    simp only [uniform]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_natCast]

end Uniform

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → Type*} [∀ i, Fintype (D i)]

/-- Independent coordinates of different types with laws `Q i`. With a constant family of types
this is `pi` (`pi_eq_piD`). -/
def piD (Q : ∀ i, FinProb (D i)) : FinProb (∀ i, D i) where
  w x := ∏ i, (Q i).w (x i)
  nonneg x := prod_nonneg fun i _ => (Q i).nonneg (x i)
  sum_one := by
    have h := Finset.prod_univ_sum (fun i => (univ : Finset (D i))) fun i d => (Q i).w d
    simp only [Fintype.piFinset_univ, sum_one, prod_const_one] at h
    exact h.symm

theorem pi_eq_piD {D : Type*} [Fintype D] (Q : ι → FinProb D) : pi Q = piD Q := rfl

/-- The uniform law on a product is the product of the uniform laws. -/
theorem piD_uniform [∀ i, Nonempty (D i)] :
    piD (fun i => uniform (D i)) = uniform (∀ i, D i) := by
  simp only [piD, uniform, FinProb.mk.injEq]
  funext x
  rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]

/-- The uniform law on a pair is the product of the uniform laws. -/
theorem prod_uniform {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (uniform α).prod (fun _ => uniform β) = uniform (α × β) := by
  simp only [prod, uniform, FinProb.mk.injEq]
  funext x
  rw [Fintype.card_prod, Nat.cast_mul]
  field_simp

variable [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)]

/-- `piD` is Mathlib's product measure. -/
theorem toMeasure_piD (Q : ∀ i, FinProb (D i)) :
    (piD Q).toMeasure = Measure.pi fun i => (Q i).toMeasure :=
  Measure.ext_of_singleton fun x => by
    rw [toMeasure_singleton, Measure.pi_singleton]
    simp only [toMeasure_singleton, piD]
    exact ENNReal.ofReal_prod_of_nonneg fun i _ => (Q i).nonneg _

/-- Functions of distinct coordinates are independent under `piD`. -/
theorem iIndepFun_piD (Q : ∀ i, FinProb (D i)) (X : ∀ i, D i → ℝ) :
    iIndepFun (fun i (x : ∀ i, D i) => X i (x i)) (piD Q).toMeasure := by
  rw [toMeasure_piD]
  exact iIndepFun_pi fun i => Measurable.of_discrete.aemeasurable

/-- The law of one coordinate under `piD`. -/
theorem integral_piD_eval (Q : ∀ i, FinProb (D i)) (i : ι) (f : D i → ℝ) :
    ∫ x, f (x i) ∂(piD Q).toMeasure = (Q i).E f := by
  rw [toMeasure_piD, integral_comp_eval (μ := fun i => (Q i).toMeasure)
    (Measurable.of_discrete.aestronglyMeasurable), integral_toMeasure]

end Pi

end FinProb

end Chain

/-! ### Certified exponentials -/

namespace Bernstein

/-- `exp (-x) ≤ c` from `k + f ≤ x`, the lower bound `2.7182818283 < e` and a Taylor partial sum
of `exp f`. -/
theorem exp_neg_le (k n : ℕ) {f x c : ℝ} (hf : 0 ≤ f) (hx : k + f ≤ x) (hc : 0 ≤ c)
    (h : 1 ≤ c * ((2.7182818283 : ℝ) ^ k * ∑ i ∈ range n, f ^ i / (i.factorial : ℝ))) :
    Real.exp (-x) ≤ c := by
  have h1 : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k
  have h2 := Real.sum_le_exp_of_nonneg hf n
  have h3 : Real.exp k * Real.exp f ≤ Real.exp x := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 hx
  have h4 : (2.7182818283 : ℝ) ^ k * ∑ i ∈ range n, f ^ i / (i.factorial : ℝ)
      ≤ Real.exp k * Real.exp f :=
    mul_le_mul h1 h2 (sum_nonneg fun i _ => by positivity) (Real.exp_pos _).le
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  exact h.trans (mul_le_mul_of_nonneg_left (h4.trans h3) hc)

/-- `tail_LF(δ_F)` of completeness-v2.md Lemma 5.4 Step 2 at `V_LF ≤ 2,838,639,496`,
`M_LF ≤ 2,051`, `δ_F = 192,871`. -/
theorem tail_LF_le :
    Real.exp (-((192871 : ℝ) ^ 2) / (2 * (2838639496 + 2051 * 192871 / 3))) ≤ 0.001908489 := by
  rw [neg_div]
  refine exp_neg_le 6 14 (f := 0.2614434512) (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `tail_5(E*_5 - μ_5)` of completeness-v2.md Section 7.4 at `V_5 ≤ 22,595,696,813`,
`M_5 ≤ 6,830`, `δ_5 = 572,607`. -/
theorem tail_5_le :
    Real.exp (-((572607 : ℝ) ^ 2) / (2 * (22595696813 + 6830 * 572607 / 3))) ≤ 0.001049355 := by
  rw [neg_div]
  refine exp_neg_le 6 14 (f := 0.85958) (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `tail_T(x_T - m*)` of completeness-v2.md Section 7.6 at `V_T ≤ 17,413,516,453`,
`M_T ≤ 6,830`, `x_T - m* ≥ 1,400,000`. -/
theorem tail_T_le :
    Real.exp (-((1400000 : ℝ) ^ 2) / (2 * (17413516453 + 6830 * 1400000 / 3)))
      ≤ 2.189 / 10 ^ 21 := by
  rw [neg_div]
  refine exp_neg_le 47 14 (f := 0.57085) (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

end Bernstein

/-! ### Bernstein's inequality over `FinProb` products -/

namespace Chain

namespace FinProb

/-- Variance. -/
def Var {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (X : Ω → ℝ) : ℝ :=
  P.E fun ω => (X ω - P.E X) ^ 2

section BernsteinPi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → Type*} [∀ i, Fintype (D i)]

/-- **Bernstein's inequality on a finite product space.** Unit `i` is a function `X i` of
coordinate `i` alone, with `X i - E (X i) ≤ M`; the means sum to at most `m` and the variances to
at most `V`. -/
theorem bernstein_piD (Q : ∀ i, FinProb (D i)) (X : ∀ i, D i → ℝ) {m V M t : ℝ}
    (hmean : ∑ i, (Q i).E (X i) ≤ m) (hM : ∀ i d, X i d - (Q i).E (X i) ≤ M)
    (hV : ∑ i, (Q i).Var (X i) ≤ V) (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    (piD Q).Pr (fun x => m + t ≤ ∑ i, X i (x i))
      ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  let _ : ∀ i, MeasurableSpace (D i) := fun _ => ⊤
  have : ∀ i, MeasurableSingletonClass (D i) :=
    fun _ => ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hint : ∀ i, ∫ x, X i (x i) ∂(piD Q).toMeasure = (Q i).E (X i) :=
    fun i => integral_piD_eval Q i (X i)
  rw [← toMeasure_real]
  refine Bernstein.measure_sum_ge_le (μ := (piD Q).toMeasure)
    (X := fun i (x : ∀ i, D i) => X i (x i)) univ (iIndepFun_piD Q X)
    (fun i => MemLp.of_discrete) ?_ ?_ ?_ hV0 hM0 ht
  · simpa only [hint] using hmean
  · intro i _ x
    rw [hint]
    exact hM i (x i)
  · refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hV
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hint]
    exact integral_piD_eval Q i fun d => (X i d - (Q i).E (X i)) ^ 2

/-- `bernstein_piD` for `Chain.lean`'s `pi`. -/
theorem bernstein_pi {D : Type*} [Fintype D] (Q : ι → FinProb D) (X : ι → D → ℝ) {m V M t : ℝ}
    (hmean : ∑ i, (Q i).E (X i) ≤ m) (hM : ∀ i d, X i d - (Q i).E (X i) ≤ M)
    (hV : ∑ i, (Q i).Var (X i) ≤ V) (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    (pi Q).Pr (fun x => m + t ≤ ∑ i, X i (x i))
      ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) :=
  bernstein_piD Q X hmean hM hV hV0 hM0 ht

/-- **Conditional form.** The history `h` has law `μ`; given `h` the units are independent with
laws `Q h i`, and the unit functions may depend on `h`. If the hypotheses hold on every history
of `G` with the same `m`, `V`, `M`, the tail bound holds jointly with `G`. -/
theorem bernstein_cond {H : Type*} [Fintype H] (μ : FinProb H) (Q : H → ∀ i, FinProb (D i))
    (X : H → ∀ i, D i → ℝ) (G : H → Prop) {m V M t : ℝ}
    (hmean : ∀ h, G h → ∑ i, (Q h i).E (X h i) ≤ m)
    (hM : ∀ h, G h → ∀ i d, X h i d - (Q h i).E (X h i) ≤ M)
    (hV : ∀ h, G h → ∑ i, (Q h i).Var (X h i) ≤ V) (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    (μ.prod fun h => piD (Q h)).Pr (fun p => G p.1 ∧ m + t ≤ ∑ i, X p.1 i (p.2 i))
      ≤ μ.Pr G * Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  rw [Pr_prod, show μ.Pr G * Real.exp (-(t ^ 2) / (2 * (V + M * t / 3)))
    = μ.E (fun h => (if G h then 1 else 0) * Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))))
    from (μ.E_mul_const _ _).symm]
  refine μ.E_mono fun h => ?_
  by_cases hG : G h
  · simp only [hG, true_and, ↓reduceIte, one_mul]
    exact bernstein_piD (Q h) (X h) (hmean h hG) (hM h hG) (hV h hG) hV0 hM0 ht
  · simp [hG, Pr, E_const]

end BernsteinPi

section TwoBlocks

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- A product over `ι₁ ⊕ ι₂` is the product of the two blocks. -/
theorem E_piD_sum {D : ι₁ ⊕ ι₂ → Type*} [∀ k, Fintype (D k)] (Q : ∀ k, FinProb (D k))
    (g : (∀ i, D (Sum.inl i)) → (∀ j, D (Sum.inr j)) → ℝ) :
    (piD Q).E (fun x => g (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j)))
      = (piD fun i => Q (Sum.inl i)).E fun o => (piD fun j => Q (Sum.inr j)).E fun φ => g o φ := by
  simp only [E, piD]
  rw [← (Equiv.sumPiEquivProdPi D).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun φ _ => ?_
  rw [Fintype.prod_sum_type]
  simp only [Equiv.sumPiEquivProdPi, Equiv.coe_fn_symm_mk]
  ring

universe u

variable {D₁ : ι₁ → Type u} {D₂ : ι₂ → Type u} [∀ i, Fintype (D₁ i)] [∀ j, Fintype (D₂ j)]

/-- **Bernstein's inequality for two independent blocks of units** with different coordinate
types, in the nested form `E_o Pr_φ` that `Chain.cond_le_of_forall_masks` consumes. -/
theorem bernstein_two_blocks (Q₁ : ∀ i, FinProb (D₁ i)) (Q₂ : ∀ j, FinProb (D₂ j))
    (X₁ : ∀ i, D₁ i → ℝ) (X₂ : ∀ j, D₂ j → ℝ) {m V M t : ℝ}
    (hmean : ∑ i, (Q₁ i).E (X₁ i) + ∑ j, (Q₂ j).E (X₂ j) ≤ m)
    (hM₁ : ∀ i d, X₁ i d - (Q₁ i).E (X₁ i) ≤ M) (hM₂ : ∀ j d, X₂ j d - (Q₂ j).E (X₂ j) ≤ M)
    (hV : ∑ i, (Q₁ i).Var (X₁ i) + ∑ j, (Q₂ j).Var (X₂ j) ≤ V)
    (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    (piD Q₁).E (fun o => (piD Q₂).Pr fun φ => m + t ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j))
      ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  let inst : ∀ k, Fintype (Sum.elim D₁ D₂ k) :=
    fun k => Sum.rec (motive := fun k => Fintype (Sum.elim D₁ D₂ k))
      (fun i => (inferInstance : Fintype (D₁ i))) (fun j => (inferInstance : Fintype (D₂ j))) k
  let Q : ∀ k, FinProb (Sum.elim D₁ D₂ k) :=
    fun k => Sum.rec (motive := fun k => FinProb (Sum.elim D₁ D₂ k)) Q₁ Q₂ k
  let X : ∀ k, Sum.elim D₁ D₂ k → ℝ :=
    fun k => Sum.rec (motive := fun k => Sum.elim D₁ D₂ k → ℝ) X₁ X₂ k
  have h := bernstein_piD Q X (m := m) (V := V) (M := M) (t := t)
    (by rw [Fintype.sum_sum_type]; exact hmean)
    (by rintro (i | j) d; exacts [hM₁ i d, hM₂ j d])
    (by rw [Fintype.sum_sum_type]; exact hV) hV0 hM0 ht
  calc (piD Q₁).E (fun o => (piD Q₂).Pr fun φ => m + t ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j))
      = (piD Q).E (fun x => if m + t ≤ ∑ i, X₁ i (x (Sum.inl i)) + ∑ j, X₂ j (x (Sum.inr j))
          then 1 else 0) :=
        (E_piD_sum Q fun o φ => if m + t ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j) then 1 else 0).symm
    _ = (piD Q).Pr (fun x => m + t ≤ ∑ k, X k (x k)) :=
        congrArg (piD Q).E (funext fun x =>
          congrArg (fun s : ℝ => if m + t ≤ s then (1 : ℝ) else 0)
            (Fintype.sum_sum_type fun k => X k (x k)).symm)
    _ ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := h

/-- The hypothesis `hcond` of `Chain.first_admitted_ratio_bound` and `Chain.entry_row` for an
energy tail, with `Λ = ΛM.prod fun _ => piD Q₁` (masks, then the response offset), `ν = piD Q₂`
(the fresh field cells), `A'` reading the masks only and
`f ω φ = 1{m + t ≤ energy}`. The unit functions may depend on the masks. -/
theorem entry_hcond_of_bernstein {Mk : Type*} [Fintype Mk] (ΛM : FinProb Mk) (A' : Mk → Prop)
    (Q₁ : ∀ i, FinProb (D₁ i)) (Q₂ : ∀ j, FinProb (D₂ j))
    (X₁ : Mk → ∀ i, D₁ i → ℝ) (X₂ : Mk → ∀ j, D₂ j → ℝ) {m V M t : ℝ}
    (hmean : ∀ k, A' k → ∑ i, (Q₁ i).E (X₁ k i) + ∑ j, (Q₂ j).E (X₂ k j) ≤ m)
    (hM₁ : ∀ k, A' k → ∀ i d, X₁ k i d - (Q₁ i).E (X₁ k i) ≤ M)
    (hM₂ : ∀ k, A' k → ∀ j d, X₂ k j d - (Q₂ j).E (X₂ k j) ≤ M)
    (hV : ∀ k, A' k → ∑ i, (Q₁ i).Var (X₁ k i) + ∑ j, (Q₂ j).Var (X₂ k j) ≤ V)
    (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    (ΛM.prod fun _ => piD Q₁).E (fun ω => if A' ω.1 then
        (piD Q₂).E (fun φ =>
          if m + t ≤ ∑ i, X₁ ω.1 i (ω.2 i) + ∑ j, X₂ ω.1 j (φ j) then 1 else 0) else 0)
      ≤ (ΛM.prod fun _ => piD Q₁).Pr (fun ω => A' ω.1)
        * Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) :=
  cond_le_of_forall_masks ΛM (piD Q₁) A'
    (fun ω => (piD Q₂).E fun φ =>
      if m + t ≤ ∑ i, X₁ ω.1 i (ω.2 i) + ∑ j, X₂ ω.1 j (φ j) then 1 else 0)
    fun k hk => bernstein_two_blocks Q₁ Q₂ (X₁ k) (X₂ k) (hmean k hk) (hM₁ k hk) (hM₂ k hk)
      (hV k hk) hV0 hM0 ht

/-! ### The three tails -/

/-- completeness-v2.md Lemma 5.4 Step 2: `Pr[U + Φ_4 ≥ m + δ_F] ≤ 0.001908489`, where `m` bounds
the mean (`μ_U + μ_F`), block 1 is the low digits and block 2 the field cells. -/
theorem tail_LF_row (Q₁ : ∀ i, FinProb (D₁ i)) (Q₂ : ∀ j, FinProb (D₂ j))
    (X₁ : ∀ i, D₁ i → ℝ) (X₂ : ∀ j, D₂ j → ℝ) {m : ℝ}
    (hmean : ∑ i, (Q₁ i).E (X₁ i) + ∑ j, (Q₂ j).E (X₂ j) ≤ m)
    (hM₁ : ∀ i d, X₁ i d - (Q₁ i).E (X₁ i) ≤ 2051)
    (hM₂ : ∀ j d, X₂ j d - (Q₂ j).E (X₂ j) ≤ 2051)
    (hV : ∑ i, (Q₁ i).Var (X₁ i) + ∑ j, (Q₂ j).Var (X₂ j) ≤ 2838639496) :
    (piD Q₁).E (fun o => (piD Q₂).Pr fun φ => m + 192871 ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j))
      ≤ 0.001908489 :=
  (bernstein_two_blocks Q₁ Q₂ X₁ X₂ hmean hM₁ hM₂ hV (by norm_num) (by norm_num)
    (by norm_num)).trans Bernstein.tail_LF_le

/-- completeness-v2.md Section 7.4, energy: `Pr[E(S_5) ≥ m + δ_5] ≤ 0.001049355`, where `m`
bounds the mean (`μ_5`), block 1 is the response units and block 2 the field units. -/
theorem tail_5_row (Q₁ : ∀ i, FinProb (D₁ i)) (Q₂ : ∀ j, FinProb (D₂ j))
    (X₁ : ∀ i, D₁ i → ℝ) (X₂ : ∀ j, D₂ j → ℝ) {m : ℝ}
    (hmean : ∑ i, (Q₁ i).E (X₁ i) + ∑ j, (Q₂ j).E (X₂ j) ≤ m)
    (hM₁ : ∀ i d, X₁ i d - (Q₁ i).E (X₁ i) ≤ 6830)
    (hM₂ : ∀ j d, X₂ j d - (Q₂ j).E (X₂ j) ≤ 6830)
    (hV : ∑ i, (Q₁ i).Var (X₁ i) + ∑ j, (Q₂ j).Var (X₂ j) ≤ 22595696813) :
    (piD Q₁).E (fun o => (piD Q₂).Pr fun φ => m + 572607 ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j))
      ≤ 0.001049355 :=
  (bernstein_two_blocks Q₁ Q₂ X₁ X₂ hmean hM₁ hM₂ hV (by norm_num) (by norm_num)
    (by norm_num)).trans Bernstein.tail_5_le

/-- completeness-v2.md Section 7.6: `Pr[E(S_T) ≥ x_T] ≤ 2.189e-21` at `x_T = 36,098,785`, with
the mean at most `34,698,785` (`m*` rounded up). -/
theorem tail_T_row (Q₁ : ∀ i, FinProb (D₁ i)) (Q₂ : ∀ j, FinProb (D₂ j))
    (X₁ : ∀ i, D₁ i → ℝ) (X₂ : ∀ j, D₂ j → ℝ)
    (hmean : ∑ i, (Q₁ i).E (X₁ i) + ∑ j, (Q₂ j).E (X₂ j) ≤ 34698785)
    (hM₁ : ∀ i d, X₁ i d - (Q₁ i).E (X₁ i) ≤ 6830)
    (hM₂ : ∀ j d, X₂ j d - (Q₂ j).E (X₂ j) ≤ 6830)
    (hV : ∑ i, (Q₁ i).Var (X₁ i) + ∑ j, (Q₂ j).Var (X₂ j) ≤ 17413516453) :
    (piD Q₁).E (fun o => (piD Q₂).Pr fun φ => 36098785 ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j))
      ≤ 2.189 / 10 ^ 21 := by
  have h := bernstein_two_blocks Q₁ Q₂ X₁ X₂ (t := 1400000) hmean hM₁ hM₂ hV (by norm_num)
    (by norm_num) (by norm_num)
  have e : (34698785 : ℝ) + 1400000 = 36098785 := by norm_num
  rw [e] at h
  exact h.trans Bernstein.tail_T_le

end TwoBlocks

end FinProb

end Chain

end

#print axioms Bernstein.exp_le_one_add_add_sq
#print axioms Bernstein.mgf_le_of_le
#print axioms Bernstein.measure_sum_ge_le_centered
#print axioms Bernstein.measure_sum_ge_le
#print axioms Chain.FinProb.integral_toMeasure
#print axioms Chain.FinProb.toMeasure_real
#print axioms Chain.FinProb.toMeasure_ofMeasure
#print axioms Chain.FinProb.ofMeasure_toMeasure
#print axioms Chain.FinProb.ofMeasure_E
#print axioms Chain.FinProb.ofMeasure_Pr
#print axioms Chain.FinProb.uniform_Pr
#print axioms Chain.FinProb.toMeasure_uniform
#print axioms Chain.FinProb.piD_uniform
#print axioms Chain.FinProb.prod_uniform
#print axioms Chain.FinProb.toMeasure_piD
#print axioms Chain.FinProb.iIndepFun_piD
#print axioms Chain.FinProb.integral_piD_eval
#print axioms Chain.FinProb.bernstein_piD
#print axioms Chain.FinProb.bernstein_pi
#print axioms Chain.FinProb.bernstein_cond
#print axioms Chain.FinProb.E_piD_sum
#print axioms Chain.FinProb.bernstein_two_blocks
#print axioms Chain.FinProb.entry_hcond_of_bernstein
#print axioms Bernstein.tail_LF_le
#print axioms Bernstein.tail_5_le
#print axioms Bernstein.tail_T_le
#print axioms Chain.FinProb.tail_LF_row
#print axioms Chain.FinProb.tail_5_row
#print axioms Chain.FinProb.tail_T_row
