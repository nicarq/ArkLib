import OAI.Combinatorics.BalancedRyser.Probability.ConditionalMGFStep
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Real Finset

namespace AkitaInputs

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure PriceProcess (μ : Measure Ω) (n : ℕ) (t : ℝ) where
  prior : ℕ → MeasurableSpace Ω
  cost : ℕ → Ω → ℝ
  cumulative : ℕ → Ω → ℝ
  cap : ℕ → ℝ
  start : cumulative 0 = 0
  step : ∀ i < n, cumulative (i+1) = cumulative i + cost i
  sub : ∀ i < n, prior i ≤ mΩ
  past : ∀ i < n, StronglyMeasurable[prior i] (cumulative i)
  finite : ∀ i ≤ n, Integrable (fun x => exp (t * cumulative i x)) μ
  current : ∀ i < n, Integrable (fun x => exp (t * cost i x)) μ
  positive : ∀ i < n, 0 ≤ cap i
  conditional : ∀ i < n, ∀ᵐ x ∂μ, μ[fun z => exp (t * cost i z) | prior i] x ≤ cap i

theorem priceProduct {n : ℕ} {t : ℝ} (p : PriceProcess μ n t) (j : ℕ) (hj : j ≤ n) :
    mgf (p.cumulative j) μ t ≤ ∏ i ∈ range j, p.cap i := by
  induction j with
  | zero => simp [p.start]
  | succ i ih =>
    have h := p.finite (i+1) hj
    rw [p.step i hj] at h ⊢
    simp only [Pi.add_apply] at h
    refine (OAI.Balanced.mgf_add_le_of_condExp_exp_le
      (p.sub i hj) (p.past i hj) (p.finite i (by omega))
      (p.current i hj) h (p.conditional i hj)).trans ?_
    rw [prod_range_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right (ih (by omega)) (p.positive i hj)

theorem priceTail {n : ℕ} {t threshold budget : ℝ} (p : PriceProcess μ n t)
    (ht : 0 ≤ t) (charge : (∏ i ∈ range n, p.cap i) ≤ exp (t*threshold-budget)) :
    μ.real {x | threshold ≤ p.cumulative n x} ≤ exp (-budget) := by
  apply (measure_ge_le_exp_mul_mgf threshold ht (p.finite n le_rfl)).trans
  apply (mul_le_mul_of_nonneg_left ((priceProduct p n le_rfl).trans charge)
    (exp_pos _).le).trans
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem price512 (p : PriceProcess μ 512 40)
    (charge : (∏ i ∈ range 512, p.cap i) ≤ exp (40*(512*(19/1000))-20)) :
    μ.real {x | 512*(19/1000) ≤ p.cumulative 512 x} ≤ exp (-20) :=
  priceTail p (by norm_num) charge

#print axioms priceProduct
#print axioms price512

end AkitaInputs
