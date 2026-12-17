import Price
import Mathlib.Probability.ConditionalExpectation

open Finset MeasureTheory ProbabilityTheory Real

namespace AkitaInputs

variable {Ω : Type} [m : MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {t : ℝ}

noncomputable def finitePrices (cost : ℕ → Ω → ℝ) (caps : ℕ → ℝ)
    (hind : ∀ i < n, IndepFun (cost i) (∑ j ∈ range i, cost j) μ)
    (hb : ∀ i < n, mgf (cost i) μ t ≤ caps i) : PriceProcess μ n t where
  prior i := MeasurableSpace.comap (∑ j ∈ range i, cost j) inferInstance
  cost := cost
  cap := caps
  cumulative i := ∑ j ∈ range i, cost j
  start := by simp
  step _ _ := sum_range_succ _ _
  sub _ _ := (measurable_of_finite _).comap_le
  past _ _ := (comap_measurable _).stronglyMeasurable
  finite _ _ := Integrable.of_finite
  current _ _ := Integrable.of_finite
  positive i hi := (integral_nonneg fun _ => (exp_pos _).le).trans (hb i hi)
  conditional i hi := by
    have measurable : MeasurableSpace.comap (cost i) inferInstance ≤ m :=
      (measurable_of_finite _).comap_le
    have prior : MeasurableSpace.comap (∑ j ∈ range i, cost j) inferInstance ≤ m :=
      (measurable_of_finite _).comap_le
    have eq := condExp_indep_eq measurable prior
      (f := fun x => exp (t * cost i x))
      (Real.continuous_exp.comp_stronglyMeasurable
        ((comap_measurable _).stronglyMeasurable.const_mul t)) (hind i hi)
    filter_upwards [eq] with x hx
    exact hx.le.trans (hb i hi)

theorem independentTail {threshold budget : ℝ} (ht : 0 ≤ t)
    (cost : ℕ → Ω → ℝ) (caps : ℕ → ℝ)
    (h : iIndepFun cost μ)
    (hb : ∀ i < n, mgf (cost i) μ t ≤ caps i)
    (charge : (∏ i ∈ range n, caps i) ≤ exp (t*threshold-budget)) :
    μ.real {x | threshold ≤ (∑ j ∈ range n, cost j) x} ≤ exp (-budget) := by
  have hind : ∀ i < n, IndepFun (cost i) (∑ j ∈ range i, cost j) μ :=
    fun i _ => (h.indepFun_finsetSum_of_notMem (fun _ => measurable_of_finite _)
      (notMem_range_self (n := i))).symm
  exact priceTail (finitePrices cost caps hind hb) ht charge

theorem independent512 (cost : ℕ → Ω → ℝ) (caps : ℕ → ℝ)
    (h : iIndepFun cost μ)
    (hb : ∀ i < 512, mgf (cost i) μ 40 ≤ caps i)
    (charge : (∏ i ∈ range 512, caps i) ≤ exp (40*(512*(19/1000))-20)) :
    μ.real {x | 512*(19/1000) ≤ (∑ j ∈ range 512, cost j) x} ≤ exp (-20) :=
  independentTail (t := 40) (by norm_num) cost caps h hb charge

#print axioms finitePrices
#print axioms independent512

end AkitaInputs
