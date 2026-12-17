import FiniteInput

open MeasureTheory ProbabilityTheory Real Finset

namespace AkitaInputs

variable {Ω : Type} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem clippedSum (g : ℕ → ℝ) (zero : g 0 = 0) (k M : ℕ) (hk : k ≤ M) :
    (∑ i ∈ range M, if i < k then g (i+1) - g i else 0) = g k := by
  rw [← sum_filter, show (range M).filter (fun i => i < k) = range k from by
    ext i
    simp only [mem_filter, mem_range]
    omega, sum_range_sub, zero, sub_zero]

theorem staircase (index : Ω → ℕ) (levels : ℕ) (bounded : ∀ x, index x ≤ levels)
    (value : Ω → ℝ) (g tail : ℕ → ℝ)
    (zero : g 0 = 0) (mon : ∀ i < levels, g i ≤ g (i+1))
    (dom : ∀ x, value x ≤ g (index x))
    (tails : ∀ i < levels, μ.real {x | i < index x} ≤ tail i) :
    (∫ x, value x ∂μ) ≤ ∑ i ∈ range levels, tail i * (g (i+1) - g i) := by
  classical
  let f (i : ℕ) := {x | i < index x}.indicator (fun _ => g (i+1) - g i)
  have cover (x : Ω) : value x ≤ ∑ i ∈ range levels, f i x := by
    apply (dom x).trans
    apply (clippedSum g zero (index x) levels (bounded x)).ge.trans
    apply le_of_eq
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i < index x <;> simp [f, hi]
  refine (integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite cover).trans ?_
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine sum_le_sum fun i hi => ?_
  unfold f
  rw [integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (tails i (mem_range.mp hi))
    (sub_nonneg.mpr (mon i (mem_range.mp hi)))

structure PriceTable (μ : Measure Ω) (cost : Ω → ℝ) where
  index : Ω → ℕ
  levels : ℕ
  bound : ∀ x, index x ≤ levels
  height : ℕ → ℝ
  tail : ℕ → ℝ
  zero : height 0 = 0
  increasing : ∀ i < levels, height i ≤ height (i+1)
  cover : ∀ x, exp (40 * cost x) ≤ height (index x)
  tails : ∀ i < levels, μ.real {x | i < index x} ≤ tail i

noncomputable def PriceTable.cap {cost : Ω → ℝ} (d : PriceTable μ cost) :=
  ∑ i ∈ range d.levels, d.tail i * (d.height (i+1) - d.height i)

theorem tableCap {cost : Ω → ℝ} (d : PriceTable μ cost) : mgf cost μ 40 ≤ d.cap :=
  staircase d.index d.levels d.bound _ _ _ d.zero d.increasing d.cover d.tails

theorem priceFromTables (cost : ℕ → Ω → ℝ) (d : ∀ i, PriceTable μ (cost i))
    (h : iIndepFun cost μ)
    (charge : (∏ i ∈ range 512, (d i).cap) ≤ exp (40*(512*(19/1000))-20)) :
    μ.real {x | 512*(19/1000) ≤ (∑ j ∈ range 512, cost j) x} ≤ exp (-20) :=
  independent512 cost (fun i => (d i).cap) h (fun i _ => tableCap (d i)) charge

#print axioms staircase
#print axioms tableCap
#print axioms priceFromTables

end AkitaInputs
