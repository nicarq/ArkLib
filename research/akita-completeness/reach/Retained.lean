import OAI.Combinatorics.Ryser.Probability.Product
import Aligned
import Staircase
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Finset
open OAI.RyserCoveringCounterexample
open OAI.RyserCoveringCounterexample.FiniteLaw
open scoped Classical

namespace AkitaReach

variable {U Y V D S : Type} [AddCommGroup U] [AddCommGroup Y]
    [AddCommGroup V] [AddCommGroup D] [AddCommGroup S]

theorem translationLaw (inside : U → Prop)
    [Fintype {x // inside x}] [Nonempty {x // inside x}] [Fintype Y]
    (keep : U →+ Y)
    (shift : ∀ y, ∃ u, keep u = y ∧ ∀ x, inside (x+u) ↔ inside x) :
    (uniform {x // inside x}).map (fun x => keep x.val) = uniform Y := by
  apply map_uniform_of_fiber_card_eq
  intro a b
  obtain ⟨u,hu,move⟩ := shift (b-a)
  let f : {x : {x // inside x} // keep x.val = a} →
      {x : {x // inside x} // keep x.val = b} := fun x =>
    ⟨⟨x.val.val+u, (move _).mpr x.val.property⟩, by
      change keep (x.val.val+u) = _
      rw [map_add, x.property, hu]
      abel⟩
  let g : {x : {x // inside x} // keep x.val = b} →
      {x : {x // inside x} // keep x.val = a} := fun x =>
    ⟨⟨x.val.val-u, (move _).mp (by simpa using x.val.property)⟩, by
      change keep (x.val.val-u) = _
      rw [map_sub, x.property, hu]
      abel⟩
  exact Nat.card_congr (Equiv.mk f g
    (fun x => Subtype.ext (Subtype.ext (add_sub_cancel_right _ _)))
    (fun x => Subtype.ext (Subtype.ext (sub_add_cancel _ _))))

theorem retainedLaw [Fintype U] [Fintype Y]
    (early : U →+ V) (discard : U →+ D) (scalar : U →+ S) (keep : U →+ Y)
    (e : V) (d : D) (s : S)
    [Nonempty {x // early x = e ∧ discard x = d ∧ scalar x = s}]
    (lift : ∀ y, ∃ x, early x = 0 ∧ discard x = 0 ∧ keep x = y)
    (correct : ∀ x, early x = 0 → discard x = 0 →
      ∃ k, early k = 0 ∧ discard k = 0 ∧ keep k = 0 ∧ scalar k = scalar x) :
    (uniform {x // early x = e ∧ discard x = d ∧ scalar x = s}).map
      (fun x => keep x.val) = uniform Y := by
  apply translationLaw
  intro y
  obtain ⟨x,he,hd,hs,hy⟩ := AkitaAligned.preserveScalar early discard scalar keep lift correct y
  refine ⟨x,hy,fun z => ?_⟩
  simp only [map_add, he, hd, hs, add_zero]

variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype I]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)]

theorem uniformReal (s : Set Ω) :
    (Measure.uniformOfFinset (univ : Finset Ω)).real s = (uniform Ω).prob (· ∈ s) := by
  rw [measureReal_def, Measure.uniformOfFinset_apply, uniform_prob, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, card_univ]

theorem uniformProb (Ω : Type) [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] :
    IsProbabilityMeasure (Measure.uniformOfFinset (univ : Finset Ω)) := by
  constructor
  simp [Measure.uniformOfFinset_apply, ENNReal.div_self, Fintype.card_ne_zero]

theorem freshCoordinates (f : Ω → ∀ i, A i)
    (law : (uniform Ω).map f = uniform (∀ i, A i)) :
    iIndepFun (fun i ω => f ω i) (Measure.uniformOfFinset (univ : Finset Ω)) := by
  let μ := Measure.uniformOfFinset (univ : Finset Ω)
  have : IsProbabilityMeasure μ := uniformProb Ω
  let target := fun i => uniform (A i)
  have hp : (uniform Ω).map f = pi target := law.trans pi_uniform.symm
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro t sets _
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
    (ENNReal.prod_ne_top (fun _ _ => measure_ne_top μ _))).mp
  rw [ENNReal.toReal_prod]
  let test := fun i (a : A i) => i ∈ t → a ∈ sets i
  have all : μ.real (⋂ i ∈ t, (fun ω => f ω i) ⁻¹' sets i) =
      (pi target).prob (fun v => ∀ i, test i (v i)) := by
    rw [← hp, prob_map, uniformReal]
    simp [test]
  have coord (i : I) (hi : i ∈ t) :
      (target i).prob (test i) = μ.real ((fun ω => f ω i) ⁻¹' sets i) := by
    rw [← prob_pi_coordinate target i, ← hp, prob_map, uniformReal]
    simp [test,hi]
  refine all.trans ((prob_pi target test).trans ?_)
  rw [← prod_subset (f := fun i => (target i).prob (test i)) (subset_univ t) (by
    intro i _ hi
    simp [test,hi, prob_eq_expectation])]
  exact prod_congr rfl coord

open AkitaInputs

omit [Fintype Ω] [Nonempty Ω] [MeasurableSingletonClass Ω] [MeasurableSpace Ω] in
theorem earlierSum {n i : ℕ} (hi : i < n) (cost : ℕ → Ω → ℝ) :
    (∑ j ∈ Iio (⟨i,hi⟩ : Fin n), cost j.val) = ∑ j ∈ range i, cost j := by
  refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    exact mem_range.mpr (show j < (⟨i,hi⟩ : Fin n) from mem_Iio.mp hj)
  · exact fun _ _ _ _ h => Fin.ext h
  · intro j hj
    have h := mem_range.mp hj
    exact ⟨⟨j,h.trans hi⟩,mem_Iio.mpr h,rfl⟩

omit [Nonempty Ω] in
noncomputable def finiteColumnProcess {μ : Measure Ω} [IsProbabilityMeasure μ] (n : ℕ)
    (cost : ℕ → Ω → ℝ) (tables : ∀ i, PriceTable μ (cost i))
    (ind : iIndepFun (fun i : Fin n => cost i.val) μ) : PriceProcess μ n 40 :=
  finitePrices cost (fun i => (tables i).cap) (by
    intro i hi
    rw [← earlierSum hi]
    exact (ind.indepFun_finsetSum_of_notMem (fun _ => measurable_of_finite _)
      (show (⟨i,hi⟩ : Fin n) ∉ Iio ⟨i,hi⟩ by simp)).symm)
    (fun i _ => tableCap (tables i))

#print axioms retainedLaw
#print axioms freshCoordinates

end AkitaReach
