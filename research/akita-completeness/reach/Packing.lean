import Retained

open MeasureTheory Finset
open OAI.RyserCoveringCounterexample
open OAI.RyserCoveringCounterexample.FiniteLaw
open scoped Classical

namespace AkitaReach

variable {A B Ω : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [Fintype Ω] [Nonempty Ω]

noncomputable def density (pack : A → B) (y : B) : ℝ :=
  if y ∈ Set.range pack then (Fintype.card B : ℝ)/Fintype.card A else 0

theorem exactChange (f : Ω → A) (law : (uniform Ω).map f = uniform A)
    (pack : A → B) (inj : Function.Injective pack) (score : B → ℝ) :
    (uniform Ω).expectation (fun ω => score (pack (f ω))) =
      (uniform B).expectation (fun y => density pack y * score y) := by
  rw [← expectation_map (uniform Ω) f (fun a => score (pack a)), law, uniform_expectation,
      uniform_expectation]
  have keep : (∑ y, density pack y * score y) =
      ∑ y ∈ univ.image pack, density pack y * score y := by
    symm
    refine sum_subset (subset_univ _) ?_
    intro y _ hy
    have hn : y ∉ Set.range pack := fun ⟨x,h⟩ => hy (mem_image.mpr ⟨x,mem_univ _,h⟩)
    simp [density,hn]
  rw [keep,sum_image inj.injOn]
  have hpack (x : A) : density pack (pack x) = (Fintype.card B : ℝ)/Fintype.card A :=
    ite_eq_left ⟨x,rfl⟩
  simp_rw [hpack, ← mul_sum]
  have ha : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem fieldRatio (n : ℕ) (hn : n ≤ 21760) :
    (4294967296:ℝ)^n / (4294967197:ℝ)^n ≤ 1001/1000 := by
  have h := one_add_mul_le_pow (a := -(99/4294967296:ℝ)) (by norm_num) n
  have hsmall : (n:ℝ) ≤ 21760 := by exact_mod_cast hn
  have hl : (1000/1001:ℝ) ≤ ((4294967197:ℝ)/4294967296)^n := by
    rw [show (4294967197:ℝ)/4294967296 = 1 + -(99/4294967296) by norm_num]
    exact le_trans (by linarith) h
  rw [div_pow, le_div_iff₀ (by positivity)] at hl
  rw [div_le_iff₀ (by positivity)]
  linarith

omit [Nonempty A] [Nonempty B] in
theorem packedWeights {n : ℕ} (hn : n ≤ 21760) (pack : A → B)
    (ha : Fintype.card A = 4294967197^n) (hb : Fintype.card B = 4294967296^n) :
    ∀ y, 0 ≤ density pack y ∧ density pack y ≤ 1001/1000 := by
  intro y
  unfold density
  split
  · rw [ha,hb]
    push_cast
    exact ⟨by positivity,fieldRatio n hn⟩
  · norm_num

theorem uniformIntegral [MeasurableSpace B] [MeasurableSingletonClass B] (g : B → ℝ) :
    (uniform B).expectation g = ∫ y, g y ∂Measure.uniformOfFinset univ := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (univ : Finset B)) := uniformProb B
  rw [integral_fintype Integrable.of_finite]
  simp [expectation,uniform,measureReal_def,Measure.uniformOfFinset_apply_singleton]

theorem transport [MeasurableSpace B] [MeasurableSingletonClass B]
    (f : Ω → A) (law : (uniform Ω).map f = uniform A)
    (pack : A → B) (inj : Function.Injective pack) (score : B → ℝ) :
    (uniform Ω).expectation (fun ω => score (pack (f ω))) =
      ∫ y, density pack y * score y ∂Measure.uniformOfFinset univ := by
  rw [exactChange f law pack inj,uniformIntegral]

#print axioms transport
#print axioms packedWeights

end AkitaReach
