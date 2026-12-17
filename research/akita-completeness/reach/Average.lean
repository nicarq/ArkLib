import Integrated
import Quadratic

open MeasureTheory ProbabilityTheory Finset Real AkitaInputs

namespace AkitaReach

structure RetryBudget (trace moment distance ppm : ℝ) : Prop where
  positive : 1600000 ≤ distance
  room : distance + 49152 + 20680794 + 470000 + 1267730 + 12/(11*1024)*trace ≤ 24980000
  fits : 1/2^100 + (161513356 + (12/(11*1024))^2*((1001/981)*moment))/distance^2 ≤
    ppm/1000000

theorem original : RetryBudget 800000000 75000000000000 1660000 91 := by
  constructor <;> norm_num

theorem lowerMean : RetryBudget 785000000 80000000000000 1676000 91 := by
  constructor <;> norm_num

theorem wider : RetryBudget 800000000 80000000000000 1660000 93 := by
  constructor <;> norm_num

variable {Z Y Ω α : Type} [MeasurableSpace Z] [Finite Z] [MeasurableSingletonClass Z]
    [MeasurableSpace Y] [Finite Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : Measure Z} [IsProbabilityMeasure ρ]
    {ν : Z → Measure Y} [∀ z, IsProbabilityMeasure (ν z)]
    {trace moment distance ppm : ℝ}

structure Opening (ρ : Measure Z) (ν : Z → Measure Y) (response : Z → ℝ)
    (partialCost energy prob loss : Z → Y → ℝ) (trace : ℝ) : Prop where
  means : ∀ z, (∫ y, partialCost z y ∂ν z) ≤ 1267730
  variances : (∫ z, variance (partialCost z) (ν z) ∂ρ) ≤ 161513356
  live : ∀ z y, 0 < loss z y →
    loss z y ≤ (prob z y)^4096 ∧ 0 ≤ prob z y ∧ prob z y ≤ 1 ∧
    (energy z y ≤ 24980000 → prob z y ≤
      3102821/100000*energy z y/776026197 + 1126939/1000000000 + 1/2^79) ∧
    energy z y ≤ 49152 + 20680794 + 470000 + 12/(11*1024)*(trace + response z) + partialCost z y

theorem endgame (b : RetryBudget trace moment distance ppm)
    {response : Z → ℝ} {partialCost energy prob loss : Z → Y → ℝ}
    (k : Opening ρ ν response partialCost energy prob loss trace)
    (hr : (∫ z, (response z)^2 ∂ρ) ≤ (1001/981)*moment) :
    (∫ z, ∫ y, loss z y ∂ν z ∂ρ) ≤ ppm/1000000 := by
  let c : ℝ := 12/(11*1024)
  have point (z : Z) : (∫ y, loss z y ∂ν z) ≤
      1/2^100 + (variance (partialCost z) (ν z) + c^2*(response z)^2)/distance^2 := by
    rw [← mul_pow]
    apply averageOpening (partialCost z) (energy z) (prob z) (loss z) _ _ b.positive
    intro y hy
    obtain ⟨hl,hp,hu,htrial,he⟩ := k.live z y hy
    refine ⟨hl,hp,hu,htrial,?_⟩
    unfold c
    linarith [k.means z, b.room]
  apply (integral_mono (μ := ρ) Integrable.of_finite Integrable.of_finite point).trans
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
    one_smul, integral_div, integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul]
  exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add k.variances (mul_le_mul_of_nonneg_left hr (sq_nonneg c))) (sq_nonneg _))) b.fits

theorem twoLevels (b : RetryBudget trace moment distance ppm)
    {law : Ω → PMF (Option α)} {w : Ω → ℝ} {s : Finset α} {raw plane : Ω → α → ℝ}
    (p : PriceProcess μ 512 40) (overflow : Set Ω)
    (rare : μ.real overflow ≤ 512/2^42)
    (dominates : ∀ x ∉ overflow, 512*(law x none).toReal ≤ p.cumulative 512 x)
    (cap : (∏ i ∈ range 512, p.cap i) ≤ exp (40*(512*(19/1000))-20))
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1001/1000)
    (hr : OneDraw μ law w s raw moment)
    (hp : OneDraw μ law w s plane (292/100000000))
    {response : Z → ℝ} {partialCost energy prob loss : Z → Y → ℝ}
    (k : Opening ρ ν response partialCost energy prob loss trace)
    (couple : (∫ z, (response z)^2 ∂ρ) ≤ ∫ x, selected law w s raw x ∂μ)
    (other bad : ℝ) (rest : other ≤ 1/200000000)
    (cover : bad ≤ (∫ z, ∫ y, loss z y ∂ν z ∂ρ) + (∫ x, selected law w s plane x ∂μ) +
      other + (∫ x, exhausted law w x ∂μ) + (1001/1000)*μ.real (exceptional law)) :
    bad ≤ (ppm+4)/1000000 := by
  have endpoint := endgame b k (couple.trans (transfer4096 hw hr))
  have reject := exceptionMass law p overflow rare dominates cap
  have exhaustedBound := exhaustionCost (μ := μ) law hw
  have planes := transfer4096 hw hp
  linarith

#print axioms endgame
#print axioms twoLevels

end AkitaReach
