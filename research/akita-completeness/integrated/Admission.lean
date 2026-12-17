import Price
import FirstSuccess
import Mathlib.Tactic.Linarith

open MeasureTheory Real Finset

namespace AkitaInputs

variable {Ω α : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def exceptional (law : Ω → PMF (Option α)) : Set Ω :=
  {x | 19/1000 < (law x none).toReal}

theorem exceptionMass (law : Ω → PMF (Option α)) (p : PriceProcess μ 512 40)
    (overflow : Set Ω) (rare : μ.real overflow ≤ 512/2^42)
    (dominates : ∀ x ∉ overflow, 512*(law x none).toReal ≤ p.cumulative 512 x)
    (cap : (∏ i ∈ range 512, p.cap i) ≤ exp (40*(512*(19/1000))-20)) :
    μ.real (exceptional law) ≤ 512/2^42 + 1/2^20 := by
  have sub : exceptional law ⊆ overflow ∪ {x | 512*(19/1000) ≤ p.cumulative 512 x} := by
    intro x hx
    change 19/1000 < (law x none).toReal at hx
    by_cases h : x ∈ overflow
    · exact Or.inl h
    · exact Or.inr (le_trans (by linarith) (dominates x h))
  have decay : exp (-20) ≤ 1/2^20 := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have a : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    have h := pow_le_pow_left₀ (by norm_num) a 20
    rw [← exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add rare ((price512 p cap).trans decay)))

noncomputable def retained (law : Ω → PMF (Option α)) (w : Ω → ℝ) (x : Ω) : ℝ := by
  classical
  exact (exceptional law)ᶜ.indicator w x

noncomputable def selected (law : Ω → PMF (Option α)) (w : Ω → ℝ)
    (s : Finset α) (v : Ω → α → ℝ) (x : Ω) : ℝ :=
  retained law w x * acceptedScore (firstSuccess (law x) 4096) (v x) s

structure OneDraw (μ : Measure Ω) (law : Ω → PMF (Option α)) (w : Ω → ℝ)
    (s : Finset α) (v : Ω → α → ℝ) (b : ℝ) : Prop where
  positive : ∀ x a, 0 ≤ v x a
  one : Integrable (fun x => acceptedScore (law x) (v x) s) μ
  after : Integrable (selected law w s v) μ
  bound : (∫ x, acceptedScore (law x) (v x) s ∂μ) ≤ b

omit [IsProbabilityMeasure μ] in
theorem transfer4096 {law : Ω → PMF (Option α)} {w : Ω → ℝ}
    {s : Finset α} {v : Ω → α → ℝ} {b : ℝ}
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1001/1000)
    (a : OneDraw μ law w s v b) :
    (∫ x, selected law w s v x ∂μ) ≤ (1001/981)*b := by
  have hp : 0 ≤ (1001/981 : ℝ) := by norm_num
  apply le_trans _ (mul_le_mul_of_nonneg_left a.bound hp)
  rw [← integral_const_mul]
  apply integral_mono a.after (a.one.const_mul _)
  intro x
  have pos : 0 ≤ acceptedScore (law x) (v x) s :=
    sum_nonneg fun i _ => mul_nonneg (a.positive x i) ENNReal.toReal_nonneg
  unfold selected retained
  by_cases hx : x ∈ (exceptional law)ᶜ
  · rw [Set.indicator_of_mem hx]
    have hr : (law x none).toReal ≤ 19/1000 := le_of_not_gt hx
    apply (mul_le_mul_of_nonneg_left
      (scoreTransfer (law x) 4096 hr (by norm_num) (v x) (a.positive x) s) (hw x).1).trans
    apply (mul_le_mul_of_nonneg_right (hw x).2 (div_nonneg pos (by norm_num))).trans
    exact le_of_eq (by ring)
  · rw [Set.indicator_of_notMem hx, zero_mul]
    exact mul_nonneg hp pos

structure EnergyBudget (trace variance distance : ℝ) : Prop where
  positive : 0 < distance
  room : distance + 49152 + 20680794 + 470000 + 1267730 + 12/(11*1024)*trace ≤ 24900000
  fits : (12/(11*1024))^2 * ((1001/981)*variance) + 161513356 ≤
    (100/1000000)*distance^2

theorem initialBudget : EnergyBudget 800000000 75000000000000 1580000 := by
  constructor <;> norm_num

theorem holdoutBudget : EnergyBudget 780924968 78306917124269 1600372 := by
  constructor <;> norm_num

theorem energyGap {trace variance distance : ℝ} (bound : EnergyBudget trace variance distance)
    (w h x p m binary e : ℝ)
    (hw : h ≤ trace) (hx : x ≤ 20680794 + 470000) (hm : m ≤ 1267730)
    (hb : binary ≤ 49152) (he : e ≤ x + 12/(11*1024)*w + p + binary)
    (hbad : 24900000 < e) :
    distance < 12/(11*1024)*max 0 (w-h) + (p-m) := by
  linarith [bound.room, le_max_right (0:ℝ) (w-h)]

theorem jointAdmission {law : Ω → PMF (Option α)} {w : Ω → ℝ}
    {s : Finset α} {raw plane : Ω → α → ℝ}
    (p : PriceProcess μ 512 40) (overflow : Set Ω)
    (rare : μ.real overflow ≤ 512/2^42)
    (dominates : ∀ x ∉ overflow, 512*(law x none).toReal ≤ p.cumulative 512 x)
    (cap : (∏ i ∈ range 512, p.cap i) ≤ exp (40*(512*(19/1000))-20))
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1001/1000)
    {trace variance distance : ℝ} (bound : EnergyBudget trace variance distance)
    (hr : OneDraw μ law w s raw variance)
    (hp : OneDraw μ law w s plane (292/100000000))
    (joint retry rest bad : ℝ)
    (square : joint*distance^2 ≤
      (12/(11*1024))^2 * (∫ x, selected law w s raw x ∂μ) + 161513356)
    (l4 : retry ≤ 3/1000000) (other : rest ≤ 1/100000000)
    (union : bad ≤ joint + (∫ x, selected law w s plane x ∂μ) +
      retry + rest + (1001/1000)*μ.real (exceptional law)) :
    1-bad ≥ 999893/1000000 := by
  have he := exceptionMass law p overflow rare dominates cap
  have hu := transfer4096 hw hr
  have hx := transfer4096 hw hp
  have hJ : joint ≤ 100/1000000 := by
    apply le_of_mul_le_mul_right _ (pow_pos bound.positive 2)
    exact square.trans ((add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) le_rfl).trans
      bound.fits)
  have hP : (∫ x, selected law w s plane x ∂μ) ≤ 3/1000000 := by linarith
  have hR : rest + (1001/1000)*μ.real (exceptional law) ≤ 1/1000000 := by linarith
  linarith

#print axioms exceptionMass
#print axioms transfer4096
#print axioms energyGap
#print axioms jointAdmission

end AkitaInputs
