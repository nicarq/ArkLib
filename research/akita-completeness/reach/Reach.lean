import Average
import Packing
import Selection

open OAI.RyserCoveringCounterexample
open OAI.RyserCoveringCounterexample.FiniteLaw
open AkitaInputs Finset
open scoped Classical

namespace AkitaReach

variable {Ω C A : Type} [Fintype Ω] [Fintype C]

noncomputable def reached (μ : FiniteLaw Ω) (live : Ω → Prop) (loss : Ω → ℝ) : ℝ :=
  μ.expectation (fun h => if live h then loss h else 0)

theorem exhaustionIdentity (μ : FiniteLaw Ω) (live : Ω → Prop)
    (attempt : Ω → PMF (Option A)) (n : ℕ) :
    reached μ live (fun h => (firstSuccess (attempt h) n none).toReal) =
      reached μ live (fun h => (attempt h none).toReal ^ n) := by
  simp only [exhaustedMass]

theorem partition (μ : FiniteLaw Ω) (observe : Ω → C) (live : Ω → Prop) (loss : Ω → ℝ) :
    reached μ live loss =
      ∑ c, reached μ (fun h => observe h = c ∧ live h) loss := by
  unfold reached
  rw [← expectation_sum]
  congr 1
  funext h
  by_cases hl : live h <;> simp [hl]

theorem withinCells (μ : FiniteLaw Ω) (observe : Ω → C)
    (live : Ω → Prop) (loss : Ω → ℝ) (rate : ℝ)
    (bound : ∀ c, reached μ (fun h => observe h = c ∧ live h) loss ≤
      rate * μ.prob (fun h => observe h = c ∧ live h)) :
    reached μ live loss ≤ rate * μ.prob live := by
  rw [partition μ observe live loss, prob_eq_expectation]
  change _ ≤ rate * reached μ live (fun _ => 1)
  rw [partition μ observe live, mul_sum]
  apply sum_le_sum
  intro c _
  apply (bound c).trans
  rw [prob_eq_expectation]
  apply le_of_eq
  congr 2

theorem reachCost (μ : FiniteLaw Ω) (observe : Ω → C) (live : Ω → Prop)
    (missing : C → Prop) (actual reference : Ω → ℝ) (rate err : ℝ)
    (unit : ∀ h, live h → actual h ≤ 1)
    (compare : reached μ (fun h => live h ∧ ¬missing (observe h)) actual ≤
      reached μ (fun h => live h ∧ ¬missing (observe h)) reference + err)
    (good : ∀ c, ¬missing c → reached μ (fun h => observe h = c ∧ live h) reference ≤
      rate * μ.prob (fun h => observe h = c ∧ live h)) :
    reached μ live actual ≤ μ.prob (fun h => live h ∧ missing (observe h)) +
      rate * μ.prob (fun h => live h ∧ ¬missing (observe h)) + err := by
  have hg := withinCells μ observe (fun h => live h ∧ ¬missing (observe h)) reference rate (by
    intro c
    by_cases hc : missing c
    · have empty : (fun h => observe h = c ∧ live h ∧ ¬missing (observe h)) =
          (fun _ => False) := by
        funext h
        apply propext
        simp only [iff_false]
        exact fun ⟨h1,_,h3⟩ => h3 (h1.symm ▸ hc)
      rw [empty,prob_false]
      simp [reached,expectation]
    · have ok : (fun h => observe h = c ∧ live h ∧ ¬missing (observe h)) =
          (fun h => observe h = c ∧ live h) := by
        funext h
        exact propext ⟨fun z => ⟨z.1,z.2.1⟩,fun z => ⟨z.1,z.2,z.1.symm ▸ hc⟩⟩
      rw [ok]
      exact good c hc)
  have split : reached μ live actual ≤ μ.prob (fun h => live h ∧ missing (observe h)) +
      reached μ (fun h => live h ∧ ¬missing (observe h)) actual := by
    unfold reached
    rw [prob_eq_expectation, ← expectation_add]
    apply expectation_mono
    intro h
    by_cases hl : live h
    · by_cases hm : missing (observe h)
      · simpa [hl,hm] using unit h hl
      · simp [hl,hm]
    · simp [hl]
  linarith

theorem retainedCost [Fintype A] (μ : FiniteLaw Ω) (live : Ω → Prop) (n : ℕ)
    (p q : ℕ → Ω → FiniteLaw (Option A)) (hit : ℕ → Ω → A → ℝ)
    (a b : ℕ → Ω → ℝ) {e : ℝ} (he : 0 ≤ e)
    (finish : ∀ h, a n h = b n h)
    (step : ∀ i < n, ∀ h, live h →
      a (i+1) h ∈ Set.Icc (0:ℝ) 1 ∧ (∀ x, hit i h x ∈ Set.Icc (0:ℝ) 1) ∧
      (q i h).weight none ≤ 19/1000 ∧
      a i h = (p i h).expectation (continuation (a (i+1) h) (hit i h)) ∧
      b i h = (q i h).expectation (continuation (b (i+1) h) (hit i h)))
    (avg : ∀ i < n, reached μ live (fun h => excess (p i h) (q i h)) ≤ e) :
    reached μ live (a 0) ≤ reached μ live (b 0) + 1000/981*e := by
  let w := fun h => if live h then (1:ℝ) else 0
  have res := weightedComparison μ w n p q hit a b e (19/1000) he (by norm_num)
    (by norm_num) (fun h => by simp [w]; split <;> norm_num) finish
    (fun i hi h hw => step i hi h (by by_contra hm; simp [w,hm] at hw))
    (fun i hi => by simpa [w,ite_mul,reached] using avg i hi)
  rw [show e/(1-19/1000) = 1000/981*e by ring] at res
  simpa [w,ite_mul,reached] using res

open MeasureTheory

theorem selectedTransport {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B]
    [MeasurableSingletonClass B] [Nonempty Ω] [Nonempty C]
    (projection : Ω → C) (uniformLaw : (uniform Ω).map projection = uniform C)
    (pack : C → B) (inj : Function.Injective pack)
    (law : B → PMF (Option A)) (s : Finset A) (score : B → A → ℝ) :
    (uniform Ω).expectation (fun h =>
      if pack (projection h) ∈ exceptional law then 0 else
        acceptedScore (firstSuccess (law (pack (projection h))) 4096) (score (pack (projection h))) s) =
      ∫ y, selected law (density pack) s score y ∂Measure.uniformOfFinset univ := by
  let f := fun y => if y ∈ exceptional law then 0 else
    acceptedScore (firstSuccess (law y) 4096) (score y) s
  change (uniform Ω).expectation (fun h => f (pack (projection h))) = _
  rw [transport projection uniformLaw pack inj f]
  congr 1
  funext y
  by_cases hy : y ∈ exceptional law <;> simp [f,hy,selected,retained]

#print axioms selectedTransport
#print axioms exhaustionIdentity
#print axioms reachCost
#print axioms retainedCost

end AkitaReach
