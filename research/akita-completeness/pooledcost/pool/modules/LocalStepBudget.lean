import Pool.MixedPowers

namespace PooledCost.LocalStepBudget

open Finset

theorem mixture (total full first second third d₀ d₁ d₂ d₃ d₄ d₅ d₆ : ℕ)
    (cost : d₀ + d₁ + d₂ + d₃ + d₄ + d₅ + d₆ ≤ total)
    (h : full ≤ d₀) (i : first ≤ d₁ + d₆)
    (j : second ≤ d₂ + d₅) (k : third ≤ d₃ + d₄) :
    full + first + second + third ≤ total := by omega

theorem mixed (a b x y r : ℚ) (pa : 0 < a) (pb : 0 < b)
    (rank : (a+3*b)*r ≤ x+3*y) :
    r ≤ a/(a+3*b)*(x/a) + 3*b/(a+3*b)*(y/b) ∧ a/(a+3*b) + 3*b/(a+3*b) = 1 := by
  have pos : 0 < a + 3*b := by positivity
  constructor
  · have bound : r ≤ (x+3*y)/(a+3*b) :=
      (le_div_iff₀ pos).mpr (by rwa [mul_comm])
    apply bound.trans_eq
    field_simp
  · rw [← add_div, div_self pos.ne']

def target (bits n : ℕ) : ℕ :=
  let a := AffineMaskBudget.gain n
  let b := 335*min 16 n
  ((4000*bits+1)*(2*b+12*a) + a*b - 1) / (a*b)

theorem total :
    (∑ j ∈ range 44, GroupedLoss.price 1968 (target 54 (j+1)) 54 (j+1)) = 53702 := by
  decide

theorem twenty {I : Type} [DecidableEq I] (rows : Finset I)
    (cost : Finset I → ℕ) (scale : ℕ) (size : rows.card = 44)
    (mono : Monotone cost) (positive : 0 < scale)
    (budget : cost rows ≤ 53307 * scale) :
    ∃ S ⊆ rows, S.Nonempty ∧ 108 ≤ 100*S.card ∧
      ∀ i ∈ S, ∀ r : ℕ, scale*1968 + cost (S.erase i) ≤ r + cost S →
        scale * target 54 S.card ≤ r := by
  apply GroupedLoss.select rows cost 1968 scale 54 (target 54) mono
  rw [size, ← mul_sum, total]
  omega

theorem restore (v : ℚ) (h : 0 ≤ v) :
    v ≤ max (1/2) v ∧ 1 ≤ 2 * max (1/2) v ∧
    (max (1/2) v)^16 ≤ v^16 + 1/65536 := by
  refine ⟨le_max_right _ _, ?_, ?_⟩
  · linarith only [le_max_left (1/2 : ℚ) v]
  rcases le_total v (1/2) with a | a
  · rw [max_eq_left a]
    norm_num
    exact pow_nonneg h _
  · rw [max_eq_right a]
    linarith

theorem exhaustion (joint x y : ℚ)
    (bound : joint ≤ 2307/10^9 + 200/199 * (1/65536 + x + y))
    (response : 10^9*x ≤ 707748) (images : 10^9*y ≤ 397835) :
    10^9*joint ≤ 1128782 := by
  linarith only [bound, response, images]

end PooledCost.LocalStepBudget
