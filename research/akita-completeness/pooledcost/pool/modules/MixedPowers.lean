import Pool.AffineMaskBudget
import Pool.GroupedLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace PooledCost.MixedPowers

open Finset

def cubeGain (n : ℕ) : ℕ := ([0,1378,2410,3049,3688,4041,4394,4622,4850,5018,5186,
  5322,5458,5572,5686,5784,5882,5968,6054,6131,6208,6278,6348,6412,6476,6534,6592,
  6646,6700,6750,6800,6847,6894,6938,6982,7024,7066,7105,7144,7181,7218,7253,7288,
  7322,7356] : List ℕ)[n]?.getD 0

def target (bits n : ℕ) : ℕ :=
  let a := AffineMaskBudget.gain n
  let c := cubeGain n
  ((4000*bits+1)*(7*c+18*a) + 2*a*c - 1) / (2*a*c)

theorem total :
    (∑ j ∈ range 44, GroupedLoss.price (2496-32*14) (target 53 (j+1)) 53 (j+1)) = 70535 := by
  decide

theorem mixed (r₀ r₁ a b numerator denominator : ℚ)
    (den : denominator = 7*a+9*b)
    (rank : 7*r₀ + 9*r₁ ≥ denominator * numerator)
    (positive : 0 < denominator) (pa : 0 < a) (pb : 0 < b) :
    numerator ≤ (7*a/denominator)*(r₀/a) + (9*b/denominator)*(r₁/b) ∧
    7*a/denominator + 9*b/denominator = 1 := by
  constructor
  · have h : numerator ≤ (7*r₀+9*r₁)/denominator :=
      (le_div_iff₀ positive).mpr (by rwa [mul_comm])
    apply h.trans_eq
    field_simp
  · rw [← add_div, ← den, div_self positive.ne']

theorem fifteen {I : Type} [DecidableEq I] (rows : Finset I)
    (cost : Finset I → ℕ) (scale : ℕ) (size : rows.card = 44)
    (mono : Monotone cost) (positive : 0 < scale)
    (budget : 4 * cost rows ≤ 282013 * scale) :
    ∃ S ⊆ rows, S.Nonempty ∧ 106 ≤ 100*S.card ∧
      ∀ i ∈ S, ∀ r : ℕ, scale*2048 + cost (S.erase i) ≤ r + cost S →
        scale * target 53 S.card ≤ r := by
  apply GroupedLoss.select rows cost 2048 scale 53 (target 53) mono
  rw [size, ← mul_sum]
  change cost rows < scale * ∑ j ∈ range 44,
    GroupedLoss.price (2496-32*14) (target 53 (j+1)) 53 (j+1)
  rw [total]
  omega

theorem exhaustion (joint x y : ℚ)
    (bound : joint ≤ 2307/10^9 + 200/199 * (1/65536 + x + y))
    (response : 10^9*x ≤ 548724) (images : 10^9*y ≤ 406083) :
    10^9*joint ≤ 977248 := by
  linarith only [bound, response, images]

end PooledCost.MixedPowers
