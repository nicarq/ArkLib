import Pool.CubeAverage
import Mathlib.Tactic.LinearCombination

namespace PooledCost.OppositePairs

variable {F : Type} [Field F]

theorem necessary (x a b c : F) :
    x + (x+a+b+c) = (x+a+b) + (x+c) ∧
    x + (x+a+b+c) = (x+a+c) + (x+b) ∧
    x + (x+a+b+c) = (x+b+c) + (x+a) ∧
    x+(x+a+b)+(x+a+c)+(x+b+c) = (x+a+b+c)+(x+c)+(x+b)+(x+a) := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem sufficient (x y z w r s t u : F) (odd : (2 : F) ≠ 0)
    (hy : x+r = y+s) (hz : x+r = z+t) (hw : x+r = w+u)
    (balance : x+y+z+w = r+s+t+u) :
    ∃ a b c, y=x+a+b ∧ z=x+a+c ∧ w=x+b+c ∧
        r=x+a+b+c ∧ s=x+c ∧ t=x+b ∧ u=x+a := by
  have hr : r = u+t+s-2*x := by
    apply (mul_left_cancel₀ odd)
    linear_combination hy+hz+hw+balance
  refine ⟨u-x, t-x, s-x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hr-hy
  · linear_combination hr-hz
  · linear_combination hr-hw
  · linear_combination hr
  all_goals ring

theorem residual (g m₀ m₁ m₂ m₃ w x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℤ)
    (a : x₀+y₀=g+m₀) (b : x₁+y₁=g+m₁)
    (c : x₂+y₂=g+m₂) (d : x₃+y₃=g+m₃)
    (signed : x₀+x₁+x₂+x₃-(y₀+y₁+y₂+y₃)=w) :
    x₃=(w+m₀+m₁+m₂+m₃)/2+2*g-x₀-x₁-x₂ := by omega

end PooledCost.OppositePairs
