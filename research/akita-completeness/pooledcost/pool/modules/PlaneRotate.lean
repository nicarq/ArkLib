import Pool.ScaledProfiles
import Mathlib.Tactic.LinearCombination

namespace PooledCost.PlaneRotate

variable {K : Type} [Field K]

theorem select (x y h : K) (hx : x ≠ 0) (det : 1 + h^2 ≠ 0) :
    x+h*y ≠ 0 ∨ y-h*x ≠ 0 := by
  by_cases p : x+h*y = 0
  · right
    intro q
    apply mul_ne_zero det hx
    linear_combination p - h*q
  · exact Or.inl p

theorem count (S A : Finset K) (x y c d h : K)
    (hx : x ≠ 0) (det : 1 + h^2 ≠ 0)
    (a b : K → K) (ha : ∀ t ∈ S, a t ∈ A) (hb : ∀ t ∈ S, b t ∈ A)
    (first : ∀ t ∈ S, x*t+c = a t - h*b t)
    (second : ∀ t ∈ S, y*t+d = b t + h*a t) :
    S.card ≤ A.card := by
  rcases select x y h hx det with l | r
  · refine Finset.card_le_card_of_injOn a ha ?_
    intro t ht u hu he
    apply mul_left_cancel₀ l
    linear_combination first t ht - first u hu + h*(second t ht - second u hu) +
      (1+h^2)*he
  · refine Finset.card_le_card_of_injOn b hb ?_
    intro t ht u hu he
    apply mul_left_cancel₀ r
    linear_combination second t ht - second u hu - h*(first t ht - first u hu) +
      (1+h^2)*he

theorem mass : (2 : ℚ) * (65536 / 4294967197)^4 + 11 / 4294967197^4 + 2 / 8^64 <
    1 / 2^62 := by
  norm_num

end PooledCost.PlaneRotate
