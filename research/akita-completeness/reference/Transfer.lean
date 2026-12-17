import Product

namespace AkitaReference

theorem prefixAndTail (a b x y ε δ : ℝ)
    (pre : |a-b| ≤ ε) (left : 0 ≤ x ∧ x ≤ δ) (right : 0 ≤ y ∧ y ≤ δ) :
    |(a+x)-(b+y)| ≤ ε+δ := by
  rw [abs_le] at pre ⊢
  constructor <;> linarith [left.1, left.2, right.1, right.2]

theorem selectedMoment (r : ℕ) (hr : r ≤ 2)
    (a b x y : ℝ)
    (pre : |a-b| ≤ ((2:ℝ)^13-1)*2^r/2^64)
    (left : 0 ≤ x ∧ x ≤ 1/2^52)
    (right : 0 ≤ y ∧ y ≤ 1/2^52) :
    |(a+x)-(b+y)| < (2:ℝ)^r/2^50 := by
  apply lt_of_le_of_lt (prefixAndTail _ _ _ _ _ _ pre left right)
  interval_cases r <;> norm_num

end AkitaReference
