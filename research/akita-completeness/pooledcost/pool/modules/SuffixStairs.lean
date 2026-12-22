import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith

namespace PooledCost.SuffixStairs

theorem step (f : ℚ → ℚ) (mono : Monotone f) (x a b : ℚ) :
    f (min x b) ≤ f (min x a) + if a < x then f b - f a else 0 := by
  by_cases h : a < x
  · rw [ite_eq_left h, min_eq_right h.le]
    linarith [mono (min_le_right x b)]
  · rw [ite_eq_right h, min_eq_left (le_of_not_gt h), add_zero]
    exact mono (min_le_left x b)

theorem integrate {I : Type} (s : Finset I) (w x : I → ℚ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (n : ℕ) (a p : ℕ → ℚ) (ordered : Monotone a) (f : ℚ → ℚ) (mono : Monotone f)
    (base : f (a 0) = 0) (cap : ∀ i ∈ s, x i ≤ a n)
    (tail : ∀ j < n, (∑ i ∈ s, if a j < x i then w i else 0) ≤ p j) :
    ∑ i ∈ s, w i * f (x i) ≤ ∑ j ∈ Finset.range n, (f (a (j+1)) - f (a j)) * p j := by
  have partialBound (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ s, w i * f (min (x i) (a k)) ≤
        ∑ j ∈ Finset.range k, (f (a (j+1)) - f (a j)) * p j := by
    induction k with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      exact Finset.sum_nonpos fun i hi =>
        mul_nonpos_of_nonneg_of_nonpos (hw i hi) ((mono (min_le_right _ _)).trans base.le)
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have next := Finset.sum_le_sum (s := s) fun i hi =>
        mul_le_mul_of_nonneg_left (step f mono (x i) (a k) (a (k+1))) (hw i hi)
      simp_rw [mul_add, Finset.sum_add_distrib] at next
      refine next.trans (add_le_add (ih (by omega)) ?_)
      have pos : 0 ≤ f (a (k+1)) - f (a k) :=
        sub_nonneg.mpr (mono (ordered (Nat.le_succ k)))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail k hk) pos)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by split <;> simp [mul_comm]
  refine le_trans ?_ (partialBound n le_rfl)
  exact Finset.sum_le_sum fun i hi => by rw [min_eq_left (cap i hi)]

end PooledCost.SuffixStairs
