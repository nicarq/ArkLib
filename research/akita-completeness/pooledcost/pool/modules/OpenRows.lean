import Pool.IntervalCollision
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace PooledCost.OpenRows

open Finset

variable {G J I : Type} [Fintype G] [Fintype J] [Fintype I]

theorem translated (p : G → ℚ) (e f : Equiv.Perm G) :
    (∑ x, p (e x) * p (f x)) ≤ ∑ x, p x ^ 2 := by
  have change := Equiv.sum_comp e (fun y => p y * p ((e.symm.trans f) y))
  simpa using change.le.trans (IntervalCollision.translate p (e.symm.trans f))

theorem step (w : J → ℚ) (p : G → ℚ) (e : J → Equiv.Perm G)
    (pos : ∀ j, 0 ≤ w j) :
    (∑ x, (∑ j, w j * p (e j x)) ^ 2) ≤
      (∑ j, w j) ^ 2 * ∑ x, p x ^ 2 := by
  calc
    _ = ∑ i, ∑ j, (w i * w j) * ∑ x, p (e i x) * p (e j x) := by
      rw [show (∑ x, (∑ j, w j * p (e j x)) ^ 2) =
          ∑ x, ∑ i, ∑ j, (w i * w j) * (p (e i x) * p (e j x)) by
          refine sum_congr rfl fun x _ => ?_
          rw [sq, sum_mul]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ i, ∑ j, (w i * w j) * ∑ x, p x ^ 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (translated p (e i) (e j)) (mul_nonneg (pos _) (pos _))
    _ = _ := by
      rw [sq, sum_mul, sum_mul]
      exact sum_congr rfl fun i _ => by rw [← sum_mul, ← mul_sum]

theorem triangular (w : I → J → ℚ) (p : G → ℚ)
    (e : I → J → Equiv.Perm G) (pos : ∀ i j, 0 ≤ w i j) :
    (∑ i, ∑ x, (∑ j, w i j * p (e i j x)) ^ 2) ≤
      (∑ i, (∑ j, w i j) ^ 2) * ∑ x, p x ^ 2 := by
  rw [sum_mul]
  exact sum_le_sum fun i _ => step (w i) p (e i) (pos i)

end PooledCost.OpenRows
