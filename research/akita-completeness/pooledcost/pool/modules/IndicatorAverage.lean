import Statement
import Pool.IndicatorSquare
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace PooledCost.Independent

variable {n : ℕ}

theorem mean_scale (w : Raw n) (c : ℚ) (f : Fin n → ℚ) :
    mean w (fun i => c * f i) = c * mean w f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem mean_add (w : Raw n) (f g : Fin n → ℚ) :
    mean w (fun i => f i + g i) = mean w f + mean w g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_const (w : Raw n) (c : ℚ) : mean w (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, w.total, one_mul]

theorem mean_centered (w : Raw n) (z : Fin n → ℚ) :
    mean w (fun i => z i - mean w z) = 0 := by
  simp only [sub_eq_add_neg, mean_add, mean_const, add_neg_cancel]

theorem indicator_average (w : Raw n) (z : Fin n → ℚ) (a t : ℚ) :
    let μ := mean w z
    let p := mean w (fun i => above a (z i))
    2 * t * mean w (fun i => max (z i - a) 0) +
      mean w (fun i => (z i - μ - t * (above a (z i) - p)) ^ 2) =
        variance w z + t ^ 2 * p * (1 - p) - 2 * t * (a - μ) * p := by
  intro μ p
  rw [← mean_scale, ← mean_add]
  simp only [indicator_square, mean_add, mean_scale, mean_const, μ, mean_centered, variance, p]
  ring

end PooledCost.Independent
