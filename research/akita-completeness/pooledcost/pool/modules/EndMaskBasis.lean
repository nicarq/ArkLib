import Pool.EndImagePrice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace PooledCost.EndMaskBasis

variable {n : ℕ}

def tail (w : Raw n) (x : Fin n → ℚ) (a : ℚ) : ℚ :=
  mean w (fun i => if a < x i then 1 else 0)

def hinge (w : Raw n) (x : Fin n → ℚ) (a : ℚ) : ℚ :=
  mean w (fun i => max (x i - a) 0)

theorem decrement (w : Raw n) (x : Fin n → ℚ) (a b : ℚ) :
    hinge w x a ≤ hinge w x b + (b - a) * tail w x a := by
  simp only [tail, hinge, mean, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (b - a), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
  split
  · rename_i h
    rw [max_eq_left (sub_nonneg.mpr h.le), mul_one]
    linarith only [le_max_left (x i - b) (0 : ℚ)]
  · rename_i h
    rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h)), mul_zero, add_zero]
    exact le_max_right _ _

theorem greedy (w : Raw n) (x : Fin n → ℚ) (k : ℕ) (g : ℕ → ℚ)
    (largest : ∀ i, x i ≤ g 0)
    (sorted : ∀ j < k, g (j+1) ≤ g j)
    (excluded : ∀ j < k, ((k:ℚ) + 1) * tail w x (g (j+1)) ≤ (j:ℚ) + 1) :
    ((k:ℚ) + 1) * mean w x ≤ ∑ j ∈ Finset.range (k+1), g j := by
  have walk (i : ℕ) (hi : i ≤ k) :
      ((k:ℚ) + 1) * hinge w x (g i) + i * g i ≤ ∑ j ∈ Finset.range i, g j := by
    induction i with
    | zero =>
      have h : hinge w x (g 0) = 0 := by
        unfold hinge mean
        apply Finset.sum_eq_zero
        intro j _
        simp only [max_eq_right (sub_nonpos.mpr (largest j)), mul_zero]
      simp [h]
    | succ i ih =>
      have h : i < k := hi
      have a := mul_le_mul_of_nonneg_left (decrement w x (g (i+1)) (g i))
        (show 0 ≤ (k:ℚ) + 1 by positivity)
      have b := mul_le_mul_of_nonneg_right (excluded i h) (sub_nonneg.mpr (sorted i h))
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [a, b, ih h.le]
  have endstep : mean w x ≤ hinge w x (g k) + g k := by
    have const : g k = ∑ i, w.mass i * g k := by
      rw [← Finset.sum_mul, w.total, one_mul]
    conv_rhs => rhs; rw [const]
    simp only [hinge, mean, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
    linarith only [le_max_left (x i - g k) (0:ℚ)]
  rw [Finset.sum_range_succ]
  linarith only [walk k le_rfl, mul_le_mul_of_nonneg_left endstep
      (show 0 ≤ (k:ℚ) + 1 by positivity)]

theorem average (w : Raw n) (x : Fin n → ℚ) (k : ℕ) (g : ℕ → ℚ)
    (largest : ∀ i, x i ≤ g 0)
    (sorted : ∀ j < k, g (j+1) ≤ g j)
    (excluded : ∀ j < k, ((k:ℚ) + 1) * tail w x (g (j+1)) ≤ (j:ℚ) + 1)
    (cap : ℚ) (budget : ∑ j ∈ Finset.range (k+1), g j ≤ ((k:ℚ) + 1) * cap) :
    mean w x ≤ cap := by
  exact le_of_mul_le_mul_left ((greedy w x k g largest sorted excluded).trans budget)
    (show 0 < (k:ℚ) + 1 by positivity)

end PooledCost.EndMaskBasis
