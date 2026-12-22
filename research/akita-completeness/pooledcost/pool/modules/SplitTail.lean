import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.SplitTail

open Finset

variable {ι : Type}

def residual (a b x : ℚ) : ℚ := x ^ 2 + a * x - b

def tail (a b x : ℚ) : ℚ := max (residual a b (max x 0)) 0 ^ 2

theorem tangent (a b x y : ℚ) (hv : 0 ≤ residual a b y) :
    residual a b y ^ 2 + 2 * residual a b y * (2*y + a) * (x-y) ≤
      residual a b x ^ 2 := by
  have h₁ := sq_nonneg (residual a b x - residual a b y)
  have h₂ := mul_nonneg hv (sq_nonneg (x-y))
  unfold residual at h₁ h₂ ⊢
  nlinarith only [h₁,h₂]

theorem separate (s : Finset ι) (w x : ι → ℚ) (a b y : ℚ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (hy : y ≤ ∑ i ∈ s, w i * x i) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    tail a b y ≤ ∑ i ∈ s, w i * residual a b (x i) ^ 2 := by
  have h₀ : 0 ≤ ∑ i ∈ s, w i * residual a b (x i) ^ 2 :=
    sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  unfold tail
  rcases le_total y 0 with h | h
  · have hn : residual a b 0 ≤ 0 := by
      unfold residual
      linarith
    simpa only [max_eq_right h, max_eq_right hn, zero_pow (by decide : 2 ≠ 0)] using h₀
  rw [max_eq_left h]
  rcases le_total (residual a b y) 0 with hv | hv
  · simpa only [max_eq_right hv, zero_pow (by decide : 2 ≠ 0)] using h₀
  rw [max_eq_left hv]
  let u := 2 * residual a b y * (2*y+a)
  have hu : 0 ≤ u :=
    mul_nonneg (mul_nonneg (by norm_num) hv) (by linarith)
  have h₁ : ∑ i ∈ s, (w i * residual a b y ^ 2 + (w i * x i - w i * y) * u) ≤
      ∑ i ∈ s, w i * residual a b (x i) ^ 2 := by
    refine sum_le_sum fun i hi => ?_
    have h₂ := mul_le_mul_of_nonneg_left (tangent a b (x i) y hv) (hw i hi)
    unfold u
    nlinarith only [h₂]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, ← sum_mul, mass, one_mul, one_mul] at h₁
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hy) hu)) h₁

end PooledCost.SplitTail
