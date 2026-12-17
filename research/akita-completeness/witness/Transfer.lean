import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace WitnessTransfer

variable {I J : Type*} [Fintype I] [Fintype J]

theorem fixedEnergy (v : I → J → ℝ) (x : I → ℝ) (a : ℝ)
    (diag : ∀ i, ∑ j, v i j ^ 2 = a)
    (orth : ∀ i k, i ≠ k → ∑ j, v i j * v k j = 0) :
    (∑ j, (∑ i, x i * v i j)^2) = a * ∑ i, x i ^ 2 := by
  classical
  have hp (j : J) : (∑ i, x i * v i j)^2 =
      ∑ i, ∑ k, (x i * x k) * (v i j * v k j) := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  simp_rw [hp]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single i]
  · simp_rw [← sq, diag]
    ring
  · exact fun k _ hk ↦ by rw [orth i k (Ne.symm hk), mul_zero]
  · simp

theorem aboveCap (v : I → J → ℝ) (x : I → ℝ)
    (diag : ∀ i, ∑ j, v i j ^ 2 = 12902400)
    (orth : ∀ i k, i ≠ k → ∑ j, v i j * v k j = 0)
    (weight : ∑ i, x i ^ 2 = 4 * 31) :
    1457283367 < ∑ j, (∑ i, x i * v i j)^2 := by
  rw [fixedEnergy v x 12902400 diag orth, weight]
  norm_num

def firstMass (n : ℕ) (retry event : ℝ) : ℝ :=
  ∑ i ∈ range n, retry^i * event

theorem selection (n : ℕ) (hn : 0 < n) (s p r : ℝ)
    (hs : 0 < s) (hp : 0 < p) (h : s * p ≤ 1) :
    firstMass n (1 - s*p) (s*r) / firstMass n (1 - s*p) (s*p) = r/p := by
  have hnonneg : 0 ≤ 1 - s*p := sub_nonneg.mpr h
  have hseries : 0 < ∑ i ∈ range n, (1 - s*p)^i := by
    apply sum_pos'
    · exact fun i _ ↦ pow_nonneg hnonneg i
    · exact ⟨0, mem_range.mpr hn, by simp⟩
  unfold firstMass
  rw [← sum_mul, ← sum_mul]
  field_simp

#print axioms aboveCap
#print axioms selection

end WitnessTransfer
