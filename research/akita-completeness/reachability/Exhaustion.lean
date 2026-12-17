import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace SparseAdmission

variable {I : Type*} [Fintype I]

theorem leftTail (μ z : I → ℝ) (hit : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hunit : ∑ i, μ i = 1)
    (hm : ∑ i, μ i * z i = 0)
    {v d : ℝ} (hv : 0 < v) (hd : 0 < d)
    (hvar : ∑ i, μ i * (z i)^2 ≤ v)
    (hh : ∀ i, hit i = 0 ∨ (hit i = 1 ∧ z i ≤ -d)) :
    (∑ i, μ i * hit i) ≤ v / (v+d^2) := by
  have he : (∑ i, μ i * hit i) * (v+d^2)^2 ≤
      (∑ i, μ i * (z i)^2) * d^2 - (∑ i, μ i * z i) * (2*v*d) + (∑ i, μ i) * v^2 := by
    simp only [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have hi : hit i * (v + d^2)^2 ≤ (d * z i - v)^2 := by
      rcases hh i with hz | ⟨ho,hz⟩
      · rw [hz, zero_mul]
        exact sq_nonneg _
      rw [ho, one_mul]
      have h1 : v + d^2 ≤ v - d * z i := by nlinarith
      have h2 := mul_self_le_mul_self (show 0 ≤ v+d^2 by positivity) h1
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hi (hμ i)]
  rw [hm,hunit] at he
  have hp : 0 < v + d^2 := by positivity
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ hp
  nlinarith [mul_le_mul_of_nonneg_right hvar (sq_nonneg d)]

theorem profileBound (μ z hit : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hunit : ∑ i, μ i = 1)
    (hm : ∑ i, μ i * z i = 0)
    (hvar : ∑ i, μ i * (z i)^2 ≤ 406067858766634)
    (hh : ∀ i, hit i = 0 ∨ (hit i = 1 ∧ z i ≤ -(920038436 - 776026197))) :
    (∑ i, μ i * hit i) < 19204 / 1000000 := by
  have he := leftTail μ z hit hμ hunit (v:=406067858766634)
    (d:=920038436 - 776026197) hm (by norm_num) (by norm_num) hvar hh
  apply lt_of_le_of_lt he
  norm_num

theorem jointBound (μ bad mass : I → ℝ) (η p : ℝ) (n : ℕ)
    (hμ : ∀ i, 0 ≤ μ i) (hunit : ∑ i, μ i = 1)
    (hex : ∑ i, μ i * bad i ≤ η)
    (hgood : ∀ i, mass i ≤ bad i + (1-p)^n) :
    (∑ i, μ i * mass i) ≤ η + (1-p)^n := by
  calc
    _ ≤ ∑ i, μ i * (bad i + (1-p)^n) := by
      exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hgood i) (hμ i)
    _ = (∑ i, μ i * bad i) + (1-p)^n := by
      simp_rw [mul_add, sum_add_distrib, ← sum_mul, hunit, one_mul]
    _ ≤ _ := add_le_add_left hex _

#print axioms profileBound
#print axioms jointBound

end SparseAdmission
