import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.OrbitCorrections

open Finset

variable {ι Ω : Type}

theorem aligned (s : Finset ι) (u : Finset Ω) (p : Ω → ℝ)
    (d : ι → ℝ) (z : ι → Ω → ℝ) (t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hunit : ∑ i ∈ u, p i = 1)
    (hd : ∀ j, 0 ≤ d j) (hz : ∀ j i, 0 ≤ z j i ∧ z j i ≤ 1)
    (h : ∀ j, ∑ i ∈ u, p i * z j i ≤ t) :
    ∑ i ∈ u, p i * ∏ j ∈ s, (1 + d j * z j i) ≤
      1 + ((∏ j ∈ s, (1 + d j)) - 1) * t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hunit]
  | @insert j s hj ih =>
    let B := ∏ k ∈ s, (1 + d k)
    have hb : 0 ≤ B := prod_nonneg fun k _ => add_nonneg zero_le_one (hd k)
    have point (i : Ω) : (∏ k ∈ s, (1 + d k * z k i)) ≤ B :=
      prod_le_prod₀ (fun k _ => add_nonneg zero_le_one (mul_nonneg (hd k) (hz k i).1))
        fun k _ => add_le_add le_rfl (mul_le_of_le_one_right (hd k) (hz k i).2)
    simp only [prod_insert hj]
    calc
      _ ≤ ∑ i ∈ u, (p i * ∏ k ∈ s, (1 + d k * z k i)) +
          ∑ i ∈ u, (d j * B) * (p i * z j i) := by
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro i _
        have a := mul_le_mul_of_nonneg_left (point i)
          (mul_nonneg (mul_nonneg (hp i) (hd j)) (hz j i).1)
        linarith only [a]
      _ ≤ (1 + (B - 1) * t) + (d j * B) * t := by
        rw [← mul_sum]
        exact add_le_add ih (mul_le_mul_of_nonneg_left (h j) (mul_nonneg (hd j) hb))
      _ = _ := by change _ = 1 + ((1 + d j) * B - 1) * t; ring

theorem expand (s : Finset ι) (z : ι → ℝ) (h : ∀ j, 0 ≤ z j) :
    1 + ∑ j ∈ s, z j ≤ ∏ j ∈ s, (1 + z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj]
    have a := mul_nonneg (h j) (sum_nonneg (s:=s) (fun k _ => h k))
    have b := mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (h j))
    linarith only [a, b]

theorem rotate (s : Finset ι) (u : Finset Ω) (p : Ω → ℝ)
    (d : ι → ℝ) (z : ι → Ω → ℝ) (x : Ω → ℝ) (c : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hunit : ∑ i ∈ u, p i = 1)
    (hd : ∀ j, 0 ≤ d j) (hz : ∀ j i, 0 ≤ z j i ∧ z j i ≤ 1)
    (hx : ∀ i, 0 ≤ x i) (hc : 0 ≤ c)
    (h : ∀ j, ∑ i ∈ u, p i * z j i ≤ c * ∑ i ∈ u, x i) :
    ∑ i ∈ u, p i * ∏ j ∈ s, (1 + d j * z j i) ≤
      ∏ i ∈ u, (1 + (((∏ j ∈ s, (1 + d j)) - 1) * c) * x i) := by
  have he : 0 ≤ (∏ j ∈ s, (1 + d j)) - 1 := by
    have a := sum_nonneg (s := s) (fun j _ => hd j)
    linarith only [a, expand s d hd]
  refine (aligned s u p d z _ hp hunit hd hz h).trans ?_
  rw [← mul_assoc, mul_sum]
  exact expand u _ (fun i => mul_nonneg (mul_nonneg he hc) (hx i))

end PooledCost.OrbitCorrections
