import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.BandCap

open Finset

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem extend (s : Finset I) (v w : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    (bound : ∀ i, v i ≤ w i) :
    (∏ i ∈ s, v i) ≤ ∏ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact mul_le_mul (bound i) ih (prod_nonneg fun j _ => hv j)
      ((hv i).trans (bound i))

theorem restore [DecidableEq I] (erased : Finset I) (f : ℝ) (v : I → ℝ)
    (K : ℕ) (cost : erased.card ≤ K)
    (hf : 0 ≤ f) (cap : f ≤ 1) (hv : ∀ i, 0 ≤ v i) :
    f^K * ∏ i ∈ univ \ erased, v i ≤ ∏ i, max f (v i) := by
  have initial : f^K ≤ ∏ i ∈ erased, max f (v i) := by
    refine (pow_le_pow_of_le_one hf cap cost).trans ?_
    rw [← prod_const]
    exact extend erased _ _ (fun _ => hf) (fun _ => le_max_left _ _)
  have kept : (∏ i ∈ univ \ erased, v i) ≤ ∏ i ∈ univ \ erased, max f (v i) :=
    extend _ v _ hv (fun _ => le_max_right _ _)
  rw [← prod_sdiff (f := fun i => max f (v i)) (subset_univ erased),
    mul_comm (∏ i ∈ univ \ erased, max f (v i))]
  exact mul_le_mul initial kept (prod_nonneg fun i _ => hv i)
    (prod_nonneg fun _ _ => hf.trans (le_max_left _ _))

theorem capped (p v : I → ℝ) (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (f μ r : ℝ) (hr : 0 < r) (mean : ∑ i, p i * v i = μ)
    (square : ∑ i, p i * (v i - f)^2 ≤ r^2) :
    (∑ i, p i * max f (v i)) ≤ (f + μ + r)/2 := by
  have single (x : ℝ) : 4*r*max f x ≤ 2*r*(f+x) + r^2 + (x-f)^2 := by
    rcases le_total f x with h | h
    · rw [max_eq_right h]
      linarith only [sq_nonneg (x-f-r)]
    rw [max_eq_left h]
    linarith only [sq_nonneg (x-f+r)]
  have weighted := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (single (v i)) (hp i))
  have lhs : ∑ i, p i * (4*r*max f (v i)) = 4*r*∑ i, p i * max f (v i) := by
    simp_rw [mul_left_comm (p _) (4*r), ← mul_sum]
  have rhs : ∑ i, p i * (2*r*(f+v i) + r^2 + (v i-f)^2) =
      2*r*(f+μ) + r^2 + ∑ i, p i * (v i-f)^2 := by
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, total, one_mul]
    simp_rw [mul_left_comm (p _) (2*r), ← mul_sum, mean]
  rw [lhs, rhs] at weighted
  apply le_of_mul_le_mul_left _ hr
  linarith only [weighted, square]

theorem subproduct (p v : I → ℝ) (q w : J → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hw : ∀ j, 0 ≤ w j)
    (unit : ∀ j, w j ≤ 1) (f B : ℝ) (hf : 0 ≤ f)
    (positive : 0 < ∑ j, q j * w j)
    (full : (∑ i, p i * ∑ j, q j * max f (v i * w j)) ≤
      B * (∑ i, p i * v i) * ∑ j, q j * w j) :
    (∑ i, p i * max f (v i)) ≤ B * ∑ i, p i * v i := by
  apply le_of_mul_le_mul_right _ positive
  refine le_trans ?_ full
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hp i)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hq j)
  rw [max_mul_of_nonneg _ _ (hw j)]
  exact max_le_max (mul_le_of_le_one_right hf (unit j)) le_rfl

end PooledCost.BandCap
