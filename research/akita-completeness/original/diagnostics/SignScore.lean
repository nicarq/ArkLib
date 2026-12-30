import EntropyLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock.Overflow

private def splitFee (x : ℝ) := min |x| (x ^ 2 / 2)

private theorem branch_exp (a x : ℝ) :
    (Real.exp (a + x - splitFee x) + Real.exp (a - x - splitFee x)) / 2 ≤
      Real.exp a := by
  have h : Real.cosh x ≤ Real.exp (splitFee x) := by
    rw [splitFee, Monotone.map_min Real.exp_monotone]
    apply le_min _ (Real.cosh_le_exp_half_sq x)
    rw [Real.cosh_eq]
    linarith only [Real.exp_le_exp.mpr (le_abs_self x),
      Real.exp_le_exp.mpr (neg_le_abs x)]
  calc
    _ = Real.exp (a - splitFee x) * Real.cosh x := by
      rw [show a + x - splitFee x = a - splitFee x + x by ring,
        show a - x - splitFee x = a - splitFee x + -x by ring,
        Real.exp_add, Real.exp_add, Real.cosh_eq]
      ring
    _ ≤ Real.exp (a - splitFee x) * Real.exp (splitFee x) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]

private def branchMean (f : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0, p => f p
  | n + 1, p => (branchMean f n (true :: p) + branchMean f n (false :: p)) / 2

private theorem tree_pay {I : Type} [Fintype I] (gap : List Bool → ℝ)
    (score : I → List Bool → ℝ) (incr : I → List Bool → ℝ)
    (plus : ∀ i p, score i (true :: p) = score i p + incr i p - splitFee (incr i p))
    (minus : ∀ i p, score i (false :: p) = score i p - incr i p - splitFee (incr i p))
    (n : ℕ) (p : List Bool)
    (cap : ∀ l, l.length = p.length + n → gap l ≤ 512 * 511)
    (hit : ∀ l, l.length = p.length + n → 0 < gap l → ∃ i, 129 ≤ score i l) :
    branchMean gap n p ≤ (512 * 511 / 2^186) * ∑ i, Real.exp (score i p) := by
  induction n generalizing p with
  | zero =>
    rw [branchMean]
    by_cases h : 0 < gap p
    · obtain ⟨i, hi⟩ := hit p rfl h
      have he : (2 : ℝ)^186 ≤ Real.exp (score i p) := by
        rw [← Real.exp_log (by positivity : 0 < (2 : ℝ)), ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        norm_num
        linarith only [Real.log_two_lt_d9, hi]
      have hl := he.trans (single_le_sum (f := fun j => Real.exp (score j p))
        (fun j _ => (Real.exp_pos _).le) (mem_univ i))
      refine (cap p rfl).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    exact (le_of_not_gt h).trans (by positivity)
  | succ n ih =>
    rw [branchMean]
    have aux (b : Bool) := ih (b :: p)
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using cap)
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hit)
    refine (div_le_div_of_nonneg_right (add_le_add (aux true) (aux false))
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_add, mul_div_assoc, ← sum_add_distrib, Finset.sum_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro i _
    rw [plus, minus]
    exact branch_exp _ _

#print axioms tree_pay

private theorem score_center (w μ e : Fin 512 → ℝ) (m L : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : 0 ≤ m) (cap : ∀ i, w i ≤ m)
    (he : ∀ i, 0 ≤ e i) (total : ∑ i, e i ≤ L)
    (init : ∀ i, μ i ≤ 23196 + e i) :
    ∑ i, w i * (μ i - 23196) ≤ m * L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left total hm)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left (by linarith only [init i] : μ i - 23196 ≤ e i)
    (hw i)).trans (mul_le_mul_of_nonneg_right (cap i) (he i))

private theorem score_detect {u x μ b fee q : ℝ} (miss : 499200000000 < u)
    (center : μ ≤ b) (tilt : 0 < q)
    (fits : u - x + b + (129 + fee) / q ≤ 499200000000) :
    129 ≤ q * (x - μ) - fee := by
  have h : (129 + fee) / q ≤ x - μ := by linarith only [miss, center, fits]
  rw [div_le_iff₀' tilt] at h
  linarith only [h]

set_option maxRecDepth 4096 in
private theorem score_budget {cost remain early later peeled : ℝ}
    (part : cost ≤ remain + 512 * 511 * early + later + peeled)
    (before : early ≤ 1 / 2^173)
    (after : later ≤ 512 * 511 / 2^186 * 4096)
    (exclusions : peeled ≤ 4938 / (1000 * 2^150))
    (rest : remain ≤ 4056 / 2^150) :
    cost < 4061 / 2^150 := by
  have top := add_le_add (add_le_add rest (mul_le_mul_of_nonneg_left before
    (by norm_num : (0 : ℝ) ≤ 512 * 511))) after
  exact lt_of_le_of_lt (part.trans (add_le_add top exclusions)) (by norm_num)

#print axioms score_center
#print axioms score_detect
#print axioms score_budget

end AkitaOriginal.Stock.Overflow
