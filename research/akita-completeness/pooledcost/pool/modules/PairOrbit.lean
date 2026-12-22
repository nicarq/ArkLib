import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace PooledCost.PairOrbit

variable {I Ω : Type}

def cross (s : Finset I) (x : I → ℝ) :=
  (∑ i ∈ s, x i)^2 - ∑ i ∈ s, x i ^ 2

def cost (s : Finset I) (x : I → ℝ) (r : ℤ) :=
  cross s x - 2*r*(∑ i ∈ s, x i) + r*(r+1)

theorem nonneg (s : Finset I) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (r : ℤ) : 0 ≤ cost s x r := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    have h : 0 ≤ r*(r+1) := by
      rcases le_total 0 r with h | h
      · exact mul_nonneg h (by omega)
      · rcases h.eq_or_lt with eq | neg
        · rw [eq]; simp
        · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    simp only [cost, cross, Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, mul_zero, zero_add]
    exact_mod_cast h
  | @insert i s hi ih =>
    have eq : cost (insert i s) x r =
        (1-x i)*cost s x r + x i*cost s x (r-1) := by
      simp only [cost, cross, Finset.sum_insert hi, Int.cast_sub, Int.cast_one]
      ring
    rw [eq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hx i).2) (ih r))
      (mul_nonneg (hx i).1 (ih (r-1)))

theorem total [Fintype Ω] (s : Finset I) (x : Ω → I → ℝ) (w : Ω → ℝ)
    (hw : ∀ o, 0 ≤ w o) (mass : ∑ o, w o = 1)
    (hx : ∀ o i, 0 ≤ x o i ∧ x o i ≤ 1)
    (r : ℤ) (b : ℝ) (h : (∑ o, w o * cross s (x o)) ≤ b) :
    2*r*(∑ o, w o * ∑ i ∈ s, x o i) ≤ b + r*(r+1) := by
  have local_bound (o : Ω) :
      2*r*(w o * ∑ i ∈ s, x o i) ≤ w o * cross s (x o) + w o * (r*(r+1)) := by
    have h0 := mul_nonneg (hw o) (nonneg s (x o) (hx o) r)
    unfold cost at h0
    linarith only [h0]
  have e := Finset.sum_le_sum (s := Finset.univ) (fun o _ => local_bound o)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, mass, one_mul] at e
  exact e.trans (add_le_add_left h _)

end PooledCost.PairOrbit
