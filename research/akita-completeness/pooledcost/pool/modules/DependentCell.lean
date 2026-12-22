import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace PooledCost.DependentCell

theorem average {Ω J : Type} [Fintype Ω] [Fintype J]
    (w error : Ω → ℝ) (coeff mass : J → ℝ) (bias : J → Ω → ℝ)
    (var eps : ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ j, 0 ≤ coeff j)
    (hd : ∀ x, 0 ≤ error x ∧ error x ≤ ∑ j, coeff j * bias j x)
    (hb : ∀ j, ∑ x, w x * bias j x ≤ mass j)
    (h₁ : ∑ j, coeff j ^ 2 ≤ var) (h₂ : ∑ j, mass j ^ 2 ≤ eps ^ 2) :
    (∑ x, w x * error x) ^ 2 ≤ var * eps ^ 2 := by
  have pos : 0 ≤ ∑ x, w x * error x :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (hd x).1)
  have step : ∑ x, w x * error x ≤ ∑ j, coeff j * mass j := by
    calc
      _ ≤ ∑ x, w x * ∑ j, coeff j * bias j x :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hd x).2 (hw x))
      _ = ∑ j, coeff j * ∑ x, w x * bias j x := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
          mul_left_comm _ _ _
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j) (hc j)
  calc
    _ ≤ (∑ j, coeff j * mass j) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self pos step
    _ ≤ _ := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ coeff mass).trans
      (mul_le_mul h₁ h₂ (Finset.sum_nonneg fun j _ => sq_nonneg _)
        (le_trans (Finset.sum_nonneg fun j _ => sq_nonneg _) h₁))

theorem event {p b h : ℝ} (hb : 0 ≤ b)
    (grid : p ≤ b^2) (err : h^2 ≤ p*(1-p)*(1/2^55)^2) :
    p+h ≤ b^2 + b/2^55 := by
  have root : h^2 ≤ b^2 * (1/2^55)^2 := by
    refine err.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith only [grid, sq_nonneg p]
  have pos : 0 ≤ b/2^55 := div_nonneg hb (by norm_num)
  have sm : h^2 ≤ (b/2^55)^2 := by
    convert root using 1
    ring
  have small : h ≤ b/2^55 := by
    nlinarith only [pos, sm]
  exact add_le_add grid small

end PooledCost.DependentCell
