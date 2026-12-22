import Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace PooledCost.SuffixChoice

variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ]

theorem adaptive (w : Ω → ℝ) (pick : Ω → Λ) (cost : Λ → Ω → ℝ)
    (bound : ℝ) (hw : ∀ x, 0 ≤ w x) (hc : ∀ l x, 0 ≤ cost l x)
    (fixed : ∀ l, ∑ x, w x * cost l x ≤ bound) :
    ∑ x, w x * cost (pick x) x ≤ Fintype.card Λ * bound := by
  calc
    _ ≤ ∑ x, ∑ l, w x * cost l x := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact Finset.single_le_sum (f := fun l => w x * cost l x)
        (fun l _ => mul_nonneg (hw x) (hc l x)) (Finset.mem_univ (pick x))
    _ ≤ ∑ _ : Λ, bound := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun l _ => fixed l
    _ = _ := by simp

theorem squared (w : Ω → ℝ) (pick : Ω → Λ) (f : Λ → Ω → ℝ)
    (bound : ℝ) (hw : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1)
    (fixed : ∀ l, ∑ x, w x * (f l x) ^ 2 ≤ bound) :
    (∑ x, w x * f (pick x) x) ^ 2 ≤ Fintype.card Λ * bound := by
  let y x := f (pick x) x
  let a := ∑ x, w x * y x
  have h : 0 ≤ ∑ x, w x * (y x ^ 2 - 2*a*y x + a^2) := by
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg (hw x)
    linarith only [sq_nonneg (y x - a)]
  have sub : ∑ x, w x * (2*a*y x) = 2*a*a := by
    change _ = 2*a * (∑ x, w x * y x)
    rw [Finset.mul_sum _ _ (2*a)]
    exact Finset.sum_congr rfl fun x _ => mul_left_comm (w x) (2*a) (y x)
  have cst : ∑ x, w x * a^2 = a^2 := by rw [← Finset.sum_mul, total, one_mul]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, sub, cst] at h
  apply le_trans _ (adaptive w pick (fun l x => f l x ^ 2) bound hw
    (fun _ _ => sq_nonneg _) fixed)
  change a ^ 2 ≤ ∑ x, w x * y x ^ 2
  linarith only [h]

theorem withLoss (w : Ω → ℝ) (pick : Ω → Λ) (cost : Λ → Ω → ℝ)
    (actual missed : Ω → ℝ) (fee bound : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hc : ∀ l x, 0 ≤ cost l x)
    (point : ∀ x, actual x ≤ missed x + cost (pick x) x)
    (loss : ∑ x, w x * missed x ≤ fee)
    (fixed : ∀ l, ∑ x, w x * cost l x ≤ bound) :
    (∑ x, w x * actual x) ≤ fee + Fintype.card Λ * bound := by
  apply le_trans _ (add_le_add loss (adaptive w pick cost bound hw hc fixed))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (point x) (hw x)

end PooledCost.SuffixChoice
