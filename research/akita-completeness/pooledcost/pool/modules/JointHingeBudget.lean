import Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.JointHingeBudget

variable {m n : ℕ}

theorem supporting (t a p : Fin n → ℚ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) :
    ∑ i, p i * t i ≤ ∑ i, p i * a i + ∑ i, max (t i - a i) 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (t i - a i) 0) (hp i)
  have h₂ := mul_le_of_le_one_left (le_max_right (t i - a i) 0) (hp' i)
  linarith

theorem contact (t a p : Fin n → ℚ)
    (hp : ∀ i, (p i = 0 ∧ t i ≤ a i) ∨ (p i = 1 ∧ a i ≤ t i)) :
    ∑ i, p i * t i = ∑ i, p i * a i + ∑ i, max (t i - a i) 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases hp i with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [max_eq_right (sub_nonpos.mpr h'), h]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h'), h]
    ring

theorem debit (x y d : Fin n → ℚ) (q g : Fin m → ℚ) (w : Fin m → Fin n → ℚ)
    (hx : ∀ i, x i ≤ y i) (hq : ∀ j, 0 ≤ q j)
    (hd : ∀ i, ∑ j, q j * w j i ≤ d i)
    (hg : ∀ j, g j ≤ ∑ i, w j i * (y i - x i)) :
    ∑ i, d i * x i + ∑ j, q j * g j ≤ ∑ i, d i * y i := by
  have h : ∑ j, q j * g j ≤ ∑ i, d i * (y i - x i) := by
    calc
      _ ≤ ∑ j, q j * ∑ i, w j i * (y i - x i) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hg j) (hq j))
      _ = ∑ i, (∑ j, q j * w j i) * (y i - x i) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (hd i) (sub_nonneg.mpr (hx i)))
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  linarith

end PooledCost.JointHingeBudget
