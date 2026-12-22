import Pool.EventPlanes
import Mathlib.Tactic.Linarith

namespace PooledCost.MarginalRepair

open EventPlanes

variable {n k : ℕ}

def retain (f : Fin k → Fin n → ℚ) (i : Fin n) : ℚ :=
  max 0 (1 - ∑ j, (1 - f j i))

theorem marginal (w : Raw n) (f : Fin k → Fin n → ℚ) (x : Fin n → ℚ)
    (lo : ∀ j i, 0 ≤ f j i) (hi : ∀ j i, f j i ≤ 1) (j : Fin k)
    (nx : ∀ i, 0 ≤ x i) :
    mean w (fun i => retain f i * x i) ≤ mean w (fun i => f j i * x i) := by
  apply average_le
  intro i
  apply mul_le_mul_of_nonneg_right _ (nx i)
  apply max_le (lo j i)
  have h : 1 - f j i ≤ ∑ l, (1 - f l i) :=
    Finset.single_le_sum (f := fun l => 1 - f l i)
      (fun l _ => sub_nonneg.mpr (hi l i)) (Finset.mem_univ j)
  linarith only [h]

theorem recover (w : Raw n) (f : Fin k → Fin n → ℚ) (y : Fin n → ℚ)
    (hi : ∀ j i, f j i ≤ 1) (cap : ∀ i, y i ≤ 1) :
    mean w y ≤ mean w (fun i => retain f i * y i) +
        ∑ j, mean w (fun i => 1 - f j i) := by
  unfold mean
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => w.mass i * (1 - f j i)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
  have nn : 0 ≤ ∑ j, (1 - f j i) := Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hi j i)
  have le : retain f i ≤ 1 := max_le zero_le_one (by linarith only [nn])
  have h : 1 - ∑ j, (1 - f j i) ≤ retain f i := le_max_right _ _
  linarith only [h, mul_le_mul_of_nonneg_left (cap i) (sub_nonneg.mpr le)]

theorem repair {U T H B : Type*}
    [AddCommGroup U] [AddCommGroup T] [AddCommGroup H] [AddCommGroup B]
    (t : U →+ T) (h : U →+ H) (b : U →+ B)
    (lift : ∀ z, ∃ u, t u = 0 ∧ h u = z)
    (adjust : ∀ y, ∃ u, t u = 0 ∧ h u = 0 ∧ b u = y) (z : H) :
    ∃ u, t u = 0 ∧ h u = z ∧ b u = 0 := by
  obtain ⟨x, tx, hx⟩ := lift z
  obtain ⟨y, ty, hy, by'⟩ := adjust (-b x)
  exact ⟨x+y, by simp [tx,ty], by simp [hx,hy], by simp [by']⟩

end PooledCost.MarginalRepair
