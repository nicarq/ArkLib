import Challenge
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock

def zeroAttempt (h : ℕ) : Attempt h := fun _ => ⟨0, by positivity⟩

instance (h : ℕ) : Nonempty (Attempt h) := ⟨zeroAttempt h⟩

def zeroCoins : Coins :=
  (fun _ => ⟨0, by decide⟩, fun _ _ _ => ⟨0, by decide⟩, fun h _ => zeroAttempt h.val)

instance : Nonempty Coins := ⟨zeroCoins⟩

variable {α : Type} [Fintype α]

theorem mean_sub (F G : α → ℝ) :
    mean (fun x => F x - G x) = mean F - mean G := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_add (F G : α → ℝ) :
    mean (fun x => F x + G x) = mean F + mean G := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_scale (a : ℝ) (F : α → ℝ) :
    mean (fun x => a * F x) = a * mean F := by
  simp only [mean, Finset.mul_sum, mul_left_comm a]

theorem mean_const [Nonempty α] (v : ℝ) : mean (fun _ : α => v) = v := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, h]

theorem mean_mono {F G : α → ℝ} (h : ∀ x, F x ≤ G x) : mean F ≤ mean G :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)

theorem mean_mul_prod (n : ℕ) (F : α → ℝ) :
    mean (fun a : Fin n → α => ∏ i, F (a i)) = mean F ^ n := by
  have e := Fintype.prod_sum (κ := fun _ : Fin n => α)
    (fun (_ : Fin n) (x : α) => (Fintype.card α : ℝ)⁻¹ * F x)
  simp only [mean, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← inv_pow]
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using e.symm

theorem none_iff {h n : ℕ} (x : Vector) (a : Fin n → Attempt h) :
    first x a = none ↔ ∀ i, trial x (a i) = none := by
  simp [first, List.findSome?_eq_none_iff, List.mem_ofFn]

theorem first_failure (h n : ℕ) (x : Vector) :
    mean (fun a : Fin n → Attempt h => if first x a = none then 1 else 0)
      = (1 - admission h x) ^ n := by
  let F : Attempt h → ℝ := fun a => if trial x a = none then 1 else 0
  have e : mean F = 1 - admission h x := by
    have p : F = fun a => 1 - (if trial x a = none then 0 else 1) := by
      funext a
      unfold F
      split <;> simp
    rw [p, mean_sub, mean_const, admission]
  rw [← e, ← mean_mul_prod]
  congr 1
  funext a
  simp only [none_iff, F, Finset.prod_ite_zero, Finset.prod_const_one, mem_univ, forall_true_left]

theorem admission_bounds (h : ℕ) (x : Vector) :
    0 ≤ admission h x ∧ admission h x ≤ 1 := by
  unfold admission
  constructor
  · conv_lhs => rw [← mean_const (α := Attempt h) 0]
    exact mean_mono fun _ => by split <;> simp
  · conv_rhs => rw [← mean_const (α := Attempt h) 1]
    exact mean_mono fun _ => by split <;> simp

theorem score_bounds (f : Coefficients) (r : Query) (h : Fin 7) (ω : Coins) :
    0 ≤ score f r h ω ∧ score f r h ω ≤ 1 := by
  unfold score
  split
  · simp
  · exact admission_bounds _ _

theorem exhaustion_eq (f : Coefficients) (r : Query) (h : Fin 7) :
    exhaustion f r h = mean (fun ω =>
      match reached f r ω h.val with
      | none => 0
      | some x => mean (fun a : Fin 4096 → Attempt h.val =>
          if first x a = none then 1 else 0)) := by
  unfold exhaustion score
  refine congrArg (@mean Coins _) ?_
  funext ω
  cases reached f r ω h.val with
  | none => simp
  | some x => exact (first_failure _ _ _).symm

end AkitaOriginal.Stock
