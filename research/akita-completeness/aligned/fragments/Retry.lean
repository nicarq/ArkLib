import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AkitaAligned

open Finset

def firstMass (p r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => p + r * firstMass p r n

theorem firstMass_exact (p r : ℝ) (n : ℕ) :
    (1-r) * firstMass p r n = p * (1-r^n) := by
  induction n with
  | zero => simp [firstMass]
  | succ k ih =>
    rw [firstMass, pow_succ]
    calc
      _ = (1-r)*p + r*((1-r)*firstMass p r k) := by ring
      _ = _ := by rw [ih]; ring

theorem firstMass_le (p r : ℝ) (n : ℕ) (hp : 0 ≤ p) (hr : 0 ≤ r) (ht : r < 1) :
    firstMass p r n ≤ p / (1-r) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-r), mul_comm, firstMass_exact]
  nlinarith [mul_nonneg hp (pow_nonneg hr n)]

theorem finiteRetry (live reward : ℕ → ℝ) (n : ℕ) (r M : ℝ)
    (hM : 0 ≤ M) (ht : r < 1) (h0 : live 0 = 1)
    (step : ∀ i < n, live (i+1) ≤ r * live i)
    (cost : ∀ i < n, reward i ≤ M * live i) :
    (∑ i ∈ range n, reward i) ≤ M * (1 - live n) / (1-r) := by
  have h : 0 < 1-r := by linarith
  apply (le_div_iff₀ h).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ range n, (M * live i - M * live (i+1)) := by
      apply sum_le_sum
      intro i hi
      have a := mul_le_mul_of_nonneg_left (step i (mem_range.mp hi)) hM
      have b := mul_le_mul_of_nonneg_right (cost i (mem_range.mp hi)) h.le
      linarith
    _ = _ := by
      rw [sum_range_sub' (fun j => M * live j), h0, mul_sub]

theorem exhaustion (live : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) (n : ℕ)
    (h0 : live 0 = 1) (step : ∀ i < n, live (i+1) ≤ r * live i) :
    live n ≤ r^n := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [pow_succ']
    exact (step k (Nat.lt_succ_self k)).trans
      (mul_le_mul_of_nonneg_left (ih fun i hi => step i (by omega)) hr)

theorem aggregateRetry {H : Type*} (histories : Finset H) (w M : H → ℝ)
    (live reward : H → ℕ → ℝ) (n : ℕ) (r : ℝ)
    (hw : ∀ h ∈ histories, 0 ≤ w h) (hm : ∀ h ∈ histories, 0 ≤ M h)
    (ht : r < 1) (h0 : ∀ h ∈ histories, live h 0 = 1)
    (hend : ∀ h ∈ histories, 0 ≤ live h n)
    (step : ∀ h ∈ histories, ∀ i < n, live h (i+1) ≤ r * live h i)
    (cost : ∀ h ∈ histories, ∀ i < n, reward h i ≤ M h * live h i) :
    (∑ h ∈ histories, w h * ∑ i ∈ range n, reward h i) ≤
    (∑ h ∈ histories, w h * M h) / (1-r) := by
  rw [div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro x hx
  rw [← div_eq_mul_inv, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw x hx)
  refine (finiteRetry (live x) (reward x) n r (M x) (hm x hx) ht
    (h0 x hx) (step x hx) (cost x hx)).trans ?_
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith [mul_nonneg (hm x hx) (hend x hx)]

#print axioms firstMass_exact
#print axioms firstMass_le
#print axioms finiteRetry
#print axioms exhaustion
#print axioms aggregateRetry

end AkitaAligned
