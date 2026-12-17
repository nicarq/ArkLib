import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace AkitaSelection

theorem retryUpper (N : ℕ) {q r b : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 0 ≤ r) (hb : r ≤ b) :
    ∑ i ∈ range N, q^i * r ≤ (N : ℝ) * b := by
  calc
    _ ≤ ∑ _i ∈ range N, b := by
      refine sum_le_sum fun i _ ↦ ?_
      exact le_trans (mul_le_of_le_one_left hr (pow_le_one₀ hq hq')) hb
    _ = _ := by simp

theorem selectionTV {p r t : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ p) (ht : 0 ≤ t) (ht' : t ≤ 1-p) :
    |r / p - (r + t)| ≤ 1 - p := by
  have h : 0 ≤ 1 - p := by linarith
  have split : r / p - (r+t) = (r/p)*(1-p)-t := by
    have hdiv : r / p * p = r := div_mul_cancel₀ r hp.ne'
    linarith
  rw [split, abs_le]
  have hb : 0 ≤ r/p := div_nonneg hr hp.le
  have hc : r/p ≤ 1 := (div_le_one hp).mpr hr'
  exact ⟨by linarith [mul_nonneg hb h], by linarith [mul_le_of_le_one_left h hc]⟩

theorem hingeBound {ι : Type*} [Fintype ι]
    (μ z hit : ι → ℝ) {t u : ℝ} (htu : t < u)
    (hμ : ∀ i, 0 ≤ μ i) (hh : ∀ i, hit i = 0 ∨ (hit i = 1 ∧ u ≤ z i)) :
    (∑ i, μ i * hit i) ≤ (∑ i, μ i * max 0 (z i - t)) / (u-t) := by
  apply (le_div_iff₀ (sub_pos.mpr htu)).mpr
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hμ i)
  rcases hh i with hi | ⟨hi,hz⟩
  · rw [hi,zero_mul]
    exact le_max_left _ _
  rw [hi,one_mul]
  exact le_trans (sub_le_sub_right hz t) (le_max_right _ _)

theorem relaxationObstruction {prob reject selected : ℝ}
    (hmean : 14680064 ≤ 10800000 + (29360128 - 10800000)*prob)
    (hreject : reject ≤ 1 / 2^55) (hselect : prob - reject ≤ selected) :
    209 / 1000 < selected := by
  linarith

#print axioms retryUpper
#print axioms selectionTV
#print axioms hingeBound
#print axioms relaxationObstruction
end AkitaSelection
