import First
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock

theorem quadratic_power (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    ∃ b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧
      a ^ n + b * (1 - a) + c * (1 - a) ^ 2 = 1 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        x ^ n ≤ a ^ n + b * (x - a) + c * (x - a) ^ 2 := by
  induction n with
  | zero => exact ⟨0, 0, le_rfl, le_rfl, by simp, fun x _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨b, c, hb, hc, e, h⟩ := ih
    refine ⟨a ^ n + a * b, b + c, by positivity, by positivity, ?_, ?_⟩
    · rw [pow_succ]
      linear_combination e
    intro x hx hx'
    rw [pow_succ, pow_succ]
    calc
      _ ≤ (a ^ n + b * (x - a) + c * (x - a) ^ 2) * x :=
          mul_le_mul_of_nonneg_right (h x hx hx') hx
      _ ≤ _ := by
        have t := mul_le_of_le_one_right (mul_nonneg hc (sq_nonneg (x - a))) hx'
        linarith only [t]

variable {α : Type} [Fintype α] [Nonempty α]

def variance (F : α → ℝ) : ℝ := mean (fun x => (F x - mean F) ^ 2)

theorem shifted_square (F : α → ℝ) (u : ℝ) :
    mean (fun x => (u - F x) ^ 2) = variance F + (u - mean F) ^ 2 := by
  have e : (fun x => (u - F x) ^ 2) =
      fun x => (F x - mean F) ^ 2 +
        (2 * (mean F - u) * (F x - mean F) + (u - mean F) ^ 2) := by
    funext x
    ring
  rw [e, mean_add, mean_add, mean_scale, mean_sub, mean_const, mean_const, variance]
  ring

private theorem combine (u μ v a b c y : ℝ) (hμ : 0 < μ) (hv : 0 ≤ v)
    (hu : μ * (u - μ) = v) (h : a + b * u + c * u ^ 2 = 1)
    (hy : y ≤ a + b * (u - μ) + c * (v + (u - μ) ^ 2)) :
    y ≤ (v + μ ^ 2 * a) / (v + μ ^ 2) := by
  apply (le_div_iff₀ (by positivity : 0 < v + μ ^ 2)).mpr
  apply (mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ v + μ ^ 2)).trans
  rw [← hu]
  exact le_of_eq (by linear_combination μ * (u - μ) * h)

theorem retry_bound (F : α → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (n : ℕ) (hμ : 0 < mean F) (v : ℝ) (hv : variance F ≤ v)
    (hu : mean F + v / mean F ≤ 1) :
    mean (fun x => (1 - F x) ^ n) ≤
      (v + (mean F) ^ 2 * (1 - (mean F + v / mean F)) ^ n) / (v + (mean F) ^ 2) := by
  let μ := mean F
  let u := μ + v / μ
  obtain ⟨b, c, _, hc, e, h⟩ := quadratic_power (1 - u) (sub_nonneg.mpr hu) n
  rw [sub_sub_cancel] at e
  have hv' : 0 ≤ v :=
    le_trans (by unfold variance mean; exact Finset.sum_nonneg fun _ _ => by positivity) hv
  have eq : μ * (u - μ) = v := by
    dsimp only [u]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hμ.ne']
  apply combine u μ v _ b c _ hμ hv' eq e
  calc
    _ ≤ mean (fun x => (1 - u) ^ n + b * (u - F x) + c * (u - F x) ^ 2) := by
      apply mean_mono
      intro x
      have w := h (1 - F x) (sub_nonneg.mpr (hF x).2) (sub_le_self 1 (hF x).1)
      rwa [show 1 - F x - (1 - u) = u - F x by ring] at w
    _ ≤ _ := by
      rw [mean_add, mean_add, mean_const, mean_scale, mean_scale, mean_sub, mean_const, shifted_square]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add_left hv _) hc)

theorem exhaustion_le (f : Coefficients) (r : Query) (h : Fin 7) :
    0 < mean (score f r h) → ∀ v, variance (score f r h) ≤ v →
      mean (score f r h) + v / mean (score f r h) ≤ 1 →
      exhaustion f r h ≤
        (v + (mean (score f r h)) ^ 2 *
          (1 - (mean (score f r h) + v / mean (score f r h))) ^ 4096) /
          (v + (mean (score f r h)) ^ 2) := by
  unfold exhaustion
  exact retry_bound (score f r h) (score_bounds f r h) 4096

end AkitaOriginal.Stock
