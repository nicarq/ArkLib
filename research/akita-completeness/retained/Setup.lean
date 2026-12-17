import Mathlib.Tactic

open Finset

namespace Retained

noncomputable def clip (x : ℝ) := max 0 (x-4)

theorem clipStep {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 2) :
    clip (x*y) ≤ clip x + max 0 (y-1) * clip (2*x) := by
  unfold clip
  refine max_le (add_nonneg (le_max_left _ _) (mul_nonneg (le_max_left _ _) (le_max_left _ _))) ?_
  rcases le_total y 1 with h|h
  · rw [max_eq_left (by linarith : y-1 ≤ 0), zero_mul, add_zero]
    exact le_trans (by nlinarith : x*y-4 ≤ x-4) (le_max_right _ _)
  · rw [max_eq_right (by linarith : 0 ≤ y-1)]
    have a := mul_le_mul_of_nonneg_left (le_max_right 0 (x-4)) (show 0 ≤ 2-y by linarith)
    have b := mul_le_mul_of_nonneg_left (le_max_right 0 (2*x-4)) (show 0 ≤ y-1 by linarith)
    have c := mul_le_mul_of_nonneg_right h (le_max_left 0 (x-4))
    linarith only [a,b,c]

theorem freshWord {ι : Type*} [Fintype ι] (w r : ι → ℝ) (x δ : ℝ)
    (hx : 0 ≤ x) (hw : ∀ i, 0 ≤ w i) (sum : ∑ i, w i = 1)
    (cap : ∀ i, r i ≤ 2) (tv : ∑ i, w i * max 0 (r i - 1) ≤ δ) :
    ∑ i, w i * clip (x * r i) ≤ clip x + δ * clip (2*x) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (clipStep hx (cap i)) (hw i)
  simp_rw [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, sum, one_mul] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right tv (le_max_left _ _)) _)

theorem threeSteps (a b c : ℕ → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (ha : a 0 = 0) (hb : b 0 = 0) (hc : c 0 = 0)
    (sa : ∀ n, a (n+1) ≤ a n + δ*b n)
    (sb : ∀ n, b (n+1) ≤ b n + δ*c n)
    (sc : ∀ n, c (n+1) ≤ c n + δ*8) (n : ℕ) :
    a n ≤ 8 * n.choose 3 * δ^3 ∧ b n ≤ 8 * n.choose 2 * δ^2 ∧ c n ≤ 8 * n * δ := by
  induction n with
  | zero => simp [ha,hb,hc]
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_succ_succ]
    simp only [Nat.cast_add, Nat.choose_one_right, Nat.cast_succ]
    refine ⟨?_,?_,?_⟩
    · linarith only [sa n, ih.1, mul_le_mul_of_nonneg_left ih.2.1 hd]
    · linarith only [sb n, ih.2.1, mul_le_mul_of_nonneg_left ih.2.2 hd]
    · linarith only [sc n, ih.2.2]

theorem setupTransfer {ι : Type*} [Fintype ι] (w r loss : ι → ℝ) (u e : ℝ)
    (hw : ∀ i, 0 ≤ w i) (lo : ∀ i, 0 ≤ loss i) (hi : ∀ i, loss i ≤ 1)
    (uniform : ∑ i, w i * loss i ≤ u) (extra : ∑ i, w i * clip (r i) ≤ e) :
    ∑ i, w i * (r i * loss i) ≤ 4*u+e := by
  have cell (i : ι) : w i * (r i * loss i) ≤ 4*(w i * loss i)+w i * clip (r i) := by
    have a := mul_le_mul_of_nonneg_right (le_max_right 0 (r i-4)) (lo i)
    have b := mul_le_mul_of_nonneg_left (hi i) (le_max_left 0 (r i-4))
    have c : r i * loss i ≤ 4*loss i+clip (r i) := by unfold clip; linarith
    linarith only [mul_le_mul_of_nonneg_left c (hw i)]
  have h := sum_le_sum (s := univ) fun i _ => cell i
  rw [sum_add_distrib, ← mul_sum] at h
  linarith

end Retained
