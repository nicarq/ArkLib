import OAI.Combinatorics.Ryser.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OAI.RyserCoveringCounterexample
open OAI.RyserCoveringCounterexample.FiniteLaw
open Finset

namespace AkitaReach

variable {A H : Type} [Fintype A] [Fintype H]

noncomputable def excess (p q : FiniteLaw A) : ℝ :=
  ∑ a, max 0 (p.weight a - q.weight a)

theorem compareScore (p q : FiniteLaw A) (f : A → ℝ) (unit : ∀ a, f a ∈ Set.Icc (0:ℝ) 1) :
    p.expectation f - q.expectation f ≤ excess p q := by
  unfold expectation excess
  rw [← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sub_mul]
  have h := unit a
  by_cases s : 0 ≤ p.weight a - q.weight a
  · exact (mul_le_of_le_one_right s h.2).trans (le_max_right _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge s) h.1).trans (le_max_left _ _)

def continuation (next : ℝ) (hit : A → ℝ) : Option A → ℝ
  | none => next
  | some a => hit a

theorem nextStep (p q : FiniteLaw (Option A)) (a b : ℝ) (hit : A → ℝ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hg : ∀ x, hit x ∈ Set.Icc (0:ℝ) 1)
    {r : ℝ} (hr : q.weight none ≤ r) :
    max 0 (p.expectation (continuation a hit) - q.expectation (continuation b hit)) ≤
      excess p q + r*max 0 (a-b) := by
  have h := compareScore p q (continuation a hit) (by rintro (_|x); exact ha; exact hg x)
  have eq : q.expectation (continuation a hit) - q.expectation (continuation b hit) =
      q.weight none * (a-b) := by
    rw [← expectation_sub, expectation, sum_eq_single none]
    · rfl
    · rintro (_|x) _ hx
      · exact (hx rfl).elim
      · simp [continuation]
    · simp
  have z := le_max_left (0:ℝ) (a-b)
  have mul := (mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (a-b)) (q.nonneg none)).trans
    (mul_le_mul_of_nonneg_right hr z)
  apply max_le
  · exact add_nonneg (sum_nonneg fun _ _ => le_max_left _ _) (mul_nonneg ((q.nonneg _).trans hr) z)
  · linarith

theorem backwards (d : ℕ → ℝ) (n : ℕ) {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) (hlt : r < 1)
    (finish : d n ≤ 0) (step : ∀ i < n, d i ≤ e+r*d (i+1)) :
    d 0 ≤ e/(1-r) := by
  have all : ∀ i ≤ n, d i ≤ e/(1-r) := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact finish.trans (div_nonneg he (by linarith))
    | of_succ i hi ih =>
      apply (step i hi).trans
      apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hr)).trans
      have h : 0 < 1-r := by linarith
      exact le_of_eq (by field_simp; ring)
  exact all 0 (Nat.zero_le _)

theorem weightedComparison (μ : FiniteLaw H) (w : H → ℝ) (n : ℕ)
    (p q : ℕ → H → FiniteLaw (Option A)) (hit : ℕ → H → A → ℝ)
    (a b : ℕ → H → ℝ) (e r : ℝ) (he : 0 ≤ e) (hr : 0 ≤ r) (hlt : r < 1)
    (hw : ∀ h, 0 ≤ w h)
    (endEq : ∀ h, a n h = b n h)
    (step : ∀ i < n, ∀ h, 0 < w h →
      (a (i+1) h ∈ Set.Icc (0:ℝ) 1) ∧ (∀ x, hit i h x ∈ Set.Icc (0:ℝ) 1) ∧
      (q i h).weight none ≤ r ∧
      a i h = (p i h).expectation (continuation (a (i+1) h) (hit i h)) ∧
      b i h = (q i h).expectation (continuation (b (i+1) h) (hit i h)))
    (avg : ∀ i < n, μ.expectation (fun h => w h * excess (p i h) (q i h)) ≤ e) :
    μ.expectation (fun h => w h * a 0 h) ≤
      μ.expectation (fun h => w h * b 0 h) + e/(1-r) := by
  let d (i : ℕ) (h : H) := w h * max 0 (a i h-b i h)
  have chain (i : ℕ) (hi : i < n) :
      μ.expectation (d i) ≤ e+r*μ.expectation (d (i+1)) := by
    apply le_trans _ (add_le_add (avg i hi) le_rfl)
    rw [← expectation_smul, ← expectation_add]
    apply expectation_mono
    intro h
    unfold d
    rcases (hw h).eq_or_lt with hw0|hw0
    · simp [← hw0]
    obtain ⟨ha,hg,hq,hp,hb⟩ := step i hi h hw0
    rw [hp,hb]
    have z := mul_le_mul_of_nonneg_left (nextStep (p i h) _ _ (b (i+1) h) _ ha hg hq) (hw h)
    nlinarith
  have endBound : μ.expectation (d n) ≤ 0 := by
    simp [d,endEq,expectation]
  have v := backwards (fun i => μ.expectation (d i)) n he hr hlt endBound chain
  rw [add_comm, ← sub_le_iff_le_add, ← expectation_sub]
  apply le_trans _ v
  apply expectation_mono
  intro h
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hw h)

#print axioms weightedComparison

end AkitaReach
