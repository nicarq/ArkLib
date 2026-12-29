import RetainedBudget

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock
namespace Overflow

def bad (z : Vector) : Finset ℕ :=
  (range (512 * 128)).filter fun i => ¬ (-528 ≤ z i ∧ z i ≤ 495)

def count (x : Vector) (a : Attempt 3) : ℝ :=
  match masks a with
  | none => 1
  | some m => ((bad (response three x m)).card : ℝ)

theorem sampled (a : Attempt 3) : ∃ m, masks a = some m := by
  simp [masks, level, three]
  exact le_rfl

def intensity : OutputTest := fun _ _ x => mean (count x)

def price : OutputTest := fun u p x =>
  Retained.deficit 40 (max 0 (1 - intensity u p x))

private theorem count_upper (x : Vector) (a : Attempt 3) :
    count x a ≤ 65536 := by
  obtain ⟨m, hm⟩ := sampled a
  rw [count,hm]
  have h : (bad (response three x m)).card ≤ 65536 := by
    unfold bad
    exact (card_filter_le _ _).trans (by rw [card_range])
  have hc := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_ofNat] at hc
  exact hc

private theorem rejects (x : Vector) (a : Attempt 3) :
    1 - (if trial x a = none then (0 : ℝ) else 1) ≤ count x a := by
  obtain ⟨m,hm⟩ := sampled a
  rw [count,hm]
  split
  next ht =>
    rw [trial,hm] at ht
    have hf : ¬ admits 3 (response three x m) := by
      intro h
      change (if admits 3 (response three x m) then some m else none) = none at ht
      simp [h] at ht
    change ¬ (∀ i ∈ range (512 * 128), -528 ≤ response three x m i ∧
      response three x m i ≤ 495) at hf
    push Not at hf
    obtain ⟨i,hi,hf⟩ := hf
    have hb : 0 < (bad (response three x m)).card :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, fun h => not_lt_of_ge h.2 (hf h.1)⟩⟩
    rw [sub_zero]
    have hc : (1 : ℝ) ≤ ((bad (response three x m)).card : ℝ) := by
      exact_mod_cast (show 1 ≤ (bad (response three x m)).card from hb)
    exact hc
  rw [sub_self]
  exact Nat.cast_nonneg _

theorem price_upper (u : Tape) (p : Points) (x : Vector) :
    Retained.shortfall u p x ≤ price u p x := by
  have hm := mean_mono (rejects x)
  rw [mean_sub,mean_const] at hm
  change 1 - admission 3 x ≤ intensity u p x at hm
  have h0 := (admission_bounds 3 x).1
  have h : max 0 (1 - intensity u p x) ≤ admission 3 x := by
    exact max_le h0 (by linarith only [hm])
  apply max_le_max le_rfl
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h (by norm_num)) _

private theorem recover (u : Tape) (p : Points) (x : Vector) :
    intensity u p x ≤ 39/40 + 65536 * price u p x := by
  have hu : intensity u p x ≤ 65536 :=
    (mean_mono (count_upper x)).trans_eq (mean_const _)
  unfold price Retained.deficit
  generalize intensity u p x = s at *
  rcases le_total s 1 with hs|hs
  · rw [max_eq_right (by linarith : 0 ≤ 1 - s)]
    have ha := le_max_right (0:ℝ) (1 - 40 * (1 - s))
    have hb := le_max_left (0:ℝ) (1 - 40 * (1 - s))
    linarith only [ha,hb]
  rw [max_eq_left (by linarith : 1 - s ≤ 0)]
  norm_num
  linarith only [hu]

private theorem fresh_recover (r : Query) (u : Tape) (p : Points) (x : Vector) :
    freshStep r 2 intensity u p x ≤ 39/40 + 65536 * freshStep r 2 price u p x := by
  let applyCost (g : OutputTest) (a : Attempt 2) :=
    paid (fun m => g u p (next u (level 2) (point r p 2) x m)) (trial x a)
  have h : ∀ a : Attempt 2, applyCost intensity a ≤
      39/40 + 65536 * applyCost price a := by
    intro a
    unfold applyCost
    cases trial x a with
    | none => norm_num [paid]
    | some m => exact recover u p _
  have e := mean_mono h
  rw [mean_add,mean_const,mean_scale] at e
  exact e

theorem obstruction {β : Type} [Fintype β] [Nonempty β] (t : β → Tape)
    (r : Query) (p : Points) (x : Vector)
    (h : 3/2 ≤ mean fun b => freshStep r 2 intensity (t b) p x) :
    ∃ b, 1/(2:ℝ)^17 < freshStep r 2 price (t b) p x := by
  by_contra! hn
  have e : ∀ b, freshStep r 2 intensity (t b) p x ≤ 39/40 + 65536 * (1/2^17) :=
    fun b => (fresh_recover r _ p x).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hn b) (by norm_num)) _)
  have f := h.trans ((mean_mono e).trans_eq (mean_const _))
  norm_num at f

end Overflow
end AkitaOriginal.Stock
