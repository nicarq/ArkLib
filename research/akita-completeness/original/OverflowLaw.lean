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

private theorem recover_part (u : Tape) (p : Points) (x : Vector) (a : ℝ)
    (ha : a ≤ intensity u p x) (hb : a ≤ 9472) :
    a ≤ 1 + 9472 * price u p x := by
  by_cases h : intensity u p x ≤ 1
  · exact (ha.trans h).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (le_max_left _ _)))
  unfold price Retained.deficit
  rw [max_eq_left (by linarith : 1 - intensity u p x ≤ 0)]
  norm_num
  linarith only [hb]

private theorem commute {α β : Type} [Fintype α] [Fintype β] (g : α → β → ℝ) :
    (mean fun a => mean fun b => g a b) = mean fun b => mean fun a => g a b := by
  have he := mean_reindex (Equiv.prodComm β α) (fun z => g z.1 z.2)
  rw [mean_prod_left, mean_prod_left (α := β)] at he
  exact he

private theorem average_family {α β : Type} [Fintype α] [Fintype β]
    (unit : ℝ) (pos : 0 < unit) (cost : α → β → ℝ) (flag : α → ℝ)
    (freq : 520338 * unit ≤ mean flag)
    (h : ∀ a, (1:ℝ)/47360 * flag a ≤ mean (cost a)) :
    10 * unit < mean fun b => mean fun a => cost a b := by
  have bound := mean_mono h
  rw [mean_scale, commute cost] at bound
  linarith only [bound, freq, pos]

theorem uniform_obstruction {β : Type} [Fintype β] [Nonempty β] (t : β → Tape)
    (r : Query) (p : Points) (x : Vector) (unit : ℝ) (pos : 0 < unit)
    (family : Attempt 2 → Prop)
    (freq : 520338 * unit ≤ mean fun a => if family a then 1 else 0)
    (part : Vector → ℝ) (cap : ∀ y, part y ≤ 9472)
    (sub : ∀ u v y, part y ≤ intensity u v y)
    (moment : ∀ a : Attempt 2, family a → 6/5 ≤ mean fun b =>
      paid (fun m => part (next (t b) (level 2) (point r p 2) x m)) (trial x a)) :
    10 * unit < mean fun b => freshStep r 2 price (t b) p x := by
  let cost (a : Attempt 2) (b : β) :=
    paid (fun m => price (t b) p (next (t b) (level 2) (point r p 2) x m)) (trial x a)
  have h : ∀ a, (1:ℝ)/47360 * (if family a then 1 else 0) ≤ mean (cost a) := by
    intro a
    split
    next ha =>
      have pointwise : ∀ b, paid (fun m => part (next (t b) (level 2) (point r p 2) x m))
          (trial x a) ≤ 1 + 9472 * cost a b := by
        intro b
        unfold cost
        cases trial x a with
        | none => norm_num [paid]
        | some m => exact recover_part _ _ _ _ (sub _ _ _) (cap _)
      have he := (moment a ha).trans (mean_mono pointwise)
      rw [mean_add,mean_const,mean_scale] at he
      linarith only [he]
    rw [mul_zero, ← mean_const (α := β) 0]
    apply mean_mono
    intro b
    unfold cost
    cases trial x a with
    | none => exact le_rfl
    | some m => exact le_max_left _ _
  change 10 * unit < mean fun b => mean fun a => cost a b
  exact average_family unit pos cost
    (fun a => if family a then 1 else 0) freq h

variable {α β : Type} [Fintype α] [Fintype β]

def grouped (e : α × β ≃ Attempt 3) (x : Vector) : ℝ :=
  mean fun a => min 1 (mean fun b => count x (e (a,b)))

def groupedPrice (e : α × β ≃ Attempt 3) : OutputTest := fun _ _ x =>
  Retained.deficit 40 (1 - grouped e x)

theorem grouped_bounds [Nonempty α] [Nonempty β] (e : α × β ≃ Attempt 3)
    (u : Tape) (p : Points) (x : Vector) :
    1 - admission 3 x ≤ grouped e x ∧ grouped e x ≤ min 1 (intensity u p x) := by
  constructor
  · unfold admission
    conv_lhs => lhs; rw [← mean_const (α := Attempt 3) 1]
    rw [← mean_sub, mean_reindex e, mean_prod_left]
    apply mean_mono
    intro a
    apply le_min
    · refine le_trans ?_ (mean_const (α := β) 1).le
      apply mean_mono
      intro b
      split <;> norm_num
    exact mean_mono fun b => rejects x (e (a,b))
  apply le_min
  · exact (mean_mono fun a => min_le_left (1:ℝ)
      (mean fun b => count x (e (a,b)))).trans_eq (mean_const _)
  unfold intensity
  rw [mean_reindex e, mean_prod_left]
  exact mean_mono fun _ => min_le_right _ _

theorem grouped_price_bounds [Nonempty α] [Nonempty β] (e : α × β ≃ Attempt 3)
    (u : Tape) (p : Points) (x : Vector) :
    Retained.shortfall u p x ≤ groupedPrice e u p x ∧ groupedPrice e u p x ≤ price u p x := by
  obtain ⟨ha,hb⟩ := grouped_bounds e u p x
  obtain ⟨hc,hd⟩ := le_min_iff.mp hb
  have antitone : Antitone (Retained.deficit 40) := by
    intro y z hy
    exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left hy (by norm_num)) _)
  exact ⟨antitone (by linarith only [ha] : 1 - grouped e x ≤ admission 3 x),
    antitone (max_le (sub_nonneg.mpr hc) (sub_le_sub_left hd 1))⟩

private theorem fresh_mono {g j : OutputTest} (r : Query) (n : ℕ)
    (h : ∀ u p x, g u p x ≤ j u p x) (u : Tape) (p : Points) (x : Vector) :
    freshStep r n g u p x ≤ freshStep r n j u p x := by
  apply mean_mono
  intro a
  cases trial x a with
  | none => exact le_rfl
  | some m => exact h _ _ _

theorem third_of_grouped [Nonempty α] [Nonempty β] (e : α × β ≃ Attempt 3)
    (f : Coefficients) (r : Query)
    (h : firstThree f r (groupedPrice e) ≤ 2.5792 / 2^136) :
    firstThree f r Retained.shortfall ≤ 2.5792 / 2^136 := by
  refine le_trans ?_ h
  rw [fresh_integral, fresh_integral]
  exact mean_mono fun u => mean_mono fun p =>
    fresh_mono r 0 (fresh_mono r 1 (fresh_mono r 2
      (fun t v x => (grouped_price_bounds e t v x).1))) u p (native f)

private abbrev Half := Fin 6 → Fin (2 ^ bits 3)

private def halves : Half × Half ≃ Attempt 3 :=
  (Equiv.sumArrowEquivProdArrow (Fin 6) (Fin 6) (Fin (2 ^ bits 3))).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _))

def responsePrice : OutputTest := groupedPrice halves

open Retained in
theorem challenge_of_response
    (third : ∀ f r, firstThree f r responsePrice ≤ 2.5792 / 2^136)
    (later : ∀ f r, ∃ A, law (standard A) f r 4 (bill (standard A) 4) ≤ current 4 ∧
      law (standard A) f r 5 (failure 5) ≤ current 5 ∧
      law (standard A) f r 6 (failure 6) ≤ current 6) : Challenge := by
  apply challenge_of_estimates
  intro f r
  obtain ⟨A,h₄,h₅,h₆⟩ := later f r
  exact ⟨A,third_of_grouped halves f r (third f r),h₄,h₅,h₆⟩

end Overflow
end AkitaOriginal.Stock
