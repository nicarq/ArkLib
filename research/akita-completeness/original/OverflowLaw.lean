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

private theorem of_family {β : Type} [Fintype β] [Nonempty β] (t : β → Tape)
    (r : Query) (p : Points) (x : Vector) (unit : ℝ) (pos : 0 < unit)
    (family : Attempt 2 → Prop) [DecidablePred family]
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

private theorem row_mass {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] [DecidableEq α] (i : ι) (s : Finset α) :
    (mean fun a : ι → α => if a i ∈ s then (1:ℝ) else 0) =
      s.card * (Fintype.card α : ℝ)⁻¹ := by
  have h := EarlyRows.uE_eval i (fun x => if x ∈ s then (1:ℝ) else 0)
  rw [mean, ← mul_sum, ← div_eq_inv_mul, ← EarlyRows.uE, h, EarlyRows.uE]
  rw [← sum_filter, show univ.filter (fun x => x ∈ s) = s by ext; simp]
  simp [div_eq_mul_inv]

def selected (J : Finset ℕ) (x : Vector) : ℝ :=
  mean fun a : Attempt 3 =>
    match masks a with
    | none => 0
    | some m => ((J ∩ bad (response three x m)).card : ℝ)

private theorem selected_cap (J : Finset ℕ) (x : Vector) :
    selected J x ≤ J.card := by
  refine le_trans ?_ (mean_const (α := Attempt 3) (J.card : ℝ)).le
  apply mean_mono
  intro a
  obtain ⟨m,h⟩ := sampled a
  rw [h]
  exact Nat.cast_le.mpr (card_le_card inter_subset_left)

private theorem selected_le (J : Finset ℕ) (u : Tape) (p : Points) (x : Vector) :
    selected J x ≤ intensity u p x := by
  apply mean_mono
  intro a
  obtain ⟨m,h⟩ := sampled a
  rw [count,h]
  exact Nat.cast_le.mpr (card_le_card inter_subset_right)

theorem uniform_obstruction {β : Type} [Fintype β] [Nonempty β] (t : β → Tape)
    (r : Query) (p : Points) (x : Vector)
    (s : Finset (Fin (2 ^ bits 2))) (size : s.card = 520338)
    (J : Finset ℕ) (width : J.card = 9472)
    (moment : ∀ a : Attempt 2, a ⟨25,by decide⟩ ∈ s → 6/5 ≤ mean fun b =>
      paid (fun m => selected J (next (t b) (level 2) (point r p 2) x m)) (trial x a)) :
    5 / (2:ℝ)^128 < mean fun b => freshStep r 2 price (t b) p x := by
  let unit := (Fintype.card (Fin (2 ^ bits 2)) : ℝ)⁻¹
  have pos : 0 < unit := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have freq := row_mass (⟨25,by decide⟩ : Fin (drawCount 2)) s
  rw [size, Nat.cast_ofNat] at freq
  have eq : 5 / (2:ℝ)^128 = 10 * unit := by norm_num [unit, bits]
  rw [eq]
  have cap : ∀ y, selected J y ≤ 9472 := by
    intro y
    simpa only [width, Nat.cast_ofNat] using selected_cap J y
  exact of_family t r p x unit pos (fun a => a ⟨25,by decide⟩ ∈ s)
    freq.ge (selected J) cap (selected_le J) moment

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

variable {γ : Type} [Fintype γ] [Nonempty γ]

def predictedPrice (e : α × β ≃ Attempt 3) (clip : Vector → α → γ → Prop) :
    OutputTest := fun _ _ x =>
  let upper := mean fun a => mean fun c => mean fun b =>
    if clip x a c then (1:ℝ) else count x (e (a,b))
  Retained.deficit 40 (1 - min 1 upper)

theorem grouped_le_predicted [Nonempty α] [Nonempty β] (e : α × β ≃ Attempt 3)
    (clip : Vector → α → γ → Prop) (u : Tape) (p : Points) (x : Vector) :
    groupedPrice e u p x ≤ predictedPrice e clip u p x := by
  apply max_le_max le_rfl
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sub_le_sub_left
  refine le_min ((grouped_bounds e u p x).2.trans (min_le_left _ _)) ?_
  apply mean_mono
  intro a
  conv_lhs => rw [← mean_const (α := γ) (min _ _)]
  apply mean_mono
  intro c
  by_cases h : clip x a c
  · simp only [h, ↓reduceIte, mean_const]
    exact min_le_left _ _
  simp only [h, ↓reduceIte]
  exact min_le_right _ _

theorem firstThree_predicted [Nonempty α] [Nonempty β] (e : α × β ≃ Attempt 3)
    (clip : Vector → α → γ → Prop) (f : Coefficients) (r : Query) :
    firstThree f r (groupedPrice e) ≤ firstThree f r (predictedPrice e clip) := by
  rw [fresh_integral, fresh_integral]
  exact mean_mono fun u => mean_mono fun p =>
    fresh_mono r 0 (fresh_mono r 1 (fresh_mono r 2
      (grouped_le_predicted e clip))) u p (native f)

private abbrev Half := Fin 6 → Fin (2 ^ bits 3)

private def halves : Half × Half ≃ Attempt 3 :=
  (Equiv.sumArrowEquivProdArrow (Fin 6) (Fin 6) (Fin (2 ^ bits 3))).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _))

def responsePrice : OutputTest := groupedPrice halves

private def joint (x : Vector) (t : Attempt 3) (i : ℕ) : ℝ :=
  match masks t with
  | none => 0
  | some m => if i ∈ bad (response three x m) then 1 else 0

private theorem sum_joint (x : Vector) (t : Attempt 3) :
    ∑ i ∈ range (512 * 128), joint x t i = count x t := by
  obtain ⟨m, h⟩ := sampled t
  simp only [joint, count, h]
  rw [← sum_filter]
  have e : (range (512 * 128)).filter (· ∈ bad (response three x m)) =
      bad (response three x m) := by
    ext i
    simp [bad]
  rw [e, sum_const, nsmul_eq_mul, mul_one]

private theorem sum_mean {ι : Type} (s : Finset ι) (v : ι → α → ℝ) :
    (∑ i ∈ s, mean (v i)) = mean fun a => ∑ i ∈ s, v i a := by
  simp only [mean, mul_sum]
  rw [sum_comm]

private def charge (e : α × β ≃ Attempt 3) (A : α → Prop) (x : Vector) : ℝ :=
  ∑ i ∈ range (512 * 128), mean fun a => mean fun b =>
    if A a then joint x (e (a,b)) i else 0

private def saving (e : α × β ≃ Attempt 3) (A : α → Prop) (x : Vector) : ℝ :=
  (mean fun a => if A a then 1 else 0) - charge e A x

private def conditional (e : α × β ≃ Attempt 3) (x : Vector) (a : α) : ℝ :=
  mean fun b => count x (e (a,b))

private theorem saving_eq (e : α × β ≃ Attempt 3) (A : α → Prop) (x : Vector) :
    saving e A x = mean fun a => if A a then 1 - conditional e x a else 0 := by
  unfold saving charge
  rw [sum_mean, ← mean_sub]
  apply congrArg mean
  funext a
  rw [sum_mean]
  by_cases h : A a
  · simp only [h, ↓reduceIte, sum_joint, conditional]
  simp [h, mean]

private theorem saving_le [Nonempty α] (e : α × β ≃ Attempt 3) (A : α → Prop) (x : Vector) :
    saving e A x ≤ 1 - grouped e x := by
  rw [saving_eq, grouped]
  conv_rhs => lhs; rw [← mean_const (α := α) 1]
  rw [← mean_sub]
  apply mean_mono
  intro a
  change (if A a then 1 - conditional e x a else 0) ≤ 1 - min 1 (conditional e x a)
  split
  · exact sub_le_sub_left (min_le_right _ _) _
  exact sub_nonneg.mpr (min_le_left _ _)

private theorem optimal_saving [Nonempty α] (e : α × β ≃ Attempt 3) (x : Vector) :
    saving e (fun a => conditional e x a ≤ 1) x = 1 - grouped e x := by
  rw [saving_eq, grouped]
  conv_rhs => lhs; rw [← mean_const (α := α) 1]
  rw [← mean_sub]
  apply congrArg mean
  funext a
  change (if conditional e x a ≤ 1 then 1 - conditional e x a else 0) =
    1 - min 1 (conditional e x a)
  split
  next h => rw [min_eq_right h]
  next h => rw [min_eq_left (le_of_not_ge h), sub_self]

private theorem zero_of_saving [Nonempty α] (e : α × β ≃ Attempt 3) (A : α → Prop)
    (u : Tape) (p : Points) (x : Vector) (h : 1/40 ≤ saving e A x) :
    groupedPrice e u p x = 0 := by
  have hi := h.trans (saving_le e A x)
  unfold groupedPrice Retained.deficit
  exact max_eq_left (by linarith only [hi])

private def gatePrice (A : Vector → Half → Prop) : OutputTest := fun _ _ x =>
  Retained.deficit 40 (max 0 (saving halves (A x) x))

private theorem firstThree_mono {g j : OutputTest} (f : Coefficients) (r : Query)
    (h : ∀ u p x, g u p x ≤ j u p x) : firstThree f r g ≤ firstThree f r j := by
  rw [fresh_integral, fresh_integral]
  exact mean_mono fun u => mean_mono fun p =>
    fresh_mono r 0 (fresh_mono r 1 (fresh_mono r 2 h)) u p (native f)

private theorem response_iff_gate (f : Coefficients) (r : Query) :
    firstThree f r responsePrice ≤ 2.5792 / 2^136 ↔
    ∃ A, firstThree f r (gatePrice A) ≤ 2.5792 / 2^136 := by
  have nonneg (u : Tape) (p : Points) (x : Vector) : 0 ≤ 1 - grouped halves x :=
    sub_nonneg.mpr ((grouped_bounds halves u p x).2.trans (min_le_left _ _))
  constructor
  · intro h
    refine ⟨fun x a => conditional halves x a ≤ 1, le_trans (firstThree_mono f r ?_) h⟩
    intro u p x
    unfold gatePrice responsePrice groupedPrice
    rw [optimal_saving, max_eq_right (nonneg u p x)]
  rintro ⟨A,h⟩
  refine le_trans (firstThree_mono f r ?_) h
  intro u p x
  apply max_le_max le_rfl
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (max_le (nonneg u p x) (saving_le halves (A x) x)) (by norm_num)) _

private def forced (x : Vector) : Prop := ∀ a, 1 ≤ conditional halves x a

private theorem response_forced (u : Tape) (p : Points) (x : Vector) (h : forced x) :
    responsePrice u p x = 1 := by
  have e : grouped halves x = 1 := by
    refine Eq.trans ?_ (mean_const (α := Half) 1)
    exact congrArg mean (funext fun a => min_eq_left (h a))
  unfold responsePrice groupedPrice Retained.deficit
  rw [e]
  norm_num

private theorem forced_mass (f : Coefficients) (r : Query)
    (h : firstThree f r responsePrice ≤ 2.5792 / 2^136) :
    firstThree f r (fun _ _ x => if forced x then 1 else 0) ≤ 2.5792 / 2^136 := by
  refine le_trans (firstThree_mono f r ?_) h
  intro u p x
  split
  next hx => exact (response_forced u p x hx).ge
  exact le_max_left _ _

private theorem forced_prefix (r : Query) (u : Tape) (p : Points) (x : Vector)
    (h : ∀ (t : Attempt 2) (m : Mask), trial x t = some m →
      forced (next u (level 2) (point r p 2) x m)) :
    freshStep r 2 responsePrice u p x = admission 2 x := by
  apply congrArg mean
  funext t
  cases ht : trial x t with
  | none => simp [paid]
  | some m => simpa only [paid, reduceCtorEq, ↓reduceIte] using response_forced u p _ (h t m ht)

private abbrev History := Tape × Points × Attempt 0 × Attempt 1 × Attempt 2

private def outcome (f : Coefficients) (r : Query) (d : History) : Option Vector := do
  let m ← trial (native f) d.2.2.1
  let x := next d.1 (level 0) (point r d.2.1 0) (native f) m
  let n ← trial x d.2.2.2.1
  let y := next d.1 (level 1) (point r d.2.1 1) x n
  let t ← trial y d.2.2.2.2
  some (next d.1 (level 2) (point r d.2.1 2) y t)

private theorem response_mean (f : Coefficients) (r : Query) :
    firstThree f r responsePrice =
      mean fun d : History => paid (responsePrice d.1 d.2.1) (outcome f r d) := by
  rw [fresh_integral]
  simp only [History, mean_prod_left]
  refine congrArg (@mean Tape _) (funext fun u => ?_)
  refine congrArg (@mean Points _) (funext fun p => ?_)
  unfold freshStep
  refine congrArg (@mean (Attempt 0) _) (funext fun a => ?_)
  simp only [outcome, Option.bind_eq_bind]
  cases trial (native f) a with
  | none => simp [paid, mean_const]
  | some m =>
    simp only [paid, Option.bind_some]
    refine congrArg (@mean (Attempt 1) _) (funext fun b => ?_)
    cases trial (next u (level 0) (point r p 0) (native f) m) b with
    | none => simp [mean_const]
    | some n =>
      simp only [Option.bind_some]
      refine congrArg (@mean (Attempt 2) _) (funext fun c => ?_)
      cases trial (next u (level 1) (point r p 1)
        (next u (level 0) (point r p 0) (native f) m) n) c <;> rfl

private def baseline (x : Vector) : ℝ :=
  mean (count (fun i => if i < 6 * 512 * 128 then 0 else x i))

private def missCap (c : ℝ) (x : Vector) : ℝ := if c < baseline x then 1 else 0

private def shiftPrice (c : ℝ) (A : Half → Prop) (x : Vector) : ℝ :=
  let g := mean fun a => if A a then (1:ℝ) else 0
  let increase := charge halves A x - g * baseline x
  Retained.deficit 40 (max 0 (g * (1 - c) - increase))

private theorem shift_saving {g b c s cost : ℝ} (hg : 0 ≤ g) (hs : 0 ≤ s) (h : g - cost ≤ s) :
    Retained.deficit 40 s ≤ (if c < b then 1 else 0) +
      Retained.deficit 40 (max 0 (g * (1 - c) - (cost - g * b))) := by
  split
  · have bound : Retained.deficit 40 s ≤ 1 :=
      max_le (by norm_num) (sub_le_self _ (mul_nonneg (by norm_num) hs))
    exact bound.trans (le_add_of_nonneg_right (le_max_left _ _))
  next hc =>
    rw [zero_add]
    apply max_le_max le_rfl
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply max_le hs
    linarith only [h, mul_le_mul_of_nonneg_left (le_of_not_gt hc) hg]

private theorem gate_nonneg [Nonempty α] (A : α → Prop) :
    0 ≤ mean fun a => if A a then (1:ℝ) else 0 := by
  refine le_trans (mean_const (α := α) 0).ge (mean_mono ?_)
  intro a
  split <;> norm_num

private theorem response_le_shift (u : Tape) (p : Points) (c : ℝ) (A : Half → Prop) (x : Vector) :
    responsePrice u p x ≤ missCap c x + shiftPrice c A x := by
  exact shift_saving (gate_nonneg A)
    (sub_nonneg.mpr ((grouped_bounds halves u p x).2.trans (min_le_left _ _)))
    (saving_le halves A x)

private theorem response_of_shift (f : Coefficients) (r : Query)
    (c : History → ℝ) (A : History → Half → Prop)
    (exception : (mean fun d => paid (missCap (c d)) (outcome f r d)) ≤ 1 / 2^140)
    (shift : (mean fun d => paid (shiftPrice (c d) (A d)) (outcome f r d)) ≤
      2.5167 / 2^136) :
    firstThree f r responsePrice ≤ 2.5792 / 2^136 := by
  rw [response_mean]
  have h : ∀ d : History, paid (responsePrice d.1 d.2.1) (outcome f r d) ≤
      paid (missCap (c d)) (outcome f r d) +
        paid (shiftPrice (c d) (A d)) (outcome f r d) := by
    intro d
    cases outcome f r d with
    | none => simp [paid]
    | some x => exact response_le_shift _ _ _ _ _
  refine le_trans (mean_mono h) ?_
  rw [mean_add]
  exact (add_le_add exception shift).trans (by norm_num)

private theorem saving_moment (x : Vector) (L : Half → ℝ) (t q : ℝ)
    (pos : 0 < t) (minor : ∀ a, L a ≤ conditional halves x a)
    (bound : (mean fun a => (1 - L a + t)^2) ≤ 4 * t * q) :
    1 - grouped halves x ≤ q := by
  apply le_of_mul_le_mul_left _ (show 0 < 4 * t by positivity)
  refine le_trans ?_ bound
  rw [grouped]
  conv_lhs => rhs; lhs; rw [← mean_const (α := Half) 1]
  rw [← mean_sub, ← mean_scale]
  apply mean_mono
  intro a
  change 4 * t * (1 - min 1 (conditional halves x a)) ≤ (1 - L a + t)^2
  rcases le_total 1 (conditional halves x a) with h | h
  · rw [min_eq_left h, sub_self, mul_zero]
    exact sq_nonneg _
  rw [min_eq_right h]
  have e := mul_le_mul_of_nonneg_left (sub_le_sub_left (minor a) (1:ℝ))
    (show 0 ≤ 4 * t by positivity)
  exact e.trans (by nlinarith only [sq_nonneg (1 - L a - t)])

private theorem moment_cost (u : Tape) (p : Points) (x : Vector) (L : Half → ℝ)
    (t q c : ℝ) (A : Half → Prop) (pos : 0 < t)
    (minor : ∀ a, L a ≤ conditional halves x a)
    (bound : (mean fun a => (1 - L a + t)^2) ≤ 4 * t * q) :
    1 - 40 * q ≤ missCap c x + shiftPrice c A x := by
  refine le_trans ?_ (response_le_shift u p c A x)
  exact le_trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (saving_moment x L t q pos minor bound) (by norm_num)) 1)
    (le_max_right _ _)

private def exactShift (x : Vector) :=
  shiftPrice (baseline x) (fun a => conditional halves x a ≤ 1) x

private theorem exact_shift_eq (u : Tape) (p : Points) (x : Vector) :
    exactShift x = responsePrice u p x := by
  let A := fun a => conditional halves x a ≤ 1
  have e : saving halves A x = 1 - grouped halves x := optimal_saving halves x
  unfold saving at e
  have h := (grouped_bounds halves u p x).2.trans (min_le_left _ _)
  unfold exactShift shiftPrice
  dsimp only
  unfold responsePrice groupedPrice
  apply congrArg (Retained.deficit 40)
  have eq : ∀ g b c : ℝ, g * (1 - c) - (b - g * c) = g - b := by
    intros
    ring
  rw [eq, e, max_eq_right (sub_nonneg.mpr h)]

private def excessBill {ι : Type} [Fintype ι]
    (w : Half → ℝ) (m : ι → Half → ℝ) (t : ι → ℝ) :=
  min 1 (max 0 (1 - 40 * (mean w - ∑ i, t i)) +
    40 * ∑ i, max 0 ((mean fun a => w a * m i a) - t i))

private theorem shift_excess {ι : Type} [Fintype ι] (x : Vector)
    (w : Half → ℝ) (m : ι → Half → ℝ) (t : ι → ℝ)
    (hw : ∀ a, 0 ≤ w a ∧ w a ≤ 1)
    (hm : ∀ a, conditional halves x a ≤ ∑ i, m i a) :
    exactShift x ≤ excessBill w m t := by
  have hs : (mean w - ∑ i, mean fun a => w a * m i a) ≤ 1 - grouped halves x := by
    rw [sum_mean univ (fun i a => w a * m i a), ← mean_sub, grouped]
    conv_rhs => lhs; rw [← mean_const (α := Half) 1]
    rw [← mean_sub]
    apply mean_mono
    intro a
    change w a - ∑ i, w a * m i a ≤ 1 - min 1 (conditional halves x a)
    rw [← mul_sum]
    have h := mul_le_mul_of_nonneg_left (hm a) (hw a).1
    rcases le_total 1 (conditional halves x a) with l | l
    · rw [min_eq_left l]
      nlinarith only [h, mul_le_mul_of_nonneg_left l (hw a).1]
    rw [min_eq_right l]
    nlinarith only [h, mul_le_mul_of_nonneg_right (hw a).2 (sub_nonneg.mpr l)]
  have hv : ∑ i, mean (fun a => w a * m i a) - ∑ i, t i ≤
      ∑ i, max 0 ((mean fun a => w a * m i a) - t i) := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_max_right _ _
  have hn : 0 ≤ ∑ i, max 0 ((mean fun a => w a * m i a) - t i) :=
    sum_nonneg fun _ _ => le_max_left _ _
  rw [exact_shift_eq zeroCoins.1 zeroCoins.2.1]
  have hq := (grouped_bounds halves zeroCoins.1 zeroCoins.2.1 x).2.trans (min_le_left _ _)
  unfold responsePrice groupedPrice Retained.deficit excessBill
  apply le_min
  · exact max_le (by norm_num) (by linarith only [hq])
  apply max_le
  · exact add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) hn)
  linarith only [hs, hv, le_max_right (0:ℝ) (1 - 40 * (mean w - ∑ i, t i))]

private theorem equation_one_of_excess {ι : Type} [Fintype ι]
    (f : Coefficients) (r : Query)
    (w : History → Half → ℝ) (m : History → ι → Half → ℝ) (t : History → ι → ℝ)
    (hw : ∀ d a, 0 ≤ w d a ∧ w d a ≤ 1)
    (hm : ∀ d x, outcome f r d = some x → ∀ a, conditional halves x a ≤ ∑ i, m d i a)
    (budget : (mean fun d => paid (fun _ => excessBill (w d) (m d) (t d))
      (outcome f r d)) ≤ 2.5167 / 2^136) :
    (mean fun d => paid exactShift (outcome f r d)) ≤ 2.5167 / 2^136 := by
  refine le_trans (mean_mono ?_) budget
  intro d
  cases h : outcome f r d with
  | none => simp only [paid, le_refl]
  | some x => exact shift_excess x _ _ _ (hw d) (hm d x h)

private def gain (x : Vector) (a : Half) := 1 - conditional halves x a

private def classGain {ι : Type} (tag : Half → ι) (x : Vector) (i : ι) :=
  mean fun a => if tag a = i then gain x a else 0

private def bestGain {ι : Type} [Fintype ι] (v : ι → ℝ) :=
  ∑ i, max 0 (v i)

private theorem best_gain {ι : Type} [Fintype ι] (v w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    (∑ i, w i * v i) ≤ bestGain v := by
  refine sum_le_sum fun i _ => ?_
  rcases le_total (v i) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (hw i).1 h).trans (le_max_left _ _)
  exact (mul_le_of_le_one_left h (hw i).2).trans (le_max_right _ _)

private theorem best_attained {ι : Type} [Fintype ι] (v : ι → ℝ) :
    (∑ i, (if 0 ≤ v i then (1:ℝ) else 0) * v i) = bestGain v := by
  refine sum_congr rfl fun i _ => ?_
  split
  next h => rw [one_mul, max_eq_right h]
  next h => rw [zero_mul, max_eq_left (le_of_not_ge h)]

private theorem class_sum {ι : Type} [Fintype ι] (tag : Half → ι)
    (w : ι → ℝ) (x : Vector) :
    (∑ i, w i * classGain tag x i) = mean fun a => w (tag a) * gain x a := by
  unfold classGain
  simp only [← mean_scale]
  rw [sum_mean]
  apply congrArg mean
  funext a
  simp [mul_ite]

private theorem gain_split {ι : Type} [Fintype ι] (tag : Half → ι) (x : Vector) :
    1 - grouped halves x = bestGain (classGain tag x) +
      ∑ i, min (mean fun a => if tag a = i then max 0 (gain x a) else 0)
        (mean fun a => if tag a = i then max 0 (-gain x a) else 0) := by
  let p := fun i a => if tag a = i then max 0 (gain x a) else 0
  let n := fun i a => if tag a = i then max 0 (-gain x a) else 0
  have h : ∀ i, classGain tag x i = mean (p i) - mean (n i) := by
    intro i
    rw [← mean_sub]
    apply congrArg mean
    funext a
    simp only [p,n]
    split
    · rcases le_total 0 (gain x a) with l | l
      · rw [max_eq_right l, max_eq_left (neg_nonpos.mpr l), sub_zero]
      rw [max_eq_left l, max_eq_right (neg_nonneg.mpr l), zero_sub, neg_neg]
    simp
  have e : 1 - grouped halves x = ∑ i, mean (p i) := by
    rw [sum_mean, grouped]
    conv_lhs => lhs; rw [← mean_const (α := Half) 1]
    rw [← mean_sub]
    apply congrArg mean
    funext a
    simp only [p, sum_ite_eq, mem_univ, ↓reduceIte]
    change 1 - min 1 (conditional halves x a) = max 0 (1 - conditional halves x a)
    rcases le_total 1 (conditional halves x a) with l | l
    · rw [min_eq_left l, max_eq_left (sub_nonpos.mpr l), sub_self]
    rw [min_eq_right l, max_eq_right (sub_nonneg.mpr l)]
  rw [e, bestGain, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change mean (p i) = max 0 (classGain tag x i) + min (mean (p i)) (mean (n i))
  rw [h]
  rcases le_total (mean (p i)) (mean (n i)) with l | l
  · rw [min_eq_left l, max_eq_left (sub_nonpos.mpr l), zero_add]
  rw [min_eq_right l, max_eq_right (sub_nonneg.mpr l), sub_add_cancel]

private def weightedPrice {ι : Type} [Fintype ι] (tag : Half → ι)
    (w : ι → ℝ) (x : Vector) :=
  Retained.deficit 40 (max 0 (∑ i, w i * classGain tag x i))

private theorem early_obstruction {ι : Type} [Fintype ι] (tag : Half → ι)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (X : α → Vector) [Nonempty α]
    (h : bestGain (fun i => mean fun u => classGain tag (X u) i) ≤ 0.024) :
    1 / 2^26 ≤ mean fun u => weightedPrice tag w (X u) := by
  let v := fun u => ∑ i, w i * classGain tag (X u) i
  have hv : mean v ≤ 0.024 := by
    refine le_trans ?_ ((best_gain _ w hw).trans h)
    simp only [← mean_scale]
    rw [sum_mean]
  have cheap : ∀ u, (1:ℝ)/40 ≤ v u + 65536 * weightedPrice tag w (X u) := by
    intro u
    have lower : -65535 ≤ v u := by
      unfold v
      rw [class_sum, ← mean_const (α := Half) (-65535)]
      apply mean_mono
      intro a
      have he : conditional halves (X u) a ≤ 65536 :=
        (mean_mono fun b => count_upper (X u) (halves (a,b))).trans_eq (mean_const _)
      have hg : -65535 ≤ gain (X u) a := by unfold gain; linarith only [he]
      nlinarith only [(hw (tag a)).2, mul_le_mul_of_nonneg_left hg (hw (tag a)).1]
    change 1 / 40 ≤ v u + 65536 * max 0 (1 - 40 * max 0 (v u))
    rcases le_total (v u) 0 with l | l
    · rw [max_eq_left l]
      norm_num
      linarith only [lower]
    rw [max_eq_right l]
    linarith only [le_max_left (0:ℝ) (1 - 40 * v u), le_max_right (0:ℝ) (1 - 40 * v u)]
  have total := mean_mono cheap
  rw [mean_const, mean_add, mean_scale] at total
  linarith only [total, hv]

private theorem equation_two_of_classes {ι : Type} [Fintype ι] (f : Coefficients)
    (r : Query) (covered : History → Prop) (tag : History → Half → ι)
    (budget : (mean fun d => if covered d then 0 else
      paid (fun x => Retained.deficit 40 (bestGain (classGain (tag d) x)))
        (outcome f r d)) ≤ 2.4542 / 2^136) :
    (mean fun d => if covered d then 0 else paid exactShift (outcome f r d)) ≤
      2.4542 / 2^136 := by
  refine le_trans (mean_mono ?_) budget
  intro d
  by_cases h : covered d
  · simp only [h, ↓reduceIte, le_refl]
  simp only [h, ↓reduceIte]
  cases outcome f r d with
  | none => simp only [paid, le_refl]
  | some x =>
    simp only [paid, exact_shift_eq d.1 d.2.1, responsePrice, groupedPrice]
    unfold Retained.deficit
    apply max_le_max le_rfl
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [gain_split (tag d) x]
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro i _
    apply le_min
    · refine le_trans (mean_const (α := Half) 0).ge (mean_mono ?_)
      intro a
      split
      · exact le_max_left _ _
      exact le_rfl
    refine le_trans (mean_const (α := Half) 0).ge (mean_mono ?_)
    intro a
    split
    · exact le_max_left _ _
    exact le_rfl

private def active (f : Coefficients) (r : Query) (covered : History → Prop)
    (B : History → Prop) (d : History) :=
  if covered d ∨ ¬ B d then none else outcome f r d

private def mass (f : Coefficients) (r : Query) (covered B : History → Prop) :=
  mean fun d => paid (fun _ => 1) (active f r covered B d)

private def eventGain {ι : Type} (f : Coefficients) (r : Query)
    (covered B : History → Prop) (tag : History → Half → ι) (i : ι) :=
  mean fun d => paid (fun x => classGain (tag d) x i) (active f r covered B d)

private def eventBill (x : Vector) := 1 - 40 * (1 - grouped halves x)

private theorem event_optimum {ι : Type} [Fintype ι] (f : Coefficients) (r : Query)
    (covered B : History → Prop) (tag : History → Half → ι)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    (mean fun d => paid eventBill (active f r covered B d)) ≤
      mass f r covered B - 40 * ∑ i, w i * eventGain f r covered B tag i := by
  unfold eventGain mass
  simp only [← mean_scale]
  rw [sum_mean, ← mean_scale, ← mean_sub]
  apply mean_mono
  intro d
  cases active f r covered B d with
  | none => simp [paid]
  | some x =>
    simp only [paid, eventBill]
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [class_sum, ← optimal_saving halves x, saving_eq]
    apply mean_mono
    intro a
    unfold gain
    split
    next h => exact mul_le_of_le_one_left (sub_nonneg.mpr h) (hw _).2
    next h =>
      exact mul_nonpos_of_nonneg_of_nonpos (hw _).1 (sub_nonpos.mpr (le_of_not_ge h))

private theorem event_exact (f : Coefficients) (r : Query)
    (covered B : History → Prop) :
    ∃ tag : History → Half → Bool,
      mass f r covered B - 40 * bestGain (eventGain f r covered B tag) =
      mean fun d => paid eventBill (active f r covered B d) := by
  let tag := fun d a => match active f r covered B d with
    | none => false
    | some x => decide (conditional halves x a ≤ 1)
  refine ⟨tag, ?_⟩
  apply le_antisymm
  · have h : eventGain f r covered B tag true ≤ bestGain (eventGain f r covered B tag) :=
      (le_max_right _ _).trans (single_le_sum (f := fun i =>
        max 0 (eventGain f r covered B tag i)) (fun _ _ => le_max_left _ _) (mem_univ true))
    refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 40)) _) ?_
    unfold mass eventGain
    rw [← mean_scale, ← mean_sub]
    apply mean_mono
    intro d
    simp only [tag]
    cases active f r covered B d with
    | none => simp [paid]
    | some x =>
      simp only [paid, classGain, decide_eq_true_eq, eventBill, gain]
      rw [← optimal_saving halves x, saving_eq]
  rw [← best_attained]
  apply event_optimum
  intro i
  split <;> norm_num

private theorem small_events {ι : Type} [Nonempty ι] (m ε : ℝ) (y : ι → Bool → ℝ)
    (h : ε < m → ∃ i, m - 40 * bestGain (y i) ≤ ε) :
    ∃ i, m - 40 * bestGain (y i) ≤ ε := by
  rcases lt_or_ge ε m with l | l
  · exact h l
  refine ⟨Classical.arbitrary ι, le_trans (sub_le_self _ ?_) l⟩
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => le_max_left _ _)

private theorem event_limit (f : Coefficients) (r : Query)
    (covered B : History → Prop) (ε : ℝ)
    (h : ε < mass f r covered B → ∃ tag : History → Half → Bool,
      mass f r covered B - 40 * bestGain (eventGain f r covered B tag) ≤ ε) :
    (mean fun d => paid eventBill (active f r covered B d)) ≤ ε := by
  obtain ⟨tag, htag⟩ := small_events (mass f r covered B) ε (eventGain f r covered B) h
  rw [← best_attained] at htag
  refine le_trans (event_optimum f r covered B tag _ ?_) htag
  intro i
  split <;> norm_num

private theorem event_bound (f : Coefficients) (r : Query)
    (covered B : History → Prop) (d : History) :
    paid eventBill (active f r covered B d) ≤
      (if covered d then 0 else paid exactShift (outcome f r d)) := by
  have eq (x : Vector) : exactShift x = max 0 (eventBill x) :=
    exact_shift_eq zeroCoins.1 zeroCoins.2.1 x
  cases ho : outcome f r d with
  | none => simp [active, ho, paid]
  | some x =>
    by_cases c : covered d
    · simp [active, c, paid]
    by_cases b : B d
    · simp only [active, c, b, ho, paid, eq, not_true, or_self, ↓reduceIte]
      exact le_max_right _ _
    simp [active, c, b, paid, eq]

private theorem event_max (f : Coefficients) (r : Query)
    (covered : History → Prop) (d : History) :
    (if covered d then 0 else paid exactShift (outcome f r d)) =
      paid eventBill (active f r covered (fun t => 0 < paid eventBill (outcome f r t)) d) := by
  have eq (x : Vector) : exactShift x = max 0 (eventBill x) :=
    exact_shift_eq zeroCoins.1 zeroCoins.2.1 x
  by_cases c : covered d
  · simp [active, c, paid]
  cases ho : outcome f r d with
  | none => simp [active, c, ho, paid]
  | some x =>
    have select (v : ℝ) : max 0 v = if 0 < v then v else 0 := by
      split
      next h => exact max_eq_right h.le
      next h => exact max_eq_left (le_of_not_gt h)
    simp only [active, c, ho, paid, eq, false_or, ↓reduceIte, select]
    split <;> simp_all only

private theorem equation_two_iff_events (f : Coefficients) (r : Query)
    (covered : History → Prop) (ε : ℝ) :
    ((mean fun d => if covered d then 0 else paid exactShift (outcome f r d)) ≤ ε) ↔
    ∀ B : History → Prop, ε < mass f r covered B →
      ∃ tag : History → Half → Bool,
        mass f r covered B - 40 * bestGain (eventGain f r covered B tag) ≤ ε := by
  constructor
  · intro h B _
    obtain ⟨tag, he⟩ := event_exact f r covered B
    exact ⟨tag, he.le.trans ((mean_mono (event_bound f r covered B)).trans h)⟩
  intro h
  rw [funext (event_max f r covered)]
  apply event_limit
  apply h

private theorem equation_two_of_fractional {ι : Type} [Fintype ι]
    (f : Coefficients) (r : Query) (covered : History → Prop)
    (test : ∀ B : History → Prop, ∃ (tag : History → Half → ι) (w : ι → ℝ),
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      mass f r covered B - 40 * ∑ i, w i * eventGain f r covered B tag i ≤
        2.4542 / 2^136) :
    (mean fun d => if covered d then 0 else paid exactShift (outcome f r d)) ≤
      2.4542 / 2^136 := by
  let B := fun d => 0 < paid eventBill (outcome f r d)
  obtain ⟨tag, w, hw, h⟩ := test B
  rw [funext (event_max f r covered)]
  exact (event_optimum f r covered B tag w hw).trans h

private def selectedCount (x : Vector) (w : Half → ℝ) (i : ℕ) (b : Half) :=
  mean fun a => w a * joint x (halves (a,b)) i

private theorem selected_total (x : Vector) (w : Half → ℝ) :
    (∑ i ∈ range (512 * 128), mean (selectedCount x w i)) =
      mean fun a => w a * conditional halves x a := by
  unfold selectedCount
  rw [sum_mean]
  simp only [sum_mean, ← mul_sum, sum_joint]
  rw [commute]
  simp only [conditional, mean_scale]

private theorem selected_saving (x : Vector) (w : Half → ℝ)
    (hw : ∀ a, 0 ≤ w a ∧ w a ≤ 1) :
    mean w - (∑ i ∈ range (512 * 128), mean (selectedCount x w i)) ≤
      1 - grouped halves x := by
  rw [selected_total, ← mean_sub, ← optimal_saving halves x, saving_eq]
  apply mean_mono
  intro a
  change w a - w a * conditional halves x a ≤
    if conditional halves x a ≤ 1 then 1 - conditional halves x a else 0
  rw [← mul_one_sub]
  split
  next h => exact mul_le_of_le_one_left (sub_nonneg.mpr h) (hw a).2
  next h => exact mul_nonpos_of_nonneg_of_nonpos (hw a).1 (sub_nonpos.mpr (le_of_not_ge h))

private def profileCost {κ : Type} [Fintype κ] (c m : ℕ → κ → ℝ) :=
  ∑ i ∈ range (512 * 128), ∑ k, c i k * m i k

private def pairedCount (e : Half ≃ Half) (x : Vector) (w : Half → ℝ)
    (i : ℕ) (b : Half) :=
  (1/2:ℝ) * (selectedCount x w i b + selectedCount x w i (e b))

private theorem paired_mean (e : Half ≃ Half) (x : Vector) (w : Half → ℝ) (i : ℕ) :
    mean (pairedCount e x w i) = mean (selectedCount x w i) := by
  unfold pairedCount
  rw [mean_scale, mean_add, ← mean_reindex e (selectedCount x w i)]
  ring

private theorem count_profile {κ : Type} [Fintype κ] (e : Half ≃ Half)
    (x : Vector) (w : Half → ℝ) (c m : ℕ → κ → ℝ) (φ : ℕ → κ → Half → ℝ)
    (hc : ∀ i ∈ range (512 * 128), ∀ k, 0 ≤ c i k)
    (shape : ∀ i ∈ range (512 * 128), ∀ b,
      pairedCount e x w i b ≤ ∑ k, c i k * φ i k b)
    (moment : ∀ i ∈ range (512 * 128), ∀ k, mean (φ i k) ≤ m i k) :
    (∑ i ∈ range (512 * 128), mean (selectedCount x w i)) ≤ profileCost c m := by
  refine sum_le_sum fun i hi => ?_
  rw [← paired_mean e]
  refine (mean_mono (shape i hi)).trans ?_
  rw [← sum_mean univ (fun k b => c i k * φ i k b)]
  simp only [mean_scale]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (moment i hi k) (hc i hi k)

private theorem profile_bound {κ : Type} [Fintype κ] (e : Half ≃ Half)
    (x : Vector) (w : Half → ℝ) (c m : ℕ → κ → ℝ) (φ : ℕ → κ → Half → ℝ)
    (hw : ∀ a, 0 ≤ w a ∧ w a ≤ 1)
    (hc : ∀ i ∈ range (512 * 128), ∀ k, 0 ≤ c i k)
    (shape : ∀ i ∈ range (512 * 128), ∀ b,
      pairedCount e x w i b ≤ ∑ k, c i k * φ i k b)
    (moment : ∀ i ∈ range (512 * 128), ∀ k, mean (φ i k) ≤ m i k) :
    mean w - profileCost c m ≤ 1 - grouped halves x := by
  exact (sub_le_sub_left (count_profile e x w c m φ hc shape moment) _).trans
    (selected_saving x w hw)

private theorem split_profile {τ : Type} [Fintype τ] [Nonempty τ]
    (x : Vector) (g : ℝ) (prices : τ → ℝ)
    (h : g - mean prices ≤ 1 - grouped halves x) :
    exactShift x ≤ mean fun t => Retained.deficit 40 (g - prices t) := by
  rw [exact_shift_eq zeroCoins.1 zeroCoins.2.1]
  unfold responsePrice groupedPrice Retained.deficit
  apply max_le
  · exact (mean_const (α := τ) 0).ge.trans (mean_mono fun t => le_max_left _ _)
  have he := mean_mono (fun t => le_max_right (0:ℝ) (1 - 40 * (g - prices t)))
  rw [mean_sub, mean_const, mean_scale, mean_sub, mean_const] at he
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 40)) 1).trans he

private theorem equation_two_of_profiles {τ κ : Type} [Fintype τ] [Nonempty τ] [Fintype κ]
    (f : Coefficients) (r : Query) (covered : History → Prop) (e : Half ≃ Half)
    (w : History → Half → ℝ) (c m : History → ℕ → κ → ℝ)
    (φ : History → ℕ → κ → Half → ℝ) (prices : History → τ → ℝ)
    (hw : ∀ d a, 0 ≤ w d a ∧ w d a ≤ 1)
    (hc : ∀ d, ∀ i ∈ range (512 * 128), ∀ k, 0 ≤ c d i k)
    (shape : ∀ d x, ¬ covered d → outcome f r d = some x →
      ∀ i ∈ range (512 * 128), ∀ b,
        pairedCount e x (w d) i b ≤ ∑ k, c d i k * φ d i k b)
    (moment : ∀ d x, ¬ covered d → outcome f r d = some x →
      ∀ i ∈ range (512 * 128), ∀ k, mean (φ d i k) ≤ m d i k)
    (allocation : ∀ d x, ¬ covered d → outcome f r d = some x →
      profileCost (c d) (m d) ≤ mean (prices d))
    (budget : (mean fun d => if covered d then 0 else
      paid (fun _ => mean fun t => Retained.deficit 40 (mean (w d) - prices d t))
        (outcome f r d)) ≤ 2.4542 / 2^136) :
    (mean fun d => if covered d then 0 else paid exactShift (outcome f r d)) ≤
      2.4542 / 2^136 := by
  refine le_trans (mean_mono ?_) budget
  intro d
  by_cases h : covered d
  · simp [h]
  simp only [h, ↓reduceIte]
  cases he : outcome f r d with
  | none => simp [paid]
  | some x =>
    apply split_profile x (mean (w d)) (prices d)
    exact le_trans (sub_le_sub_left (allocation d x h he) _)
      (profile_bound e x (w d) (c d) (m d) (φ d) (hw d) (hc d)
        (shape d x h he) (moment d x h he))

private def occupancy {ι β : Type} [Fintype ι] [Fintype β] (t : ι → β) (a : β) :=
  mean fun i => if t i = a then (Fintype.card β : ℝ) else 0

private theorem occupancy_mean {ι β : Type} [Fintype ι] [Nonempty ι]
    [Fintype β] [Nonempty β] [DecidableEq ι] (a : β) :
    (mean fun t : ι → β => occupancy t a) = 1 := by
  let v := fun a : β => mean fun t : ι → β => occupancy t a
  have eq (b : β) : v b = v a := by
    let e := Equiv.swap a b
    have iff (x : β) : e x = b ↔ x = a := by
      rw [show b = e a from (Equiv.swap_apply_left a b).symm, e.apply_eq_iff_eq]
    unfold v
    rw [mean_reindex (Equiv.arrowCongr (Equiv.refl ι) e)]
    apply congrArg mean
    funext t
    unfold occupancy
    apply congrArg mean
    funext i
    change (if e (t i) = b then _ else _) = _
    simp only [iff]
  have total : (∑ b, v b) = (Fintype.card β : ℝ) := by
    unfold v occupancy
    rw [sum_mean]
    simp only [sum_mean, sum_ite_eq, mem_univ, ↓reduceIte, mean_const]
  simp only [eq, sum_const, card_univ, nsmul_eq_mul] at total
  have pos : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_left_cancel₀ pos (total.trans (mul_one _).symm)

private theorem occupancy_bound {ι β : Type} [Fintype ι] [Nonempty ι]
    [Fintype β] [Nonempty β] [DecidableEq ι] (w : (ι → β) → β → ℝ)
    (h : ∀ t a, 0 ≤ w t a ∧ w t a ≤ occupancy t a) (a : β) :
    0 ≤ mean (fun t => w t a) ∧ mean (fun t => w t a) ≤ 1 := by
  exact ⟨(mean_const (α := ι → β) 0).ge.trans (mean_mono fun t => (h t a).1),
    (mean_mono fun t => (h t a).2).trans_eq (occupancy_mean a)⟩

private theorem batch_saving {τ : Type} [Fintype τ]
    (x : Vector) (w : τ → Half → ℝ)
    (hw : ∀ a, 0 ≤ mean (fun t => w t a) ∧ mean (fun t => w t a) ≤ 1) :
    (mean fun t => mean (w t) - ∑ i ∈ range (512 * 128), mean (selectedCount x (w t) i))
      ≤ 1 - grouped halves x := by
  have h := selected_saving x (fun a => mean fun t => w t a) hw
  simp only [selected_total, ← mean_sub] at h ⊢
  rw [commute]
  simpa only [mean_sub, mul_comm _ (conditional halves x _), mean_scale] using h

private theorem table_credit {τ : Type} [Fintype τ]
    (x : Vector) (w : τ → Half → ℝ) (credit loss : τ → ℝ)
    (hw : ∀ a, 0 ≤ mean (fun t => w t a) ∧ mean (fun t => w t a) ≤ 1)
    (hl : ∀ t, 0 ≤ loss t)
    (lower : ∀ t, credit t - loss t ≤
      mean (w t) - ∑ i ∈ range (512 * 128), mean (selectedCount x (w t) i)) :
    exactShift x ≤ Retained.deficit 40 (mean credit) + 40 * mean loss := by
  have hs := (mean_mono lower).trans (batch_saving x w hw)
  rw [mean_sub] at hs
  have hn : 0 ≤ mean loss := sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (hl i)
  rw [exact_shift_eq zeroCoins.1 zeroCoins.2.1]
  unfold responsePrice groupedPrice Retained.deficit
  exact max_le (add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) hn))
    (by linarith only [hs, le_max_right (0:ℝ) (1 - 40 * mean credit)])

private theorem equation_two_of_tables {τ : Type} [Fintype τ]
    (f : Coefficients) (r : Query) (covered : History → Prop)
    (w : History → τ → Half → ℝ) (credit loss : History → τ → ℝ)
    (hw : ∀ d a, 0 ≤ mean (fun t => w d t a) ∧ mean (fun t => w d t a) ≤ 1)
    (hl : ∀ d t, 0 ≤ loss d t)
    (lower : ∀ d x, ¬ covered d → outcome f r d = some x → ∀ t,
      credit d t - loss d t ≤ mean (w d t) -
        ∑ i ∈ range (512 * 128), mean (selectedCount x (w d t) i))
    (earlier : (mean fun d => if covered d then 0 else
      paid (fun _ => Retained.deficit 40 (mean (credit d))) (outcome f r d)) ≤
        2.45 / 2^136)
    (affine : (mean fun d => if covered d then 0 else
      paid (fun _ => 40 * mean (loss d)) (outcome f r d)) ≤ 1 / 2^144) :
    (mean fun d => if covered d then 0 else paid exactShift (outcome f r d)) ≤
      2.4542 / 2^136 := by
  have h := add_le_add earlier affine
  rw [← mean_add] at h
  refine le_trans (mean_mono ?_) (h.trans (by norm_num))
  intro d
  by_cases hc : covered d
  · simp [hc]
  simp only [hc, ↓reduceIte]
  cases he : outcome f r d with
  | none => simp [paid]
  | some x => exact table_credit x (w d) (credit d) (loss d) (hw d) (hl d) (lower d x hc he)

private theorem mean_of_product {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → ℝ)
    (hz : ∀ i, 0 ≤ z i) (h : 1 ≤ ∏ i, z i) : 1 ≤ mean z := by
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have am := Real.geom_mean_le_arith_mean univ (fun _ : ι => 1) z
    (fun _ _ => zero_le_one) (by simpa using hp) (fun i _ => hz i)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at am
  rw [mean, ← mul_sum, mul_comm, ← div_eq_mul_inv]
  exact (Real.one_le_rpow h (by positivity)).trans am

private theorem equation_two_of_projections {τ ι : Type} [Fintype τ] [Nonempty τ]
    [Fintype ι] [Nonempty ι] (f : Coefficients) (r : Query) (covered : History → Prop)
    (w : History → τ → Half → ℝ) (credit : History → τ → ℝ)
    (z : History → τ → ι → ℝ)
    (hw : ∀ d a, 0 ≤ mean (fun t => w d t a) ∧ mean (fun t => w d t a) ≤ 1)
    (hz : ∀ d t i, 0 ≤ z d t i)
    (projection : ∀ t i, (mean fun d => z d t i) ≤ 1 / 2^147)
    (lower : ∀ d x, ¬ covered d → outcome f r d = some x → ∀ t,
      let save := mean (w d t) - ∑ i ∈ range (512 * 128), mean (selectedCount x (w d t) i)
      credit d t ≤ save ∨ (0 ≤ save ∧ credit d t ≤ 0.037 ∧ 1 ≤ ∏ i, z d t i))
    (earlier : (mean fun d => if covered d then 0 else
      paid (fun _ => Retained.deficit 40 (mean (credit d))) (outcome f r d)) ≤
        2.45 / 2^136) :
    (mean fun d => if covered d then 0 else paid exactShift (outcome f r d)) ≤
      2.4542 / 2^136 := by
  let loss := fun d t => (0.037:ℝ) * mean (z d t)
  have hl (d : History) (t : τ) : 0 ≤ loss d t :=
    mul_nonneg (by norm_num) ((mean_const (α := ι) 0).ge.trans (mean_mono (hz d t)))
  refine equation_two_of_tables f r covered w credit loss hw hl ?_ earlier ?_
  · intro d x hc hd t
    rcases lower d x hc hd t with ok | ⟨hs, hu, hp⟩
    · exact (sub_le_self _ (hl d t)).trans ok
    have h := mean_of_product (z d t) (hz d t) hp
    unfold loss
    linarith only [hs, hu, h]
  have h (d : History) : 0 ≤ 40 * mean (loss d) :=
    mul_nonneg (by norm_num) ((mean_const (α := τ) 0).ge.trans (mean_mono (hl d)))
  refine le_trans (b := mean fun d => 40 * mean (loss d)) (mean_mono ?_) ?_
  · intro d
    split
    · exact h d
    cases outcome f r d with
    | none => exact h d
    | some x => exact le_rfl
  rw [mean_scale, commute loss]
  have b (t : τ) : (mean fun d => loss d t) ≤ 0.037 * (1 / 2^147) := by
    unfold loss
    rw [mean_scale, commute (fun d i => z d t i)]
    exact mul_le_mul_of_nonneg_left
      ((mean_mono (projection t)).trans_eq (mean_const _)) (by norm_num)
  exact (mul_le_mul_of_nonneg_left ((mean_mono b).trans_eq (mean_const _))
    (by norm_num : (0:ℝ) ≤ 40)).trans (by norm_num)

private theorem tilted_sum {n m : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (hs : (m:ℝ) ≤ ∑ i, v i) :
    (1+b)^m ≤ ∏ i, (1 + b * v i) := by
  have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + b) hs
  rw [Real.rpow_natCast, Real.rpow_sum_of_nonneg (by positivity)
    (fun i _ => (hv i).1)] at h
  refine h.trans (Finset.prod_le_prod₀ ?_ ?_)
  · intro i _
    positivity
  intro i _
  rw [mul_comm b]
  exact rpow_one_add_le_one_add_mul_self (by linarith) (hv i).1 (hv i).2

private theorem scarce_tables {δ : Type} [Fintype δ] [Nonempty δ]
    {n m : ℕ} {b u cap : ℝ} (v : δ → ℝ) (density loss : (Fin n → δ) → ℝ)
    (hv : ∀ a, 0 ≤ v a ∧ v a ≤ 1) (hb : 0 ≤ b) (hc : 0 ≤ cap)
    (calibration : 2 * cap * (1 + b*u)^n ≤ (1+b)^m)
    (mass : mean density = 1) (bound : ∀ t, density t ≤ cap)
    (hl : ∀ t, 0 ≤ loss t)
    (qualify : ∀ t, density t ≤ loss t ∨ (m:ℝ) ≤ ∑ i, v (t i)) :
    u < mean v ∨ 1 ≤ 2 * mean loss := by
  rcases lt_or_ge u (mean v) with good | bad
  · exact Or.inl good
  right
  let f := fun a => 1 + b * v a
  have hf (a : δ) : 0 ≤ f a := add_nonneg zero_le_one (mul_nonneg hb (hv a).1)
  have hs (t : Fin n → δ) :
      (1+b)^m * (density t - loss t) ≤ cap * ∏ i, f (t i) := by
    rcases qualify t with paid | hit
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr paid)).trans
        (mul_nonneg hc (prod_nonneg fun i _ => hf _))
    rw [mul_comm]
    exact mul_le_mul ((sub_le_self _ (hl t)).trans (bound t))
      (tilted_sum hb (fun i => v (t i)) (fun i => hv _) hit) (by positivity) hc
  have h := mean_mono hs
  rw [mean_scale, mean_sub, mass, mean_scale, mean_mul_prod] at h
  have hmu : mean f ≤ 1 + b*u := by
    unfold f
    rw [mean_add, mean_const, mean_scale]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bad hb)
  have hpos : 0 ≤ mean f := (mean_const (α := δ) 0).ge.trans (mean_mono hf)
  have h' := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hmu n) hc)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+b)^m)
  linarith only [h', calibration]

private def benefit (x : Vector) (a : Half) :=
  1 - min 1 (conditional halves x a)

private def pairedBenefit (e : Half ≃ Half) (x : Vector) (a : Half) :=
  (1/2:ℝ) * (benefit x a + benefit x (e a))

private theorem benefit_bounds (x : Vector) (a : Half) :
    0 ≤ benefit x a ∧ benefit x a ≤ 1 := by
  refine ⟨sub_nonneg.mpr (min_le_left _ _), sub_le_self _ (le_min zero_le_one ?_)⟩
  unfold conditional
  refine (mean_const (α := Half) 0).ge.trans (mean_mono ?_)
  intro b
  unfold count
  split <;> positivity

private theorem paired_benefit (e : Half ≃ Half) (x : Vector) :
    mean (pairedBenefit e x) = 1 - grouped halves x := by
  unfold pairedBenefit
  rw [mean_scale, mean_add, ← mean_reindex e (benefit x)]
  unfold benefit conditional grouped
  rw [mean_sub, mean_const]
  ring

private theorem certificate_price (e : Half ≃ Half) (x : Vector)
    {n m : ℕ} {b u cap : ℝ} (density loss : (Fin n → Half) → ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ cap)
    (calibration : 2 * cap * (1 + b*u)^n ≤ (1+b)^m)
    (mass : mean density = 1) (bound : ∀ t, density t ≤ cap)
    (hl : ∀ t, 0 ≤ loss t)
    (qualify : ∀ t, density t ≤ loss t ∨
      (m:ℝ) ≤ ∑ i, pairedBenefit e x (t i)) :
    exactShift x ≤ Retained.deficit 40 u + 2 * mean loss := by
  have hv (a : Half) : 0 ≤ pairedBenefit e x a ∧ pairedBenefit e x a ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := benefit_bounds x a
    obtain ⟨h₃,h₄⟩ := benefit_bounds x (e a)
    unfold pairedBenefit
    constructor <;> linarith
  have h := (scarce_tables _ _ _ hv hb hc calibration mass bound hl qualify).imp_left le_of_lt
  rw [exact_shift_eq zeroCoins.1 zeroCoins.2.1]
  unfold responsePrice groupedPrice Retained.deficit
  rw [← paired_benefit e]
  have hp := (mean_const (α := Half) 0).ge.trans (mean_mono fun a => (hv a).1)
  have hz := (mean_const (α := Fin n → Half) 0).ge.trans (mean_mono hl)
  apply max_le (add_nonneg (le_max_left _ _) (by positivity))
  rcases h with h | h <;>
    linarith only [hp, hz, h, le_max_left (0:ℝ) (1-40*u), le_max_right (0:ℝ) (1-40*u)]

private def cellMean {ξ : Type} (part : History → ξ) (h : ξ) (v : History → ℝ) :=
  mean fun d => if part d = h then v d else 0

private theorem cell_bound {ξ : Type} (part : History → ξ) (h : ξ)
    (a b : History → ℝ) (hn : ℕ)
    (density : (Fin hn → Half) → ℝ) (loss : History → (Fin hn → Half) → ℝ)
    (mass : mean density = 1)
    (exception : ∀ t, cellMean part h (fun d => loss d t) ≤
      density t * cellMean part h (fun _ => 1 / 2^148))
    (localCost : ∀ d, part d = h → a d ≤ b d + 2 * mean (loss d)) :
    cellMean part h a ≤ cellMean part h b + 2 * cellMean part h (fun _ => 1 / 2^148) := by
  have ht := mean_mono exception
  simp only [mul_comm _ (cellMean part h (fun _ => 1 / 2^148)), mean_scale,
    mass, mul_one] at ht
  let c := fun t d => if part d = h then loss d t else 0
  change (mean fun t => mean (c t)) ≤ _ at ht
  rw [commute c] at ht
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht
    (show (0:ℝ) ≤ 2 by norm_num)))
  unfold cellMean
  rw [← mean_scale, ← mean_add]
  apply mean_mono
  intro d
  by_cases hd : part d = h
  · simpa only [c, hd, ↓reduceIte] using localCost d hd
  simp [c, hd, mean_const]

private def eligible {ξ : Type} (part : History → ξ) (h : ξ)
    (f : Coefficients) (r : Query) (covered : History → Prop) (u : ℝ) : Prop :=
  ∃ (n m : ℕ) (b cap : ℝ) (e : Half ≃ Half)
    (density : (Fin n → Half) → ℝ) (loss : History → (Fin n → Half) → ℝ),
    0 ≤ b ∧ 0 ≤ cap ∧ 2 * cap * (1 + b*u)^n ≤ (1+b)^m ∧
    mean density = 1 ∧ (∀ t, density t ≤ cap) ∧ (∀ d t, 0 ≤ loss d t) ∧
    (∀ t, cellMean part h (fun d => loss d t) ≤
      density t * cellMean part h (fun _ => 1 / 2^148)) ∧
    ∀ d x, part d = h → ¬ covered d → outcome f r d = some x → ∀ t,
      density t ≤ loss d t ∨ (m:ℝ) ≤ ∑ i, pairedBenefit e x (t i)

private theorem deficit_entropy {δ : Type} [Fintype δ] [Nonempty δ]
    (p : δ → ℝ) (hp : ∀ d, 0 ≤ p d) {B : ℝ} (hB : 0 < B) :
    mean p ≤ B ↔
    ∀ w : δ → ℝ, (∀ d, 0 ≤ w d) → mean w = 1 → (∀ d, 0 < w d → 0 < p d) →
      -Real.log B ≤ mean fun d => w d * (Real.log (w d) - Real.log (p d)) := by
  constructor
  · intro h w hw mass support
    have one (d : δ) : w d - B⁻¹ * p d - Real.log B * w d ≤
        w d * (Real.log (w d) - Real.log (p d)) := by
      rcases (hw d).eq_or_lt with z | pos
      · rw [← z]
        simp [mul_nonneg (inv_nonneg.mpr hB.le) (hp d)]
      have pp := support d pos
      have g := Real.log_le_sub_one_of_pos (div_pos (mul_pos (inv_pos.mpr hB) pp) pos)
      rw [Real.log_div (by positivity) pos.ne', Real.log_mul (by positivity) pp.ne',
        Real.log_inv] at g
      have a := mul_le_mul_of_nonneg_right g pos.le
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ pos.ne'] at a
      linarith only [a]
    have e := mean_mono one
    rw [mean_sub, mean_sub, mean_scale, mean_scale, mass] at e
    have a := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hB.le)
    rw [inv_mul_cancel₀ hB.ne'] at a
    linarith only [a, e]
  intro h
  by_contra! bad
  let z := mean p
  have pos : 0 < z := hB.trans bad
  let w := fun d => z⁻¹ * p d
  have hw (d : δ) : 0 ≤ w d := mul_nonneg (by positivity) (hp d)
  have mass : mean w = 1 := (mean_scale _ p).trans (inv_mul_cancel₀ pos.ne')
  have support (d : δ) (hd : 0 < w d) : 0 < p d :=
    pos_of_mul_pos_right hd (inv_nonneg.mpr pos.le)
  have ht (d : δ) : w d * (Real.log (w d) - Real.log (p d)) = -Real.log z * w d := by
    rcases (hw d).eq_or_lt with zero | nonzero
    · rw [← zero, zero_mul, mul_zero]
    have pp := support d nonzero
    unfold w
    rw [Real.log_mul (by positivity) pp.ne', Real.log_inv]
    ring
  have hn := h w hw mass support
  simp only [ht, mean_scale, mass, mul_one] at hn
  exact (Real.log_lt_log hB bad).not_ge (neg_le_neg_iff.mp hn)

private theorem equation_four_iff_entropy {ξ : Type} (part : History → ξ)
    (f : Coefficients) (r : Query) (covered : History → Prop) (u : ξ → ℝ) :
    let p := fun d => if covered d then 0 else
      paid (fun _ => Retained.deficit 40 (u (part d))) (outcome f r d)
    mean p ≤ 2.45 / 2^136 ↔
    ∀ w : History → ℝ, (∀ d, 0 ≤ w d) → mean w = 1 → (∀ d, 0 < w d → 0 < p d) →
      -Real.log (2.45 / 2^136) ≤ mean fun d => w d * (Real.log (w d) - Real.log (p d)) := by
  let _ : Nonempty History := ⟨(zeroCoins.1, zeroCoins.2.1, zeroAttempt 0, zeroAttempt 1, zeroAttempt 2)⟩
  intro p
  apply deficit_entropy p _ (by norm_num)
  intro d
  unfold p
  split
  · exact le_rfl
  cases outcome f r d with
  | none => exact le_rfl
  | some x => exact le_max_left _ _

private theorem equation_two_of_certificates {ξ : Type} [Fintype ξ] (part : History → ξ)
    (f : Coefficients) (r : Query) (covered : History → Prop) (u : ξ → ℝ)
    (test : ∀ h, u h = 0 ∨ eligible part h f r covered (u h))
    (earlier : (mean fun d => if covered d then 0 else
      paid (fun _ => Retained.deficit 40 (u (part d))) (outcome f r d)) ≤
        2.45 / 2^136) :
    (mean fun d => if covered d then 0 else paid exactShift (outcome f r d)) ≤
      2.4542 / 2^136 := by
  let _ : Nonempty History := ⟨(zeroCoins.1, zeroCoins.2.1, zeroAttempt 0, zeroAttempt 1, zeroAttempt 2)⟩
  let a := fun d => if covered d then 0 else paid exactShift (outcome f r d)
  let b := fun d => if covered d then 0 else
    paid (fun _ => Retained.deficit 40 (u (part d))) (outcome f r d)
  have cell (h : ξ) : cellMean part h a ≤
      cellMean part h b + 2 * cellMean part h (fun _ => 1 / 2^148) := by
    rcases test h with hu | ⟨n,m,z,cap,e,p,loss,hz,hc,hcal,hp,hbound,hl,he,hq⟩
    · unfold cellMean
      refine le_add_of_le_of_nonneg (mean_mono ?_) (mul_nonneg (by norm_num)
        ((mean_const (α := History) 0).ge.trans (mean_mono ?_)))
      · intro d
        by_cases hd : part d = h
        · simp only [a,b,hd,hu,↓reduceIte]
          split
          · exact le_rfl
          cases outcome f r d with
          | none => simp only [paid, le_refl]
          | some x =>
            have hg := (grouped_bounds halves zeroCoins.1 zeroCoins.2.1 x).2.trans
              (min_le_left _ _)
            simp only [paid, exact_shift_eq zeroCoins.1 zeroCoins.2.1 x,
              responsePrice, groupedPrice, Retained.deficit]
            exact max_le_max le_rfl (by linarith)
        simp [hd]
      intro d
      split <;> norm_num
    apply cell_bound part h a b n p loss hp he
    intro d hd
    have pos := (mean_const (α := Fin n → Half) 0).ge.trans (mean_mono (hl d))
    by_cases hcov : covered d
    · simp [a,b,hcov,pos]
    simp only [a,b,hcov,hd,↓reduceIte]
    cases hx : outcome f r d with
    | none => simpa only [paid, zero_add] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) pos
    | some x =>
      exact certificate_price e x p (loss d) hz hc hcal hp hbound (hl d) (hq d x hd hcov hx)
  have total (v : History → ℝ) : (∑ h, cellMean part h v) = mean v := by
    unfold cellMean
    rw [sum_mean]
    simp
  have all := sum_le_sum (s := univ) fun h _ => cell h
  rw [sum_add_distrib, ← mul_sum, total, total, total, mean_const] at all
  exact all.trans ((add_le_add earlier le_rfl).trans (by norm_num))

private theorem equation_two_of_entropy {ξ : Type} [Fintype ξ] (part : History → ξ)
    (f : Coefficients) (r : Query) (covered : History → Prop) (u : ξ → ℝ)
    (test : ∀ h, u h = 0 ∨ eligible part h f r covered (u h))
    (earlier :
      let p := fun d => if covered d then 0 else
        paid (fun _ => Retained.deficit 40 (u (part d))) (outcome f r d)
      ∀ w : History → ℝ, (∀ d, 0 ≤ w d) → mean w = 1 → (∀ d, 0 < w d → 0 < p d) →
        -Real.log (2.45 / 2^136) ≤ mean fun d => w d * (Real.log (w d) - Real.log (p d))) :
    (mean fun d => if covered d then 0 else paid exactShift (outcome f r d)) ≤
      2.4542 / 2^136 := by
  exact equation_two_of_certificates part f r covered u test
    ((equation_four_iff_entropy part f r covered u).mpr earlier)

private theorem equation_one_remainder (f : Coefficients) (r : Query)
    (covered : History → Prop) (cost : Fin 64 → History → ℝ)
    (bound : ∀ d, (if covered d then paid exactShift (outcome f r d) else 0) ≤
      ∑ i, cost i d)
    (bands : ∀ i, mean (cost i) ≤ 1 / 2^146)
    (rest : (mean fun d => if covered d then 0 else paid exactShift (outcome f r d)) ≤
      2.4542 / 2^136) :
    (mean fun d => paid exactShift (outcome f r d)) ≤ 2.5167 / 2^136 := by
  have h := mean_mono bound
  rw [← sum_mean] at h
  have total := h.trans (sum_le_sum fun i _ => bands i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  have add := add_le_add total rest
  rw [← mean_add] at add
  have split : ∀ (b : Prop) [Decidable b] (v : ℝ),
      (if b then v else 0) + (if b then 0 else v) = v := by
    intros
    split <;> simp
  simp only [split] at add
  exact add.trans (by norm_num)

private theorem response_of_exact (f : Coefficients) (r : Query)
    (h : (mean fun d => paid exactShift (outcome f r d)) ≤ 2.5167 / 2^136) :
    firstThree f r responsePrice ≤ 2.5792 / 2^136 := by
  rw [response_mean]
  refine le_trans ?_ (h.trans (by norm_num : (2.5167:ℝ) / 2^136 ≤ 2.5792 / 2^136))
  apply mean_mono
  intro d
  cases outcome f r d with
  | none => simp only [paid, le_refl]
  | some x => exact (exact_shift_eq d.1 d.2.1 x).ge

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
