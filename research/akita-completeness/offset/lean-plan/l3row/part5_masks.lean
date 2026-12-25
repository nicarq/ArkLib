import L3RowPrelude
import part1_tools
import part2_units
import part3_rowlaw
import part4_count

/-! ## The colex mask law on the cylinders `0..7`, the late cylinders, and the range of a row -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset.C1 ColexLaw

/-- The support of a mask. -/
def suppM (m : Fin 128 → ℤ) : Finset (Fin 128) := univ.filter fun i => m i ≠ 0

theorem suppM_maskOf (A : Finset (Fin 128)) (e : Fin 128 → Bool) : suppM (maskOf A e) = A := by
  ext i
  unfold suppM
  rw [mem_filter]
  by_cases hi : i ∈ A <;> by_cases he : e i = true <;> simp [maskOf, hi, he]

/-- The support lies in one of the colex cylinders `0..7`. -/
def earlyS (A : Finset (Fin 128)) : Prop :=
  ∃ c ∈ range 8, ∃ B ∈ (cylN c).free.powersetCard (cylN c).kk, (cylN c).fixed ∪ B = A

/-- The mask's support lies in one of the colex cylinders `0..7`. -/
def earlyM (m : Fin 128 → ℤ) : Prop := earlyS (suppM m)

theorem earlyS_card {A : Finset (Fin 128)} (h : earlyS A) : #A = 31 := by
  obtain ⟨c, hc, hB⟩ := h
  have hc8 : c < 8 := mem_range.mp hc
  have := (okT_iff ⟨c, hc8⟩ 0 A (fun _ => true) fun _ => 0).mpr hB
  rw [hitsT_mkT] at this
  exact this.2

/-- The law of `mask31` on a uniform 129-bit candidate, as a sum over the first `2^98` colex
ranks and the sign patterns. -/
theorem mask31_sum (F : (Fin 128 → ℤ) → ℝ) :
    ∑ c : Fin (2 ^ 129), F (mask31 c.val) =
      (∑ r ∈ range (2 ^ 98), ∑ e : Fin 128 → Bool, F (maskOf (colexSet 128 31 r) e)) / 2 ^ 97 := by
  have h := mask31_law F
  unfold maskE at h
  rw [← colex_first_ranks_suppE, ← sum_div, div_eq_iff (by positivity)] at h
  rw [h]
  have e1 : (2 : ℝ) ^ 129 = 2 ^ 32 * 2 ^ 97 := by rw [← pow_add]
  have e2 : (2 : ℝ) ^ 128 = 2 ^ 31 * 2 ^ 97 := by rw [← pow_add]
  have e3 : (2 : ℝ) ^ 98 = 2 * 2 ^ 97 := by rw [← pow_succ']
  rw [e1, e2, e3]
  generalize (2 : ℝ) ^ 97 = a
  have ha : a ≠ 0 ∨ a = 0 := (em _).symm
  rcases ha with ha | ha
  · field_simp
  · subst ha
    simp

theorem sum_image_le' {α β : Type*} [DecidableEq β] (T : Finset α) (g : α → β) (f : β → ℝ)
    (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ T.image g, f b ≤ ∑ t ∈ T, f (g t) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [image_insert, sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [sum_insert hmem]
      linarith

/-- **The mask law on the cylinders `0..7`.** For a nonnegative function of the mask, the sum over
the candidates whose support is in the cylinders `0..7` is at most the sum over those cylinders'
supports and all sign patterns, over `2^97`. -/
theorem early_mask_sum (H : (Fin 128 → ℤ) → ℝ) (hH : ∀ m, 0 ≤ H m) :
    ∑ c : Fin (2 ^ 129), (if earlyM (mask31 c.val) then H (mask31 c.val) else 0) ≤
      (∑ c ∈ range 8, ∑ B ∈ (cylN c).free.powersetCard (cylN c).kk, ∑ e : Fin 128 → Bool,
        H (maskOf ((cylN c).fixed ∪ B) e)) / 2 ^ 97 := by
  rw [mask31_sum fun m => if earlyM m then H m else 0]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let G₀ : Finset (Fin 128) → ℝ := fun A => ∑ e : Fin 128 → Bool, H (maskOf A e)
  have hG₀ : ∀ A, 0 ≤ G₀ A := fun A => sum_nonneg fun e _ => hH _
  let T : Finset (Σ _ : ℕ, Finset (Fin 128)) :=
    (range 8).sigma fun c => (cylN c).free.powersetCard (cylN c).kk
  let g : (Σ _ : ℕ, Finset (Fin 128)) → Finset (Fin 128) := fun t => (cylN t.1).fixed ∪ t.2
  have h1 : ∀ r ∈ range (2 ^ 98), (∑ e : Fin 128 → Bool,
      if earlyM (maskOf (colexSet 128 31 r) e) then H (maskOf (colexSet 128 31 r) e) else 0) =
      if earlyS (colexSet 128 31 r) then G₀ (colexSet 128 31 r) else 0 := by
    intro r _
    simp only [earlyM, suppM_maskOf]
    split_ifs
    · rfl
    · simp
  rw [sum_congr rfl h1, ← sum_filter]
  have hinj : Set.InjOn (colexSet 128 31)
      ((range (2 ^ 98)).filter fun r => earlyS (colexSet 128 31 r) : Set ℕ) := by
    intro a ha b hb hab
    rw [coe_filter] at ha hb
    exact colexSet_injOn_first (mem_range.mp ha.1) (mem_range.mp hb.1) hab
  rw [← sum_image (f := G₀) hinj]
  have hsub : ((range (2 ^ 98)).filter fun r => earlyS (colexSet 128 31 r)).image
      (colexSet 128 31) ⊆ T.image g := by
    intro A hA
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hA
    obtain ⟨c, hc, B, hB, hcB⟩ := (mem_filter.mp hr).2
    exact mem_image.mpr ⟨⟨c, B⟩, mem_sigma.mpr ⟨hc, hB⟩, hcB⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun A _ _ => hG₀ A).trans ?_
  refine (sum_image_le' T g G₀ hG₀).trans_eq ?_
  exact sum_sigma (range 8) (fun c => (cylN c).free.powersetCard (cylN c).kk) fun t => G₀ (g t)

/-! ### The late cylinders -/

theorem late_count : ((cyls.drop 8).map fun c => c.a.descFactorial c.kk / c.kk.factorial).sum =
    Pi3.lateW := by decide +kernel

/-- A uniform 129-bit candidate has its support outside the cylinders `0..7` with probability at
most `lateW / 2^98`. -/
theorem late_mask :
    ∑ c : Fin (2 ^ 129), (if earlyM (mask31 c.val) then (0 : ℝ) else 1) ≤
      2 ^ 31 * (Pi3.lateW : ℝ) := by
  rw [mask31_sum fun m => if earlyM m then 0 else 1]
  have h1 : ∀ r ∈ range (2 ^ 98), (∑ e : Fin 128 → Bool,
      if earlyM (maskOf (colexSet 128 31 r) e) then (0 : ℝ) else 1) =
      2 ^ 128 * if earlyS (colexSet 128 31 r) then 0 else 1 := by
    intro r _
    simp only [earlyM, suppM_maskOf]
    by_cases he : earlyS (colexSet 128 31 r)
    · simp [he]
    · simp only [he, ↓reduceIte, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      norm_num
  rw [sum_congr rfl h1, ← mul_sum,
    colex_first_ranks fun A => if earlyS A then (0 : ℝ) else 1]
  have hsplit : cyls = (List.range 8).map cylN ++ cyls.drop 8 := by
    rw [cylN_eq, List.take_append_drop]
  have h2 : (cyls.map fun c => ∑ A ∈ c.free.powersetCard c.kk,
      if earlyS (c.fixed ∪ A) then (0 : ℝ) else 1).sum ≤ (Pi3.lateW : ℝ) := by
    have hlate : ((cyls.drop 8).map fun c => ∑ A ∈ c.free.powersetCard c.kk,
        if earlyS (c.fixed ∪ A) then (0 : ℝ) else 1).sum ≤
        ((cyls.drop 8).map fun c => ((c.a.descFactorial c.kk / c.kk.factorial : ℕ) : ℝ)).sum := by
      refine List.sum_le_sum fun c hc => ?_
      have hc' : c ∈ cyls := List.mem_of_mem_drop hc
      refine (sum_le_sum fun A _ => (by split_ifs <;> norm_num :
        (if earlyS (c.fixed ∪ A) then (0 : ℝ) else 1) ≤ 1)).trans_eq ?_
      rw [sum_const, card_powersetCard, card_free c hc', nsmul_eq_mul, mul_one,
        Nat.choose_eq_descFactorial_div_factorial]
    have hearly : (((List.range 8).map cylN).map fun c => ∑ A ∈ c.free.powersetCard c.kk,
        if earlyS (c.fixed ∪ A) then (0 : ℝ) else 1).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      refine sum_eq_zero fun A hA => ?_
      have : earlyS ((cylN c).fixed ∪ A) := ⟨c, mem_range.mpr (List.mem_range.mp hc), A, hA, rfl⟩
      simp only [this, ↓reduceIte]
    have hcast : ((cyls.drop 8).map fun c => ((c.a.descFactorial c.kk / c.kk.factorial : ℕ) : ℝ)).sum =
        (Pi3.lateW : ℝ) := by
      rw [← late_count, Nat.cast_list_sum, List.map_map]
      rfl
    conv_lhs => rw [hsplit]
    rw [List.map_append, List.sum_append, hearly, zero_add]
    exact hlate.trans_eq hcast
  have e : (2 : ℝ) ^ 128 = 2 ^ 31 * 2 ^ 97 := by rw [← pow_add]
  rw [e, mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### The range of a row value -/

/-- The value of a row at coefficient `k`: mask times packed cell. -/
def rv (k : Fin 128) (m l : Fin 128 → ℤ) : ℤ := nega m (pack128.pack l) k

theorem abs_aligned (s : Fin 128 → ℤ) (k i : Fin 128) : |aligned s k i| = |s (k - i)| := by
  unfold aligned
  split_ifs
  · rfl
  · exact abs_neg _

/-- A row with a mask of entries `0, ±1` on a support of 31 positions and digits in `[-8, 7]` has
value in `[-496, 496]`. -/
theorem rv_abs_le (k : Fin 128) (m l : Fin 128 → ℤ) (hm : ∀ i, |m i| ≤ 1) (hs : #(suppM m) = 31)
    (hl : ∀ j, -8 ≤ l j ∧ l j ≤ 7) : |rv k m l| ≤ 496 := by
  unfold rv nega
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ i, |m i * aligned (pack128.pack l) k i| ≤ if i ∈ suppM m then 16 else 0 := by
    intro i
    rw [abs_mul, abs_aligned]
    have hb : |pack128.pack l (k - i)| ≤ 16 := by
      have := pack128.bound l hl (k - i)
      exact abs_le_of_sq_le_sq (by simpa using this) (by norm_num)
    by_cases hi : i ∈ suppM m
    · simp only [hi, ↓reduceIte]
      calc |m i| * |pack128.pack l (k - i)| ≤ 1 * 16 :=
            mul_le_mul (hm i) hb (abs_nonneg _) (by norm_num)
        _ = 16 := by norm_num
    · simp only [hi, ↓reduceIte]
      have : m i = 0 := by
        unfold suppM at hi
        rw [mem_filter] at hi
        by_contra hne
        exact hi ⟨mem_univ _, hne⟩
      rw [this]
      simp
  refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, hs]
  rfl

theorem maskOf_abs (A : Finset (Fin 128)) (e : Fin 128 → Bool) (i : Fin 128) :
    |maskOf A e i| ≤ 1 := by
  unfold maskOf
  split_ifs <;> simp

theorem mask31_abs (c : ℕ) (i : Fin 128) : |mask31 c i| ≤ 1 := by
  unfold mask31 signedMask
  split_ifs <;> simp

/-- The exponent of a row value: the value plus 496. -/
def ex (v : ℤ) : ℕ := (v + 496).toNat

theorem ex_eq_vexp (k : Fin 128) (A : Finset (Fin 128)) (e : Fin 128 → Bool)
    (d : Fin 128 → Fin 16) : ex (rv k (maskOf A e) fun j => ((d j).val : ℤ) - 8) = vexp k A e d :=
  rfl

end L3Row
