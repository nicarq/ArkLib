import L3Prelude
import part1_masks
import part2_law
import part3_core

/-! ## The layout of `S_3` (Step 5c) and the tools of the coupling (Step 4) -/

open Finset

open scoped Classical

noncomputable section

namespace AkitaOffset

namespace L3

open OffsetDigit Chain Chain.FinProb C1 L4

/-! ### The digit cells -/

/-- The cells of `S_3` that hold balanced base-16 digits: the two low digits of each of the 1,024
response elements and the eight digits of each of the 330 field elements. -/
abbrev Cx : Type := (Fin 1024 × Fin 2) ⊕ (Fin (30 + 300) × Fin 8)

/-- The cell number of a digit cell in the layout `lay3`. -/
def cellOf : Cx → ℕ
  | Sum.inl a => 3 * a.1.val + a.2.val
  | Sum.inr a => 3072 + (8 * a.1.val + a.2.val)

theorem cellOf_lt (t : Cx) : cellOf t < 5712 := by
  rcases t with ⟨m, d⟩ | ⟨f, i⟩
  · have := m.isLt
    have := d.isLt
    simp only [cellOf]
    omega
  · have := f.isLt
    have := i.isLt
    simp only [cellOf]
    omega

theorem cellOf_injective : Function.Injective cellOf := by
  rintro (⟨m, d⟩ | ⟨f, i⟩) (⟨m', d'⟩ | ⟨f', i'⟩) h
  · have := d.isLt
    have := d'.isLt
    simp only [cellOf] at h
    exact congrArg Sum.inl (Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega)))
  · have := m.isLt
    have := d.isLt
    simp only [cellOf] at h
    omega
  · have := m'.isLt
    have := d'.isLt
    simp only [cellOf] at h
    omega
  · have := i.isLt
    have := i'.isLt
    simp only [cellOf] at h
    exact congrArg Sum.inr (Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega)))

theorem not_top_cellOf (t : Cx) : ¬ (cellOf t < 3072 ∧ cellOf t % 3 = 2) := by
  rcases t with ⟨m, d⟩ | ⟨f, i⟩
  · have := d.isLt
    simp only [cellOf]
    omega
  · simp only [cellOf]
    omega

/-- Every cell is a top-digit cell, a digit cell, or a binary or zero cell. -/
theorem trich (n : ℕ) : (n < 3072 ∧ n % 3 = 2) ∨ (∃ t, cellOf t = n) ∨ 5712 ≤ n := by
  by_cases h1 : n < 3072
  · by_cases h2 : n % 3 = 2
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr (Or.inl ⟨Sum.inl (⟨n / 3, by omega⟩, ⟨n % 3, by omega⟩), ?_⟩)
      simp only [cellOf]
      omega
  · by_cases h3 : n < 5712
    · refine Or.inr (Or.inl ⟨Sum.inr (⟨(n - 3072) / 8, by omega⟩, ⟨(n - 3072) % 8, by omega⟩), ?_⟩)
      simp only [cellOf]
      omega
    · exact Or.inr (Or.inr (by omega))

/-- The kind of a cell: 0 digit, 1 top digit, 2 binary, 3 zero. -/
def kind (n : ℕ) : Fin 4 :=
  if n < 3072 then (if n % 3 = 2 then 1 else 0)
  else if n < 5712 then 0 else if n < 5904 then 2 else 3

theorem kind_cellOf (t : Cx) : kind (cellOf t) = 0 := by
  have h1 := not_top_cellOf t
  have h2 := cellOf_lt t
  unfold kind
  split_ifs <;> first | rfl | omega

theorem kind_top {n : ℕ} (h1 : n < 3072) (h2 : n % 3 = 2) : kind n = 1 := by
  unfold kind
  rw [ite_eq_left h1, ite_eq_left h2]

theorem kind_bin {n : ℕ} (h1 : 5712 ≤ n) (h2 : n < 5904) : kind n = 2 := by
  unfold kind
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

theorem kind_zero {n : ℕ} (h : 5904 ≤ n) : kind n = 3 := by
  unfold kind
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The fold row of a digit cell. -/
def rowC (t : Cx) : Fin 12 := ⟨cellOf t / 512, by have := cellOf_lt t; omega⟩

/-- The fold column of a digit cell. -/
def colC (t : Cx) : Fin 512 := ⟨cellOf t % 512, Nat.mod_lt _ (by norm_num)⟩

theorem cell_iff (t : Cx) (r : Fin 12) (e : Fin 512) :
    cellOf t = r.val * 512 + e.val ↔ rowC t = r ∧ colC t = e := by
  have := r.isLt
  have := e.isLt
  constructor
  · intro h
    exact ⟨Fin.ext (by simp only [rowC]; omega), Fin.ext (by simp only [colC]; omega)⟩
  · rintro ⟨rfl, rfl⟩
    simp only [rowC, colC]
    omega

theorem hinjC (t t' : Cx) (hne : t ≠ t') (hc : colC t = colC t') : rowC t ≠ rowC t' := by
  intro hr
  apply hne
  apply cellOf_injective
  have h1 := congrArg Fin.val hc
  have h2 := congrArg Fin.val hr
  simp only [rowC, colC] at h1 h2
  omega

theorem card_Cx : (Fintype.card Cx : ℝ) = 4688 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- The number of digit cells in fold column `e`. -/
def me (e : Fin 512) : ℕ := #(univ.filter fun r : Fin 12 => kind (r.val * 512 + e.val) = 0)

theorem me_le : ∀ e, me e ≤ 10 := by decide +kernel

theorem me_sq : ∑ e : Fin 512, me e ^ 2 = 42992 := by decide +kernel

set_option linter.constructorNameAsVariable false in
theorem fiber_le (e : Fin 512) : #(univ.filter fun t : Cx => colC t = e) ≤ me e := by
  unfold me
  refine card_le_card_of_injOn rowC ?_ ?_
  · intro t ht
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    have h2 : (rowC t).val * 512 + e.val = cellOf t := ((cell_iff t _ e).2 ⟨rfl, ht⟩).symm
    rw [h2]
    exact kind_cellOf t
  · intro t ht t' ht' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
    by_contra hne
    exact hinjC t t' hne (ht.trans ht'.symm) h

theorem hmC (e : Fin 512) : (#(univ.filter fun t : Cx => colC t = e) : ℝ) ≤ 10 := by
  exact_mod_cast (fiber_le e).trans (me_le e)

theorem count_le :
    ∑ t : Cx, ∑ t' : Cx, (if colC t = colC t' then (1 : ℝ) else 0) ≤ 42992 := by
  have h := fiber_mul colC (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [← h]
  have h1 : ∀ e, (∑ t : Cx, if colC t = e then (1 : ℝ) else 0)
      = (#(univ.filter fun t : Cx => colC t = e) : ℝ) := fun e => by
    rw [Finset.sum_boole]
  simp only [h1]
  calc ∑ e, (#(univ.filter fun t : Cx => colC t = e) : ℝ)
          * (#(univ.filter fun t : Cx => colC t = e) : ℝ)
      ≤ ∑ e, (me e : ℝ) * (me e : ℝ) := sum_le_sum fun e _ =>
        mul_le_mul (by exact_mod_cast fiber_le e) (by exact_mod_cast fiber_le e)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = ((∑ e : Fin 512, me e ^ 2 : ℕ) : ℝ) := by
        push_cast
        exact sum_congr rfl fun e _ => by ring
    _ = 42992 := by
        rw [me_sq]
        norm_num

/-- Step 5c: the top digit of column `e` reads the low digits of columns `e − 1` and `e − 2`. -/
def Rd (e e' : Fin 512) : Prop := (e'.val + 1) % 512 = e.val ∨ (e'.val + 2) % 512 = e.val

theorem hirrC (e : Fin 512) : ¬ Rd e e := by
  intro h
  have := e.isLt
  unfold Rd at h
  omega

/-- No two columns read each other, so the class of mutually readable columns is a point. -/
theorem hnC (e : Fin 512) : #(univ.filter fun e' => e' = e ∨ (Rd e e' ∧ Rd e' e)) ≤ 5 := by
  have hsub : (univ.filter fun e' => e' = e ∨ (Rd e e' ∧ Rd e' e)) ⊆ {e} := by
    intro e' h
    rw [mem_singleton]
    rcases (mem_filter.1 h).2 with h | ⟨h1, h2⟩
    · exact h
    · unfold Rd at h1 h2
      have := e.isLt
      have := e'.isLt
      exact Fin.ext (by omega)
  exact (card_le_card hsub).trans (by rw [card_singleton]; norm_num)

/-! ### The digits of `y_2 = z_2 + o` as functions of two uniform codes -/

/-- The base-16 code of the lowest digit of `w`. -/
def code (w : ℤ) : Fin 16 := ⟨(w % 16).toNat, by omega⟩

theorem code_val (w : ℤ) : ((code w).val : ℤ) = w % 16 := by
  simp only [code]
  omega

/-- The top digit of `y_2` as a function of `z_2` and the codes of the two low digits. -/
def tau (z : ℤ) (d0 d1 : Fin 16) : ℤ :=
  (z + ((d0.val : ℤ) + 16 * (d1.val : ℤ) - z) % 256) / 256

theorem half16 : half 16 = 8 := by norm_num [half]

theorem low16 (y : ℤ) : lowDigit 16 y = ((code (y + 136)).val : ℤ) - 8 := by
  rw [code_val]
  unfold lowDigit
  rw [half16]
  push_cast
  omega

theorem top16 (y : ℤ) : top 16 y = (y + 8) / 16 := by
  rw [top_eq (by norm_num), half16]
  rfl

theorem mid16 (y : ℤ) : lowDigit 16 (top 16 y) = ((code ((y + 136) / 16)).val : ℤ) - 8 := by
  rw [low16, top16, code_val, code_val]
  omega

theorem top2_16 (z u : ℤ) (h0 : 0 ≤ u) (h1 : u < 256) :
    top 16 (top 16 (z + (u - 136)))
      = tau z (code (z + (u - 136) + 136)) (code ((z + (u - 136) + 136) / 16)) := by
  rw [top16, top16]
  unfold tau
  rw [code_val, code_val]
  omega

theorem code_pair {w w' : ℤ} (h0 : code w = code w') (h1 : code (w / 16) = code (w' / 16)) :
    w % 256 = w' % 256 := by
  have a0 := congrArg (fun c : Fin 16 => (c.val : ℤ)) h0
  have a1 := congrArg (fun c : Fin 16 => (c.val : ℤ)) h1
  simp only [code_val] at a0 a1
  omega

theorem half256 : half 256 = 128 := by norm_num [half]

theorem sum_fin256 (F : ℤ → ℝ) :
    ∑ d : Fin 256, F ((d.val : ℤ) - 128) = ∑ u ∈ offsets 256, F u := by
  refine sum_nbij (fun d => (d.val : ℤ) - 128) (fun d _ => ?_) ?_ ?_ (fun _ _ => rfl)
  · have h := d.isLt
    simp only [offsets, half256, mem_Ico]
    omega
  · intro a _ b _ h
    simp only at h
    exact Fin.ext (by omega)
  · intro u hu
    simp only [offsets, half256, coe_Ico, Set.mem_Ico] at hu
    refine ⟨⟨(u + 128).toNat, by omega⟩, mem_coe.2 (mem_univ _), ?_⟩
    simp only
    omega

theorem sum_codes (F : ℕ → ℝ) :
    ∑ d1 : Fin 16, ∑ d0 : Fin 16, F (d0.val + 16 * d1.val) = ∑ c : Fin 256, F c.val := by
  have h := Equiv.sum_comp (finProdFinEquiv (m := 16) (n := 16)) (fun c : Fin (16 * 16) => F c.val)
  simp only [finProdFinEquiv_apply_val] at h
  rw [Fintype.sum_prod_type] at h
  exact h

theorem sum_shift (z : ℤ) (G : ℤ → ℝ) :
    ∑ c : Fin 256, G (((c.val : ℤ) - z) % 256) = ∑ u : Fin 256, G (u.val : ℤ) := by
  have hinj : Function.Injective
      (fun c : Fin 256 => (⟨(((c.val : ℤ) - z) % 256).toNat, by omega⟩ : Fin 256)) := by
    intro a b h
    have := a.isLt
    have := b.isLt
    have h' := congrArg Fin.val h
    simp only at h'
    exact Fin.ext (by omega)
  refine Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 hinj) _ _ fun c => ?_
  refine congrArg G ?_
  simp only
  omega

theorem tau_sum (z : ℤ) :
    ∑ d1 : Fin 16, ∑ d0 : Fin 16, ((tau z d0 d1 : ℤ) : ℝ) ^ 2
      ≤ 256 * ((z : ℝ) ^ 2 / 65536 + 1 / 4) := by
  have e1 : ∑ d1 : Fin 16, ∑ d0 : Fin 16, ((tau z d0 d1 : ℤ) : ℝ) ^ 2
      = ∑ c : Fin 256, (((z + ((c.val : ℤ) - z) % 256) / 256 : ℤ) : ℝ) ^ 2 := by
    rw [← sum_codes fun c => (((z + ((c : ℤ) - z) % 256) / 256 : ℤ) : ℝ) ^ 2]
    refine sum_congr rfl fun d1 _ => sum_congr rfl fun d0 _ => ?_
    unfold tau
    push_cast
    rfl
  have e2 : ∑ c : Fin 256, (((z + ((c.val : ℤ) - z) % 256) / 256 : ℤ) : ℝ) ^ 2
      = ∑ u : Fin 256, (((z + (u.val : ℤ)) / 256 : ℤ) : ℝ) ^ 2 :=
    sum_shift z fun v => (((z + v) / 256 : ℤ) : ℝ) ^ 2
  have e3 : ∑ u : Fin 256, (((z + (u.val : ℤ)) / 256 : ℤ) : ℝ) ^ 2
      = ∑ u ∈ offsets 256, ((top 256 (z + u) : ℤ) : ℝ) ^ 2 := by
    rw [← sum_fin256 fun u => ((top 256 (z + u) : ℤ) : ℝ) ^ 2]
    refine sum_congr rfl fun u _ => ?_
    rw [top_eq (by norm_num), half256]
    have : (z + ((u.val : ℤ) - 128) + 128) / ((256 : ℕ) : ℤ) = (z + (u.val : ℤ)) / 256 := by
      push_cast
      rw [show z + ((u.val : ℤ) - 128) + 128 = z + (u.val : ℤ) by ring]
    rw [this]
  have h2 := sum_top_sq_le (b := 256) (by decide) (by norm_num) z
  have h3 : (4 * ((256 : ℕ) : ℝ) ^ 2 * ∑ u ∈ offsets 256, ((top 256 (z + u) : ℤ) : ℝ) ^ 2)
      ≤ ((256 : ℕ) : ℝ) * (4 * (z : ℝ) ^ 2 + ((256 : ℕ) : ℝ) ^ 2) := by exact_mod_cast h2
  rw [e1, e2, e3]
  norm_num at h3 ⊢
  linarith

/-- D2 for two base-16 codes: `E τ² ≤ z²/65536 + 1/4`. -/
theorem tau_mean {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι} (hab : a ≠ b) (z : ℤ) :
    (pi fun _ : ι => uniform (Fin 16)).E (fun x => ((tau z (x a) (x b) : ℤ) : ℝ) ^ 2)
      ≤ (z : ℝ) ^ 2 / 65536 + 1 / 4 := by
  rw [E_pi_resample (fun _ : ι => uniform (Fin 16)) a]
  have h : ∀ (x : ι → Fin 16) (d : Fin 16),
      ((tau z (Function.update x a d a) (Function.update x a d b) : ℤ) : ℝ) ^ 2
        = ((tau z d (x b) : ℤ) : ℝ) ^ 2 := fun x d => by
    rw [Function.update_self, Function.update_of_ne hab.symm]
  simp only [h]
  rw [E_pi_eval (fun _ : ι => uniform (Fin 16)) b
    (fun d1 => (uniform (Fin 16)).E fun d => ((tau z d d1 : ℤ) : ℝ) ^ 2)]
  simp only [uniform_E, Fintype.card_fin]
  rw [← sum_div, div_div, div_le_iff₀ (by norm_num)]
  have := tau_sum z
  push_cast at this ⊢
  linarith

/-! ### The coupling inequality -/

/-- If `φ` embeds `α` in `β`, the uniform law on `α` pushed along `φ` is within
`1 − |α|/|β|` of the uniform law on `β`, for every test function with values in `[0, 1]`. -/
theorem coupling_inj {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (φ : α → β) (hφ : Function.Injective φ) (f : β → ℝ) (h0 : ∀ b, 0 ≤ f b) (h1 : ∀ b, f b ≤ 1) :
    (uniform α).E (fun a => f (φ a))
      ≤ (uniform β).E f + (1 - (Fintype.card α : ℝ) / Fintype.card β) := by
  rw [uniform_E, uniform_E]
  have hs : ∑ a, f (φ a) ≤ ∑ b, f b := by
    rw [← sum_image (s := univ) (g := φ) (f := f) fun a _ b _ h => hφ h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => h0 b
  have hsA : ∑ a, f (φ a) ≤ (Fintype.card α : ℝ) := by
    calc ∑ a, f (φ a) ≤ ∑ _a : α, (1 : ℝ) := sum_le_sum fun a _ => h1 _
      _ = Fintype.card α := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hA : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hAB : (Fintype.card α : ℝ) ≤ Fintype.card β := by
    exact_mod_cast Fintype.card_le_of_injective φ hφ
  have hB : (0 : ℝ) < Fintype.card β := lt_of_lt_of_le hA hAB
  have e : (∑ b, f b) / (Fintype.card β : ℝ) + (1 - (Fintype.card α : ℝ) / Fintype.card β)
      = ((∑ b, f b) + Fintype.card β - Fintype.card α) / Fintype.card β := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ hA hB]
  nlinarith [mul_nonneg (sub_nonneg.2 hAB) (sub_nonneg.2 hsA), mul_le_mul_of_nonneg_right hs hA.le]

/-- Bernoulli: `1 − (1 − 99/2^32)^42240 ≤ 42240 · 99 / 2^32`. -/
theorem tv_bound (r : ℝ) (hr : r = 1 + (-99 / 2 ^ 32)) :
    1 - r ^ 42240 ≤ 42240 * 99 / 2 ^ 32 := by
  have hb := one_add_mul_le_pow (a := (-99 / 2 ^ 32 : ℝ)) (by norm_num) 42240
  rw [← hr] at hb
  have e : ((42240 : ℕ) : ℝ) = 42240 := by norm_num
  rw [e] at hb
  linarith

end L3

end AkitaOffset

end
