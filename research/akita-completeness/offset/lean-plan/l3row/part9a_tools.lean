import L3RowPrelude
import part1_tools
import part2_units
import part3_rowlaw
import part4_count
import part5_masks
import part6_rows
import part7_xtail
import part8_top

/-! ## The hazard step on a product space, and the cells of `S_3` -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset AkitaOffset.C1 ColexLaw OffsetDigit

/-- A surjective homomorphism of finite groups has fibres of one size. -/
theorem bal_hom {α β : Type} [Fintype α] [Fintype β] [AddGroup α] [AddGroup β] (f : α →+ β)
    (hf : Function.Surjective f) : Bal (f : α → β) := by
  refine ⟨#(univ.filter fun x => f x = 0), card_pos.mpr ⟨0, by simp⟩, fun y => ?_⟩
  obtain ⟨x₀, rfl⟩ := hf y
  refine card_bij (fun x _ => x - x₀) (fun x hx => ?_) (fun a _ b _ h => sub_left_injective h)
    fun z hz => ⟨z + x₀, ?_, add_sub_cancel_right z x₀⟩
  · rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, by rw [map_sub, hx.2, sub_self]⟩
  · rw [mem_filter] at hz ⊢
    exact ⟨mem_univ _, by rw [map_add, hz.2, zero_add]⟩

/-- **hr.md Lemma 3.3 on a product space.** `ω` are the answers the top rows read and `x` the
answers of the other rows. If, for every `ω`, the tail of `X` at `v` is at most
`C e^{-h (v - θ)}`, and the moment of `Y` on the legal event is at most `M`, then the legal event
with `Y + X ≥ θ` has probability at most `C M`. -/
theorem hazard_avg {T Xs : Type} [Fintype T] [Fintype Xs] [Nonempty T] [Nonempty Xs]
    (Lg : T → Prop) (Yv : T → ℤ) (E : T → Xs → Prop) (Xv : T → Xs → ℤ) (θ : ℤ) (h C M : ℝ)
    (hC : 0 ≤ C)
    (hX : ∀ ω (v : ℤ), ∑ x, ind (E ω x ∧ v ≤ Xv ω x) ≤
      Fintype.card Xs * (C * Real.exp (-(h * ((v : ℝ) - θ)))))
    (hY : ∑ ω, ind (Lg ω) * Real.exp (h * (Yv ω : ℝ)) ≤ Fintype.card T * M) :
    uPr (T × Xs) (fun w => Lg w.1 ∧ E w.1 w.2 ∧ θ ≤ Yv w.1 + Xv w.1 w.2) ≤ C * M := by
  have hT : (0 : ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  have hXs : (0 : ℝ) < Fintype.card Xs := Nat.cast_pos.mpr Fintype.card_pos
  rw [uPr_eq_ind, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    div_le_iff₀ (mul_pos hT hXs)]
  have h1 : ∀ ω : T, ∑ x : Xs, ind (Lg ω ∧ E ω x ∧ θ ≤ Yv ω + Xv ω x) ≤
      ind (Lg ω) * (Fintype.card Xs * (C * Real.exp (h * (Yv ω : ℝ)))) := by
    intro ω
    by_cases hL : Lg ω
    · rw [ind_true hL, one_mul]
      have h2 := hX ω (θ - Yv ω)
      have e : -(h * (((θ - Yv ω : ℤ) : ℝ) - θ)) = h * (Yv ω : ℝ) := by
        push_cast
        ring
      rw [e] at h2
      refine le_trans (le_of_eq (sum_congr rfl fun x _ => congrArg ind (propext ?_))) h2
      constructor
      · rintro ⟨_, hE, hv⟩
        exact ⟨hE, by omega⟩
      · rintro ⟨hE, hv⟩
        exact ⟨hL, hE, by omega⟩
    · rw [ind_false hL, zero_mul]
      exact le_of_eq (sum_eq_zero fun x _ => ind_false fun hh => hL hh.1)
  refine (sum_le_sum fun ω _ => h1 ω).trans ?_
  have h3 : ∑ ω : T, ind (Lg ω) * (Fintype.card Xs * (C * Real.exp (h * (Yv ω : ℝ)))) =
      Fintype.card Xs * C * ∑ ω : T, ind (Lg ω) * Real.exp (h * (Yv ω : ℝ)) := by
    rw [mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  rw [h3]
  calc (Fintype.card Xs : ℝ) * C * ∑ ω : T, ind (Lg ω) * Real.exp (h * (Yv ω : ℝ))
      ≤ Fintype.card Xs * C * (Fintype.card T * M) :=
        mul_le_mul_of_nonneg_left hY (mul_nonneg hXs.le hC)
    _ = C * M * (Fintype.card T * Fintype.card Xs) := by ring

/-! ### The negacyclic product -/

theorem negMul_eq_nega (c s : Fin 128 → ℤ) (k : Fin 128) : negMul c s k = nega c s k := by
  unfold negMul nega
  refine sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  have hk := k.isLt
  have hv : (k - i).val = (k.val + 128 - i.val) % 128 := by
    rw [Fin.val_sub]
    omega
  rw [sum_eq_single (k - i)]
  · unfold aligned
    by_cases hik : i.val ≤ k.val
    · have hle : i ≤ k := hik
      have e1 : (i.val + (k - i).val) % 128 = k.val := by
        rw [hv]
        omega
      have e2 : i.val + (k - i).val < 128 := by
        rw [hv]
        omega
      simp only [eq_true e1, eq_true e2, eq_true hle, ↓reduceIte]
    · have hle : ¬i ≤ k := hik
      have e1 : (i.val + (k - i).val) % 128 = k.val := by
        rw [hv]
        omega
      have e2 : ¬i.val + (k - i).val < 128 := by
        rw [hv]
        omega
      simp only [eq_true e1, eq_false e2, eq_false hle, ↓reduceIte, mul_neg]
  · intro j _ hj
    have hjl := j.isLt
    have hne : ¬(i.val + j.val) % 128 = k.val := by
      intro h
      apply hj
      apply Fin.ext
      rw [hv]
      omega
    simp only [eq_false hne, ↓reduceIte]
  · intro h
    exact absurd (mem_univ _) h

/-! ### Digits -/

theorem top16 (x : ℤ) : top 16 x = (x + 8) / 16 := by
  have hh : half 16 = 8 := by norm_num [half]
  unfold top lowDigit
  rw [hh]
  push_cast
  omega

theorem digit3_two (y : ℤ) : digit 16 3 y 2 = (y + 136) / 256 := by
  have e : digit 16 3 y 2 = top 16 (top 16 y) := rfl
  rw [e, top16, top16]
  omega

theorem digit3_zero (y : ℤ) : digit 16 3 y 0 = (y + 8) % 16 - 8 := by
  have hh : half 16 = 8 := by norm_num [half]
  have e : digit 16 3 y 0 = lowDigit 16 y := rfl
  rw [e]
  unfold lowDigit
  rw [hh]
  push_cast
  rfl

theorem digit3_one (y : ℤ) : digit 16 3 y 1 = ((y + 8) / 16 + 8) % 16 - 8 := by
  have hh : half 16 = 8 := by norm_num [half]
  have e : digit 16 3 y 1 = lowDigit 16 (top 16 y) := rfl
  rw [e, top16]
  unfold lowDigit
  rw [hh]
  push_cast
  rfl

theorem digit_top (z : ℤ) (u : Fin 256) :
    digit 16 3 (z + ((u.val : ℤ) - 136)) 2 = topDigit z u := by
  rw [digit3_two]
  unfold topDigit
  omega

theorem lowPart_val (z : ℤ) (u : Fin 256) :
    ((lowPart z u).val : ℤ) = (z + (u.val : ℤ)) % 256 := by
  unfold lowPart
  exact ZMod.val_intCast (n := 256) (z + (u.val : ℤ))

theorem digit_low (δ : Fin 2) (z : ℤ) (u : Fin 256) :
    digit 16 3 (z + ((u.val : ℤ) - 136)) δ.val = ((lowCode δ z u).val : ℤ) - 8 := by
  have hL := lowPart_val z u
  have hlt := (lowPart z u).isLt
  by_cases hδ : δ = 0
  · subst hδ
    have e : ((lowCode 0 z u).val : ℤ) = ((lowPart z u).val : ℤ) % 16 := by
      simp [lowCode]
    rw [show ((0 : Fin 2).val) = 0 from rfl, digit3_zero, e]
    omega
  · have hδ1 : δ.val = 1 := by
      have := δ.isLt
      have : δ.val ≠ 0 := fun h => hδ (Fin.ext h)
      omega
    have e : ((lowCode δ z u).val : ℤ) = ((lowPart z u).val : ℤ) / 16 := by
      simp [lowCode, hδ]
    rw [hδ1, digit3_one, e]
    omega

theorem digit_lowCell (δ : Fin 2) (z : Fin 128 → ℤ) (u : Fin 128 → Fin 256) (j : Fin 128) :
    digit 16 3 (z j + (((u j).val : ℤ) - 136)) δ.val = lowCell δ z u j := by
  rw [digit_low]
  rfl

theorem top2 (y : ℤ) : top 2 y = (y + 1) / 2 := by
  have hh : half 2 = 1 := by norm_num [half]
  unfold top lowDigit
  rw [hh]
  push_cast
  omega

theorem top2_iter (n : ℕ) : ∀ y : ℤ, -(2 ^ (n + 1)) < y → y ≤ 0 →
    -2 < (top 2)^[n] y ∧ (top 2)^[n] y ≤ 0 := by
  induction n with
  | zero =>
    intro y h1 h2
    exact ⟨by simpa using h1, h2⟩
  | succ n ih =>
    intro y h1 h2
    rw [Function.iterate_succ_apply, top2]
    have hp : (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    rw [hp] at h1
    exact ih _ (by omega) (by omega)

theorem fieldRep2_bounds (v : Zq) :
    -(2 ^ (31 + 1)) < fieldRep 2 32 v ∧ fieldRep 2 32 v ≤ 0 := by
  have hv := ZMod.val_lt v
  have hq : (q : ℤ) = 4294967197 := rfl
  have hq' : q = 4294967197 := rfl
  have hq2 : ((q / 2 : ℕ) : ℤ) = 2147483598 := rfl
  have hs : ∑ i ∈ range 32, (half 2 - 1) * ((2 : ℕ) : ℤ) ^ i = 0 := by
    have h0 : half 2 - 1 = 0 := rfl
    simp [h0]
  unfold fieldRep
  rw [hs, hq2]
  split_ifs with h
  · have := min_le_left (0 : ℤ) 2147483598
    constructor <;> omega
  · constructor <;> omega

/-- A binary digit of a field scalar is `0` or `-1`. -/
theorem bin_digit (v : Zq) (i : ℕ) :
    digit 2 32 (fieldRep 2 32 v) i = 0 ∨ digit 2 32 (fieldRep 2 32 v) i = -1 := by
  unfold digit
  split_ifs
  · have e : lowDigit 2 ((top 2)^[i] (fieldRep 2 32 v)) =
        ((top 2)^[i] (fieldRep 2 32 v) + 1) % 2 - 1 := rfl
    rw [e]
    omega
  · have h := fieldRep2_bounds v
    have h2 := top2_iter 31 _ h.1 h.2
    have e : (top 2)^[32 - 1] (fieldRep 2 32 v) = (top 2)^[31] (fieldRep 2 32 v) := rfl
    rw [e]
    omega

/-! ### The energy of a cell of `S_2` -/

theorem cells2_mem (s : S2) (n : ℕ) (j : Fin 128) : -8 ≤ cells2 s n j ∧ cells2 s n j ≤ 7 := by
  unfold cells2
  split_ifs with h
  · have := (s ⟨n / 1024, Nat.div_lt_of_lt_mul (Nat.mul_comm 30 1024 ▸ h)⟩
      ⟨n % 1024, Nat.mod_lt _ (by norm_num)⟩ j).isLt
    constructor <;> omega
  · constructor <;> norm_num

theorem pack_energy_le (t : Fin 128 → ℤ) (ht : ∀ j, -8 ≤ t j ∧ t j ≤ 7) :
    ∑ x, pack t x ^ 2 ≤ 14336 := by
  have h := pack128.energy t
  have hle : ∑ j, pack128.w j * ((t j : ℤ) : ℝ) ^ 2 ≤ ∑ j, pack128.w j * 64 :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
      have h3 : |t j| ≤ 8 := abs_le.mpr ⟨(ht j).1, (ht j).2.trans (by norm_num)⟩
      have h1 : t j ^ 2 ≤ 64 := by
        calc t j ^ 2 = |t j| ^ 2 := (sq_abs _).symm
          _ ≤ 8 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
          _ = 64 := by norm_num
      exact_mod_cast h1) (pack128.w_nonneg j)
  rw [← sum_mul, pack128.sum_w] at hle
  have h2 : ((∑ x, pack t x ^ 2 : ℤ) : ℝ) ≤ 14336 := by
    push_cast
    have e : ∑ x, ((pack t x : ℤ) : ℝ) ^ 2 = ∑ x, ((pack128.pack t x : ℤ) : ℝ) ^ 2 :=
      sum_congr rfl fun x _ => by rw [pack128_pack]
    rw [e, h]
    linarith
  exact_mod_cast h2

/-! ### The rows of `S_3` under one position -/

/-- The logical cell of row `r` at position `p` of `S_3`. -/
def rowCell (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (W : Wit 1024 (30 + 300) (384 + 384))
    (p : Fin 512) (r : Fin 12) : Fin 128 → ℤ :=
  cells lay3 bl W (r.val * 512 + p.val)

theorem rowCell_resp (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (W : Wit 1024 (30 + 300) (384 + 384)) (p : Fin 512) (r : Fin 12)
    (h : r.val * 512 + p.val < 3072) (j : Fin 128) :
    rowCell bl W p r j = digit 16 3 (W.y ⟨(r.val * 512 + p.val) / 3, by omega⟩ j)
      ((r.val * 512 + p.val) % 3) := by
  unfold rowCell cells
  rw [dite_eq_left (show r.val * 512 + p.val < 1024 * lay3.dr from h)]
  rfl

theorem rowCell_fld (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (W : Wit 1024 (30 + 300) (384 + 384)) (p : Fin 512) (r : Fin 12)
    (h : 3072 ≤ r.val * 512 + p.val) (h2 : r.val * 512 + p.val < 5712) (j : Fin 128) :
    rowCell bl W p r j = digit 16 8 (fieldRep 16 8
      (W.fld ⟨(r.val * 512 + p.val - 3072) / 8, by omega⟩ j))
      ((r.val * 512 + p.val - 3072) % 8) := by
  have hn : ¬r.val * 512 + p.val < 1024 * 3 := by omega
  have h3 : r.val * 512 + p.val - 1024 * 3 < (30 + 300) * 8 := by omega
  unfold rowCell cells
  rw [dite_eq_right (show ¬r.val * 512 + p.val < 1024 * lay3.dr from hn),
    dite_eq_left (show r.val * 512 + p.val - 1024 * lay3.dr < (30 + 300) * lay3.df from h3)]
  rfl

theorem rowCell_bin (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (W : Wit 1024 (30 + 300) (384 + 384)) (p : Fin 512) (r : Fin 12)
    (h : 5712 ≤ r.val * 512 + p.val) (h2 : r.val * 512 + p.val < 5904) (j : Fin 128) :
    rowCell bl W p r j = digit 2 32 (fieldRep 2 32
      (W.bin (bl (⟨r.val * 512 + p.val - 3072 - 2640, by omega⟩, j)).1))
      (bl (⟨r.val * 512 + p.val - 3072 - 2640, by omega⟩, j)).2.val := by
  have hn : ¬r.val * 512 + p.val < 1024 * 3 := by omega
  have hn3 : ¬r.val * 512 + p.val - 1024 * 3 < (30 + 300) * 8 := by omega
  have h4 : r.val * 512 + p.val - 1024 * 3 - (30 + 300) * 8 < 192 := by omega
  unfold rowCell cells
  rw [dite_eq_right (show ¬r.val * 512 + p.val < 1024 * lay3.dr from hn),
    dite_eq_right (show ¬r.val * 512 + p.val - 1024 * lay3.dr < (30 + 300) * lay3.df from hn3),
    dite_eq_left (show r.val * 512 + p.val - 1024 * lay3.dr - (30 + 300) * lay3.df < 192
      from h4)]
  rfl

theorem rowCell_zero (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (W : Wit 1024 (30 + 300) (384 + 384)) (p : Fin 512) (r : Fin 12)
    (h : 5904 ≤ r.val * 512 + p.val) (j : Fin 128) : rowCell bl W p r j = 0 := by
  have hn : ¬r.val * 512 + p.val < 1024 * 3 := by omega
  have hn3 : ¬r.val * 512 + p.val - 1024 * 3 < (30 + 300) * 8 := by omega
  have h5 : 192 ≤ r.val * 512 + p.val - 3072 - 2640 := by omega
  have hn4 : ¬r.val * 512 + p.val - 1024 * 3 - (30 + 300) * 8 < 192 := Nat.not_lt.mpr h5
  unfold rowCell cells
  rw [dite_eq_right (show ¬r.val * 512 + p.val < 1024 * lay3.dr from hn),
    dite_eq_right (show ¬r.val * 512 + p.val - 1024 * lay3.dr < (30 + 300) * lay3.df from hn3),
    dite_eq_right (show ¬r.val * 512 + p.val - 1024 * lay3.dr - (30 + 300) * lay3.df < 192
      from hn4)]

theorem rv_eq (k : Fin 128) (m l : Fin 128 → ℤ) : rv k m l = nega m (pack l) k := by
  unfold rv
  rw [show pack128.pack l = pack l from funext fun x => pack128_pack l x]

/-- The tested value of L3 as a sum over the twelve rows. -/
theorem y3_rows (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (W : Wit 1024 (30 + 300) (384 + 384))
    (a : (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32)) (p : Fin 512) (k : Fin 128) :
    y3 bl W a p k = ∑ r : Fin 12, rv k (mask31 (a.1 r).val) (rowCell bl W p r) +
      (((a.2 p k).val : ℤ) - 16) := by
  have e : ∀ r : Fin 12,
      negMul (mask31 (a.1 r).val) (pack (cells lay3 bl W (r.val * 512 + p.val))) k =
        rv k (mask31 (a.1 r).val) (rowCell bl W p r) := fun r => by
    rw [negMul_eq_nega, rv_eq]
    rfl
  unfold y3 foldZ
  rw [sum_congr rfl fun r _ => e r]

/-- The response coefficients of an element of `S_3` from the L2 masks. -/
def z2 (s : S2) (c : Fin 30 → Fin (2 ^ 129)) (e : Fin 1024) (j : Fin 128) : ℤ :=
  ∑ r : Fin 30, nega (mask31 (c r).val) (pack (cells2 s (r.val * 1024 + e.val))) j

theorem y2_eq (s : S2) (a : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256))
    (e : Fin 1024) (j : Fin 128) : y2 s a e j = z2 s a.1 e j + (((a.2 e j).val : ℤ) - 136) := by
  unfold y2 foldZ z2
  simp only [negMul_eq_nega]

end L3Row
