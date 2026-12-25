import L3Prelude
import part1_masks
import part2_law
import part3_core
import part4_layout

/-! ## The coupled fold of the model and `NormLaw (z3 bl3 s)` -/

open Finset

open scoped Classical

noncomputable section

namespace AkitaOffset

namespace L3

open OffsetDigit Chain Chain.FinProb C1 L4

/-! ### The coupled history -/

/-- What the coupled fold reads besides the L3 challenge and the digit codes: the L2 challenge
and the binary scalars of the two keys. -/
abbrev G2 : Type := (Fin 30 → Fin (2 ^ 129)) × ((Fin 384 → Zq) × (Fin 384 → Zq))

/-- The coupled history `H'`: the L3 challenge, `G2`, and one uniform base-16 code for every
coefficient of every digit cell. -/
abbrev Hc : Type := ((Fin 12 → Fin (2 ^ 129)) × G2) × (Cx × Fin 128 → Fin 16)

/-- The binary scalars of `S_3` in the order of `mkWit`. -/
def binOf (b : (Fin 384 → Zq) × (Fin 384 → Zq)) (v : Fin (384 + 384)) : Zq :=
  if h : v.val < 384 then b.1 ⟨v.val, h⟩ else b.2 ⟨v.val - 384, by omega⟩

/-- The binary and zero cells of `S_3`. -/
def binC (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (b : (Fin 384 → Zq) × (Fin 384 → Zq)) (n : ℕ) (j : Fin 128) : ℤ :=
  cells lay3 bl (⟨fun _ _ => 0, fun _ _ => 0, binOf b⟩ : Wit 1024 (30 + 300) (384 + 384)) n j

/-- The L2 fold `z_2`. -/
def z2f (s : S2) (m2 : Fin 30 → Fin (2 ^ 129)) (p : Fin 1024) (j : Fin 128) : ℤ :=
  foldZ (fun r => mask31 (m2 r).val) (cells2 s) p j

/-- The cells of the coupled `S_3`: digit cells hold the codes, top-digit cells the function
`tau` of `z_2` and the two codes below, the others the binary digits or zero. -/
def cellsC (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (g : G2)
    (x : Cx × Fin 128 → Fin 16) (n : ℕ) (j : Fin 128) : ℤ :=
  if n < 3072 ∧ n % 3 = 2 then
    tau (z2f s g.1 ⟨n / 3 % 1024, Nat.mod_lt _ (by norm_num)⟩ j)
      (x (Sum.inl (⟨n / 3 % 1024, Nat.mod_lt _ (by norm_num)⟩, 0), j))
      (x (Sum.inl (⟨n / 3 % 1024, Nat.mod_lt _ (by norm_num)⟩, 1), j))
  else if h : ∃ t : Cx, cellOf t = n then ((x (h.choose, j)).val : ℤ) - 8
  else binC bl g.2 n j

/-- The coupled fold `z'`. -/
def zc (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Hc) (i : I3) : ℤ :=
  foldZ (fun r => mask31 (p.1.1 r).val) (cellsC bl s p.1.2 p.2) i.1 i.2

section Cells

variable (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (g : G2)
  (x : Cx × Fin 128 → Fin 16) (j : Fin 128)

theorem cellsC_xi (t : Cx) : cellsC bl s g x (cellOf t) j = ((x (t, j)).val : ℤ) - 8 := by
  unfold cellsC
  split_ifs with a b
  · exact absurd a (not_top_cellOf t)
  · rw [cellOf_injective b.choose_spec]
  · exact absurd ⟨t, rfl⟩ b

theorem cellsC_top (m : Fin 1024) :
    cellsC bl s g x (m.val * 3 + 2) j
      = tau (z2f s g.1 m j) (x (Sum.inl (m, 0), j)) (x (Sum.inl (m, 1), j)) := by
  have hm := m.isLt
  have hc : m.val * 3 + 2 < 3072 ∧ (m.val * 3 + 2) % 3 = 2 := ⟨by omega, by omega⟩
  have h1 : (m.val * 3 + 2) / 3 % 1024 = m.val := by omega
  simp only [cellsC, hc, and_self, ↓reduceIte, h1, Fin.eta]

theorem cellsC_rest {n : ℕ} (h : 5712 ≤ n) : cellsC bl s g x n j = binC bl g.2 n j := by
  unfold cellsC
  split_ifs with a b
  · exact absurd a.1 (by omega)
  · obtain ⟨t, rfl⟩ := b
    exact absurd (cellOf_lt t) (by omega)
  · rfl

theorem binC_sq (b : (Fin 384 → Zq) × (Fin 384 → Zq)) {n : ℕ} (hn : 5712 ≤ n) :
    binC bl b n j ^ 2 ≤ 1 := by
  unfold binC cells
  split_ifs with a b c
  · exact absurd a (by simp only [lay3]; omega)
  · exact absurd b (by simp only [lay3]; omega)
  · exact bin_digit_sq _ _
  · norm_num

theorem binC_zero (b : (Fin 384 → Zq) × (Fin 384 → Zq)) {n : ℕ} (hn : 5904 ≤ n) :
    binC bl b n j = 0 := by
  unfold binC cells
  split_ifs with a b c
  · exact absurd a (by simp only [lay3]; omega)
  · exact absurd b (by simp only [lay3]; omega)
  · exact absurd c (by simp only [lay3]; omega)
  · rfl

end Cells

/-! ### The cells of the model's `S_3` -/

section Cells3

variable (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (S : Wit 1024 (30 + 300) (384 + 384))

theorem cells3_resp (m : Fin 1024) (d : ℕ) (hd : d < 3) (k : Fin 128) :
    cells lay3 bl S (m.val * 3 + d) k = digit 16 3 (S.y m k) d := by
  have hp := m.isLt
  have h0 : m.val * 3 + d < 1024 * 3 := by omega
  have h1 : (m.val * 3 + d) / 3 = m.val := by omega
  have h2 : (m.val * 3 + d) % 3 = d := by omega
  simp only [cells, lay3, h0, ↓reduceDIte, h1, h2, Fin.eta]

theorem cells3_field (f : Fin (30 + 300)) (d : ℕ) (hd : d < 8) (k : Fin 128) :
    cells lay3 bl S (1024 * 3 + (f.val * 8 + d)) k
      = digit 16 8 (fieldRep 16 8 (S.fld f k)) d := by
  have hf := f.isLt
  have h0 : ¬ 1024 * 3 + (f.val * 8 + d) < 1024 * 3 := by omega
  have h0' : 1024 * 3 + (f.val * 8 + d) - 1024 * 3 < (30 + 300) * 8 := by omega
  have h1 : (1024 * 3 + (f.val * 8 + d) - 1024 * 3) / 8 = f.val := by omega
  have h2 : (1024 * 3 + (f.val * 8 + d) - 1024 * 3) % 8 = d := by omega
  simp only [cells, lay3, h0, h0', ↓reduceDIte, h1, h2, Fin.eta]

theorem cells3_rest (S' : Wit 1024 (30 + 300) (384 + 384)) (hb : S.bin = S'.bin) {n : ℕ}
    (hn : 5712 ≤ n) (k : Fin 128) : cells lay3 bl S n k = cells lay3 bl S' n k := by
  unfold cells
  split_ifs with a b c
  · exact absurd a (by simp only [lay3]; omega)
  · exact absurd b (by simp only [lay3]; omega)
  · rw [hb]
  · rfl

end Cells3

/-! ### The embedding of the real history (Step 4) -/

/-- The digit codes of the real `S_3`. -/
def PhiX (s : S2) (c : Offs 300 384 × Offs 30 384) (a : At 2) (i : Cx × Fin 128) : Fin 16 :=
  match i.1 with
  | Sum.inl md =>
    code (if md.2.val = 0 then y2 s a md.1 i.2 + 136 else (y2 s a md.1 i.2 + 136) / 16)
  | Sum.inr fi => FieldDigits.enc16 ((mkWit (y2 s a) c).fld fi.1 i.2) fi.2

/-- The embedding of the real history in the coupled one. -/
def Phi (s : S2) (h : H3) : Hc :=
  ((h.2, (h.1.2.1, (h.1.1.1.2, h.1.1.2.2))), PhiX s h.1.1 h.1.2)

theorem mkWit_y {nR nT nE nB : ℕ} (y : Fin nR → Fin 128 → ℤ) (c : Offs nT nB × Offs nE nB) :
    (mkWit y c).y = y := rfl

theorem mkWit_bin (y : Fin 1024 → Fin 128 → ℤ) (c : Offs 300 384 × Offs 30 384) :
    (mkWit y c).bin = binOf (c.1.2, c.2.2) := rfl

theorem binC_eq (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (S : Wit 1024 (30 + 300) (384 + 384)) (b : (Fin 384 → Zq) × (Fin 384 → Zq))
    (hb : S.bin = binOf b) {n : ℕ} (hn : 5712 ≤ n) (k : Fin 128) :
    cells lay3 bl S n k = binC bl b n k := by
  unfold binC
  exact cells3_rest bl S _ hb hn k

theorem digit3_low (y : ℤ) : digit 16 3 y 0 = lowDigit 16 y := rfl

theorem digit3_mid (y : ℤ) : digit 16 3 y 1 = lowDigit 16 (top 16 y) := rfl

theorem digit3_top (y : ℤ) : digit 16 3 y 2 = top 16 (top 16 y) := rfl

theorem PhiX_low (s : S2) (c : Offs 300 384 × Offs 30 384) (a : At 2) (m : Fin 1024) (d : Fin 2)
    (j : Fin 128) (hd : d.val = 0) :
    PhiX s c a (Sum.inl (m, d), j) = code (y2 s a m j + 136) := by
  show code (if d.val = 0 then _ else _) = _
  rw [ite_eq_left hd]

theorem PhiX_mid (s : S2) (c : Offs 300 384 × Offs 30 384) (a : At 2) (m : Fin 1024) (d : Fin 2)
    (j : Fin 128) (hd : d.val = 1) :
    PhiX s c a (Sum.inl (m, d), j) = code ((y2 s a m j + 136) / 16) := by
  show code (if d.val = 0 then _ else _) = _
  rw [ite_eq_right (by omega)]

theorem PhiX_fld (s : S2) (c : Offs 300 384 × Offs 30 384) (a : At 2) (f : Fin (30 + 300))
    (i : Fin 8) (j : Fin 128) :
    PhiX s c a (Sum.inr (f, i), j) = FieldDigits.enc16 ((mkWit (y2 s a) c).fld f j) i := rfl

theorem y2_eq (s : S2) (a : At 2) (m : Fin 1024) (j : Fin 128) :
    y2 s a m j = z2f s a.1 m j + (((a.2 m j).val : ℤ) - 136) := rfl

theorem cells_eq (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2)
    (c : Offs 300 384 × Offs 30 384) (a : At 2) (n : ℕ) (j : Fin 128) :
    cells lay3 bl (mkWit (y2 s a) c) n j
      = cellsC bl s (a.1, (c.1.2, c.2.2)) (PhiX s c a) n j := by
  rcases trich n with ⟨h1, h2⟩ | ⟨t, rfl⟩ | h5
  · obtain ⟨m, rfl⟩ : ∃ m : Fin 1024, n = m.val * 3 + 2 :=
      ⟨⟨n / 3, by omega⟩, by simp only; omega⟩
    rw [cells3_resp _ _ m 2 (by norm_num), cellsC_top, mkWit_y, digit3_top,
      PhiX_low s c a m 0 j rfl, PhiX_mid s c a m 1 j rfl, y2_eq]
    have hu := (a.2 m j).isLt
    exact top2_16 (z2f s a.1 m j) ((a.2 m j).val : ℤ) (by omega) (by omega)
  · rw [cellsC_xi]
    rcases t with ⟨m, d⟩ | ⟨f, i⟩
    · have hd := d.isLt
      have e : cellOf (Sum.inl (m, d)) = m.val * 3 + d.val := by
        simp only [cellOf]
        omega
      rw [e, cells3_resp _ _ m d.val (by omega), mkWit_y]
      have hd01 : d.val = 0 ∨ d.val = 1 := by omega
      rcases hd01 with h0 | h0
      · rw [PhiX_low s c a m d j h0, h0, digit3_low]
        exact low16 _
      · rw [PhiX_mid s c a m d j h0, h0, digit3_mid]
        exact mid16 _
    · have hi := i.isLt
      have e : cellOf (Sum.inr (f, i)) = 1024 * 3 + (f.val * 8 + i.val) := by
        simp only [cellOf]
        omega
      rw [e, cells3_field _ _ f i.val hi, PhiX_fld]
      exact (FieldDigits.digit_enc16 _ i).symm
  · rw [cellsC_rest _ _ _ _ _ h5]
    exact binC_eq bl _ _ (mkWit_bin _ c) h5 j

theorem z3_eq (bl3 : BinLay) (s : S2) (h : H3) : z3 bl3 s h = zc bl3 s (Phi s h) := by
  funext i
  have e : cells lay3 bl3 (mkWit (y2 s h.1.2) h.1.1)
      = cellsC bl3 s (h.1.2.1, (h.1.1.1.2, h.1.1.2.2)) (PhiX s h.1.1 h.1.2) :=
    funext fun n => funext fun j => cells_eq bl3 s h.1.1 h.1.2 n j
  unfold z3 zc
  rw [e]
  rfl

theorem Phi_injective (s : S2) : Function.Injective (Phi s) := by
  rintro ⟨⟨⟨⟨t1, b1⟩, ⟨e1, b2⟩⟩, ⟨m2, u⟩⟩, m3⟩ ⟨⟨⟨⟨t1', b1'⟩, ⟨e1', b2'⟩⟩, ⟨m2', u'⟩⟩, m3'⟩ heq
  simp only [Phi, Prod.mk.injEq] at heq
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, hx⟩ := heq
  have hu : u = u' := funext fun m => funext fun j => by
    have h0 : code (y2 s (m2, u) m j + 136) = code (y2 s (m2, u') m j + 136) :=
      congrFun hx (Sum.inl (m, 0), j)
    have h1 : code ((y2 s (m2, u) m j + 136) / 16) = code ((y2 s (m2, u') m j + 136) / 16) :=
      congrFun hx (Sum.inl (m, 1), j)
    have h := code_pair h0 h1
    have e := y2_eq s (m2, u) m j
    have e' := y2_eq s (m2, u') m j
    have a := (u m j).isLt
    have a' := (u' m j).isLt
    simp only at e e'
    exact Fin.ext (by omega)
  subst hu
  have hfld : ∀ (f : Fin (30 + 300)) (j : Fin 128),
      (mkWit (y2 s (m2, u)) ((t1, b1), (e1, b2))).fld f j
        = (mkWit (y2 s (m2, u)) ((t1', b1), (e1', b2))).fld f j := fun f j =>
    FieldDigits.enc16_injective (funext fun i => congrFun hx (Sum.inr (f, i), j))
  have he : e1 = e1' := funext fun f => funext fun j => by
    have h := hfld (Fin.castAdd 300 f) j
    simpa [mkWit] using h
  have ht : t1 = t1' := funext fun f => funext fun j => by
    have h := hfld (Fin.natAdd 30 f) j
    simpa [mkWit] using h
  rw [he, ht]

/-! ### Cardinalities -/

theorem card_key :
    (Fintype.card H3 : ℝ) * ((2 : ℝ) ^ 32) ^ 42240 = ((q : ℕ) : ℝ) ^ 42240 * (Fintype.card Hc : ℝ) := by
  have e3 : Fintype.card H3 = Fintype.card
      (((((Fin 300 → Fin 128 → Zq) × (Fin 384 → Zq)) × ((Fin 30 → Fin 128 → Zq) × (Fin 384 → Zq)))
        × ((Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)))
        × (Fin 12 → Fin (2 ^ 129))) := rfl
  rw [e3]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, ZMod.card,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (256 : ℝ) = 2 ^ 8 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num]
  generalize (2 : ℝ) = t
  generalize ((q : ℕ) : ℝ) = Q
  ring

theorem tv_card : 1 - (Fintype.card H3 : ℝ) / Fintype.card Hc ≤ 42240 * 99 / 2 ^ 32 := by
  have hpos : (0 : ℝ) < Fintype.card Hc := by exact_mod_cast Fintype.card_pos
  have hT : ((2 : ℝ) ^ 32) ^ 42240 ≠ 0 := by positivity
  have hr : (Fintype.card H3 : ℝ) / Fintype.card Hc = (((q : ℕ) : ℝ) / 2 ^ 32) ^ 42240 := by
    rw [div_pow, div_eq_div_iff hpos.ne' hT]
    exact card_key
  rw [hr]
  exact tv_bound _ (by norm_num [q])

/-! ### The decomposition of the coupled fold -/

/-- The centered digit of cell `n`, zero when `n` is not a digit cell. -/
def celXi (x : Cx × Fin 128 → Fin 16) (n : ℕ) (j : Fin 128) : ℝ :=
  ∑ t : Cx, if cellOf t = n then xi (x (t, j)) else 0

theorem celXi_cell (x : Cx × Fin 128 → Fin 16) (t : Cx) (j : Fin 128) :
    celXi x (cellOf t) j = xi (x (t, j)) := by
  unfold celXi
  rw [Fintype.sum_eq_single t]
  · rw [ite_eq_left rfl]
  · intro t' h
    rw [ite_eq_right fun e => h (cellOf_injective e)]

theorem celXi_none (x : Cx × Fin 128 → Fin 16) {n : ℕ} (h : ¬ ∃ t, cellOf t = n) (j : Fin 128) :
    celXi x n j = 0 := by
  unfold celXi
  exact sum_eq_zero fun t _ => by rw [ite_eq_right fun e => h ⟨t, e⟩]

/-- The content of cell `(r, e)` besides its centered digit. -/
def Mn (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (g : G2)
    (x : Cx × Fin 128 → Fin 16) (r : Fin 12) (e : Fin 512) (j : Fin 128) : ℝ :=
  ((cellsC bl s g x (r.val * 512 + e.val) j : ℤ) : ℝ) - celXi x (r.val * 512 + e.val) j

section MnFacts

variable (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (g : G2)
  (x : Cx × Fin 128 → Fin 16) (r : Fin 12) (e : Fin 512) (j : Fin 128)

theorem Mn_xi {t : Cx} (ht : cellOf t = r.val * 512 + e.val) : Mn bl s g x r e j = -1 / 2 := by
  unfold Mn
  rw [← ht, cellsC_xi, celXi_cell]
  unfold xi
  push_cast
  ring

theorem Mn_top {m : Fin 1024} (hm : r.val * 512 + e.val = m.val * 3 + 2) :
    Mn bl s g x r e j
      = ((tau (z2f s g.1 m j) (x (Sum.inl (m, 0), j)) (x (Sum.inl (m, 1), j)) : ℤ) : ℝ) := by
  have hmm := m.isLt
  have hno : ¬ ∃ t, cellOf t = m.val * 3 + 2 := by
    rintro ⟨t, ht⟩
    exact not_top_cellOf t (by rw [ht]; constructor <;> omega)
  unfold Mn
  rw [hm, cellsC_top, celXi_none x hno, sub_zero]

theorem Mn_rest (h : 5712 ≤ r.val * 512 + e.val) :
    Mn bl s g x r e j = ((binC bl g.2 (r.val * 512 + e.val) j : ℤ) : ℝ) := by
  have hno : ¬ ∃ t, cellOf t = r.val * 512 + e.val := by
    rintro ⟨t, ht⟩
    exact absurd (cellOf_lt t) (by omega)
  unfold Mn
  rw [cellsC_rest _ _ _ _ _ h, celXi_none x hno, sub_zero]

end MnFacts

/-- Step 5c: `M_{r,e}` reads only the digit codes of the columns that `Rd e` allows. -/
theorem hMC (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (g : G2) (e : Fin 512)
    (l : Cx × Fin 128) (hl : ¬ Rd e (colC l.1)) (x : Cx × Fin 128 → Fin 16) (d : Fin 16)
    (r : Fin 12) (j : Fin 128) :
    Mn bl s g (Function.update x l d) r e j = Mn bl s g x r e j := by
  have he := e.isLt
  rcases trich (r.val * 512 + e.val) with ⟨h1, h2⟩ | ⟨t, ht⟩ | h5
  · obtain ⟨m, hm⟩ : ∃ m : Fin 1024, r.val * 512 + e.val = m.val * 3 + 2 :=
      ⟨⟨(r.val * 512 + e.val) / 3, by omega⟩, by simp only; omega⟩
    have hne : ∀ i : Fin 2, (Sum.inl (m, i), j) ≠ l := by
      intro i hi
      apply hl
      rw [← hi]
      have hi01 : i.val = 0 ∨ i.val = 1 := by omega
      unfold Rd
      rcases hi01 with h0 | h0
      · right
        simp only [colC, cellOf, h0]
        omega
      · left
        simp only [colC, cellOf, h0]
        omega
    rw [Mn_top bl s g _ r e j hm, Mn_top bl s g _ r e j hm, Function.update_of_ne (hne 0),
      Function.update_of_ne (hne 1)]
  · rw [Mn_xi bl s g _ r e j ht, Mn_xi bl s g _ r e j ht]
  · rw [Mn_rest bl s g _ r e j h5, Mn_rest bl s g _ r e j h5]

theorem tm_eq (γ1 : Fin 12 → Fin (2 ^ 129)) (x : Cx × Fin 128 → Fin 16) (e : Fin 512)
    (k : Fin 128) :
    ∑ r : Fin 12, ∑ j : Fin 128, (Lm (mk (γ1 r)) k j : ℝ) * celXi x (r.val * 512 + e.val) j
      = ∑ i : Cx × Fin 128,
          if colC i.1 = e then (Lm (mk (γ1 (rowC i.1))) k i.2 : ℝ) * xi (x i) else 0 := by
  rw [Fintype.sum_prod_type]
  unfold celXi
  simp only [mul_sum]
  calc ∑ r : Fin 12, ∑ j : Fin 128, ∑ t : Cx, (Lm (mk (γ1 r)) k j : ℝ)
          * (if cellOf t = r.val * 512 + e.val then xi (x (t, j)) else 0)
      = ∑ r : Fin 12, ∑ t : Cx, ∑ j : Fin 128, (Lm (mk (γ1 r)) k j : ℝ)
          * (if cellOf t = r.val * 512 + e.val then xi (x (t, j)) else 0) :=
        sum_congr rfl fun r _ => sum_comm
    _ = ∑ t : Cx, ∑ r : Fin 12, ∑ j : Fin 128, (Lm (mk (γ1 r)) k j : ℝ)
          * (if cellOf t = r.val * 512 + e.val then xi (x (t, j)) else 0) := sum_comm
    _ = ∑ t : Cx, ∑ j : Fin 128, ∑ r : Fin 12, (Lm (mk (γ1 r)) k j : ℝ)
          * (if cellOf t = r.val * 512 + e.val then xi (x (t, j)) else 0) :=
        sum_congr rfl fun t _ => sum_comm
    _ = ∑ t : Cx, ∑ j : Fin 128,
          if colC t = e then (Lm (mk (γ1 (rowC t))) k j : ℝ) * xi (x (t, j)) else 0 := by
        refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
        by_cases hc : colC t = e
        · rw [ite_eq_left hc, Fintype.sum_eq_single (rowC t)]
          · rw [ite_eq_left ((cell_iff t _ e).2 ⟨rfl, hc⟩)]
          · intro r hr
            rw [ite_eq_right fun h => hr ((cell_iff t r e).1 h).1.symm, mul_zero]
        · rw [ite_eq_right hc]
          exact sum_eq_zero fun r _ => by
            rw [ite_eq_right fun h => hc ((cell_iff t r e).1 h).2, mul_zero]

theorem zc_cast (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Hc)
    (e : Fin 512) (k : Fin 128) :
    ((zc bl s p (e, k) : ℤ) : ℝ) = Tm rowC colC p.1 p.2 e k + bm (Mn bl s) p.1 p.2 e k := by
  have h0 : zc bl s p (e, k)
      = ∑ r : Fin 12, ∑ j : Fin 128,
          Lm (mk (p.1.1 r)) k j * cellsC bl s p.1.2 p.2 (r.val * 512 + e.val) j := by
    unfold zc foldZ
    exact sum_congr rfl fun r _ => negMul_pack _ _ _
  have hc : ∀ (r : Fin 12) (j : Fin 128),
      ((cellsC bl s p.1.2 p.2 (r.val * 512 + e.val) j : ℤ) : ℝ)
        = celXi p.2 (r.val * 512 + e.val) j + Mn bl s p.1.2 p.2 r e j := fun r j => by
    unfold Mn
    ring
  rw [h0]
  push_cast
  simp only [hc, mul_add, sum_add_distrib]
  rw [tm_eq]
  rfl

theorem zc_norm (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Hc) :
    ∑ i : I3, wL i.2 * ((zc bl s p i : ℤ) : ℝ) ^ 2
      = ∑ e, ∑ k, wL k * (Tm rowC colC p.1 p.2 e k + bm (Mn bl s) p.1 p.2 e k) ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => sum_congr rfl fun k _ => ?_
  rw [← zc_cast]

/-! ### Step 5d: the energy of the non-digit content -/

/-- The law of `G2`. -/
def Lam2 : FinProb G2 :=
  (pi fun _ : Fin 30 => Mk).prod fun _ => uniform ((Fin 384 → Zq) × (Fin 384 → Zq))

/-- The bound on the weighted energy of `M_{r,e}` by the kind of the cell. -/
def cv (κ : Fin 4) : ℝ :=
  if κ = 0 then 56 else if κ = 1 then 224 * (105744.4398224 / 65536 + 1 / 4)
  else if κ = 2 then 224 else 0

theorem cells2_mem (s : S2) (n : ℕ) (j : Fin 128) : -8 ≤ cells2 s n j ∧ cells2 s n j ≤ 7 := by
  unfold cells2
  split_ifs with h
  · have := (s ⟨n / 1024, Nat.div_lt_of_lt_mul (Nat.mul_comm 30 1024 ▸ h)⟩
      ⟨n % 1024, Nat.mod_lt _ (by norm_num)⟩ j).isLt
    constructor <;> omega
  · constructor <;> norm_num

/-- `E z_2² ≤ 105,744.4398224` (`completeness.md` Lemma 7.3) under the law of `G2`. -/
theorem z2_sq (s : S2) (m : Fin 1024) (j : Fin 128) :
    Lam2.E (fun g => ((z2f s g.1 m j : ℤ) : ℝ) ^ 2) ≤ 105744.4398224 := by
  unfold Lam2
  rw [E_prod]
  simp only [E_const]
  have h := fold_sq_le j (fun r : Fin 30 => cells2 s (r.val * 1024 + m.val))
    (fun r j' => cells2_mem s _ j')
  rw [Fintype.card_fin] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by norm_num)))
  rfl

theorem top_cell (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (r : Fin 12)
    (e : Fin 512) {m : Fin 1024} (hm : r.val * 512 + e.val = m.val * 3 + 2) :
    (Lam2.prod fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
        (fun p => ∑ j, wL j * Mn bl s p.1 p.2 r e j ^ 2)
      ≤ 224 * (105744.4398224 / 65536 + 1 / 4) := by
  rw [E_sum]
  calc ∑ j, (Lam2.prod fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
          (fun p => wL j * Mn bl s p.1 p.2 r e j ^ 2)
      ≤ ∑ j, wL j * (105744.4398224 / 65536 + 1 / 4) := sum_le_sum fun j _ => ?_
    _ = 224 * (105744.4398224 / 65536 + 1 / 4) := by rw [← sum_mul, sum_wL]
  rw [E_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (wL_nonneg j)
  rw [E_prod]
  have hne : (Sum.inl (m, (0 : Fin 2)), j) ≠ ((Sum.inl (m, (1 : Fin 2)), j) : Cx × Fin 128) := by
    intro h
    have h' := Sum.inl.inj (Prod.mk.inj h).1
    exact absurd (Prod.mk.inj h').2 (by decide)
  have hin : ∀ g : G2, (pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
        (fun x => Mn bl s g x r e j ^ 2)
      ≤ ((z2f s g.1 m j : ℤ) : ℝ) ^ 2 / 65536 + 1 / 4 := by
    intro g
    simp only [Mn_top bl s g _ r e j hm]
    exact tau_mean hne (z2f s g.1 m j)
  refine (E_mono _ hin).trans ?_
  have hfun : (fun g : G2 => ((z2f s g.1 m j : ℤ) : ℝ) ^ 2 / 65536 + 1 / 4)
      = fun g => 1 / 65536 * ((z2f s g.1 m j : ℤ) : ℝ) ^ 2 + 1 / 4 := by
    funext g
    ring
  rw [hfun, E_add, E_const_mul, E_const]
  have := z2_sq s m j
  linarith

theorem cell_le (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (r : Fin 12)
    (e : Fin 512) :
    (Lam2.prod fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
        (fun p => ∑ j, wL j * Mn bl s p.1 p.2 r e j ^ 2)
      ≤ cv (kind (r.val * 512 + e.val)) := by
  rcases trich (r.val * 512 + e.val) with ⟨h1, h2⟩ | ⟨t, ht⟩ | h5
  · obtain ⟨m, hm⟩ : ∃ m : Fin 1024, r.val * 512 + e.val = m.val * 3 + 2 :=
      ⟨⟨(r.val * 512 + e.val) / 3, by omega⟩, by simp only; omega⟩
    rw [kind_top h1 h2]
    exact (top_cell bl s r e hm).trans (le_of_eq (by norm_num [cv]))
  · rw [← ht, kind_cellOf]
    refine E_le_of_le _ fun p => ?_
    simp only [Mn_xi bl s p.1 p.2 r e _ ht]
    rw [← sum_mul, sum_wL]
    norm_num [cv]
  · by_cases h6 : r.val * 512 + e.val < 5904
    · rw [kind_bin h5 h6]
      refine E_le_of_le _ fun p => ?_
      simp only [Mn_rest bl s p.1 p.2 r e _ h5]
      calc ∑ j, wL j * ((binC bl p.1.2 (r.val * 512 + e.val) j : ℤ) : ℝ) ^ 2
          ≤ ∑ j, wL j * 1 := sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (by exact_mod_cast binC_sq bl j p.1.2 h5) (wL_nonneg j)
        _ = cv 2 := by
            simp only [mul_one, sum_wL]
            norm_num [cv]
    · have h7 : 5904 ≤ r.val * 512 + e.val := by omega
      rw [kind_zero h7]
      refine E_le_of_le _ fun p => ?_
      have hz : ∀ j, Mn bl s p.1 p.2 r e j = 0 := fun j => by
        rw [Mn_rest bl s p.1 p.2 r e j h5, binC_zero bl j p.1.2 h7, Int.cast_zero]
      simp only [hz]
      norm_num [cv]

/-- The number of cells of kind `κ` in fold column `e`. -/
def kc (κ : Fin 4) (e : Fin 512) : ℕ :=
  #(univ.filter fun r : Fin 12 => kind (r.val * 512 + e.val) = κ)

theorem kc_sum0 : ∑ e : Fin 512, kc 0 e = 4688 := by decide +kernel

theorem kc_sum1 : ∑ e : Fin 512, kc 1 e = 1024 := by decide +kernel

theorem kc_sum2 : ∑ e : Fin 512, kc 2 e = 192 := by decide +kernel

theorem hSC (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) :
    (Lam2.prod fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
        (fun p => ∑ e, ∑ r, ∑ j, wL j * Mn bl s p.1 p.2 r e j ^ 2)
      ≤ 262528 + 229376 * (105744.4398224 / 65536 + 1 / 4) + 43008 := by
  refine (le_of_eq (E_sum _ (fun (e : Fin 512) (p : G2 × (Cx × Fin 128 → Fin 16)) =>
    ∑ r, ∑ j, wL j * Mn bl s p.1 p.2 r e j ^ 2))).trans ?_
  calc ∑ e : Fin 512, (Lam2.prod fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)).E
          (fun p => ∑ r, ∑ j, wL j * Mn bl s p.1 p.2 r e j ^ 2)
      ≤ ∑ e : Fin 512, ∑ r : Fin 12, cv (kind (r.val * 512 + e.val)) :=
        sum_le_sum fun e _ =>
          (le_of_eq (E_sum _ (fun (r : Fin 12) (p : G2 × (Cx × Fin 128 → Fin 16)) =>
            ∑ j, wL j * Mn bl s p.1 p.2 r e j ^ 2))).trans
            (sum_le_sum fun r _ => cell_le bl s r e)
    _ = ∑ e : Fin 512, ∑ κ : Fin 4, (kc κ e : ℝ) * cv κ :=
        sum_congr rfl fun e _ => sum_fiber (fun r : Fin 12 => kind (r.val * 512 + e.val)) cv
    _ = ∑ κ : Fin 4, ((∑ e : Fin 512, kc κ e : ℕ) : ℝ) * cv κ := by
        rw [sum_comm]
        refine sum_congr rfl fun κ _ => ?_
        rw [Nat.cast_sum, sum_mul]
    _ = 262528 + 229376 * (105744.4398224 / 65536 + 1 / 4) + 43008 := by
        have c0 : cv 0 = 56 := by norm_num [cv]
        have c1 : cv 1 = 224 * (105744.4398224 / 65536 + 1 / 4) := by norm_num [cv]
        have c2 : cv 2 = 224 := by norm_num [cv]
        have c3 : cv 3 = 0 := by norm_num [cv]
        rw [Fin.sum_univ_four, kc_sum0, kc_sum1, kc_sum2, c0, c1, c2, c3, mul_zero]
        norm_num

/-! ### Steps 4 and 5 for the model's L3 fold -/

/-- The coupled law: every coordinate of `Hc` uniform and independent. -/
def muC : FinProb Hc :=
  ((pi fun _ : Fin 12 => Mk).prod fun _ => Lam2).prod
    fun _ => pi fun _ : Cx × Fin 128 => uniform (Fin 16)

theorem muC_uniform : muC = uniform Hc := by
  unfold muC Lam2 Mk
  simp only [pi_eq_piD, piD_uniform, prod_uniform]

/-- **Lemma 5.4, Steps 4 and 5, on the model.** For every binary layout and every legal `S_2`,
the L3 fold `z_3` is within total variation `42,240 · 99 / 2^32` of a fold `z'` with
`‖z'‖²_w = 1,210,582,240 + X + Qr`, `E X = 0`, `‖X‖_2 ≤ 7,418,961.03 + 25,524,876.71`, `Qr ≥ 0`
and `E Qr ≤ 39,879,985.98`. -/
theorem normLaw_z3 (bl3 : BinLay) (s : S2) : NormLaw (z3 bl3 s) := by
  obtain ⟨X, Qr, hN, hQ0, hX0, hX2, hQ⟩ := core rowC colC (Mn bl3 s) Lam2 card_Cx count_le hmC
    hinjC Rd hirrC hnC (hMC bl3 s) (hSC bl3 s)
  refine ⟨Hc, inferInstance, muC, zc bl3 s, X, Qr, ?_, ?_, hQ0, hX0, hX2, hQ⟩
  · intro f hf0 hf1
    rw [muC_uniform]
    have h1 : (uniform H3).E (fun h => f (z3 bl3 s h))
        = (uniform H3).E (fun h => (fun p => f (zc bl3 s p)) (Phi s h)) := by
      simp only [z3_eq]
    rw [h1]
    refine (coupling_inj (Phi s) (Phi_injective s) (fun p => f (zc bl3 s p)) (fun p => hf0 _)
      (fun p => hf1 _)).trans ?_
    have := tv_card
    linarith
  · intro p
    rw [zc_norm]
    exact hN p

/-- **Row T_4in** (`completeness-v2.md` Lemma 5.4): `Pr[𝔈_4] ≤ 0.089525291961` for every
`E*_4 ≥ 3375362830429151595/137438950304`, with no hypothesis left. -/
theorem row4in {e4 : ℝ} (he4 : 3375362830429151595 / 137438950304 ≤ e4) :
    Row4in e4 0.089525291961 := by
  have hf : f32 = FieldDigits.fE 32 7 := rfl
  refine row4in_of_normLaw ?_ ?_ ?_ normLaw_z3 he4
  · rw [hf, FieldDigits.mean32]
    rfl
  · rw [hf, FieldDigits.var32]
    unfold FieldDigits.vf32 FieldDigits.mf32
    norm_num
  · intro v
    rw [hf]
    exact FieldDigits.fE_le_32 v

end L3

end AkitaOffset

end

#print axioms AkitaOffset.L3.core
#print axioms AkitaOffset.L3.Phi_injective
#print axioms AkitaOffset.L3.tv_card
#print axioms AkitaOffset.L3.hSC
#print axioms AkitaOffset.L3.normLaw_z3
#print axioms AkitaOffset.L3.row4in
