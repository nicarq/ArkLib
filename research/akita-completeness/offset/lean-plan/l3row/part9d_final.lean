import L3RowPrelude
import part1_tools
import part2_units
import part3_rowlaw
import part4_count
import part5_masks
import part6_rows
import part7_xtail
import part8_top
import part9a_tools
import part9b_class
import part9c_bound

/-! ## The L3 row -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset AkitaOffset.C1 ColexLaw OffsetDigit

/-! ### The rows under a position

Row `r` of position `p` holds digit `(2 r + p) mod 3` of response element `(512 r + p) / 3` for
`r < 6`. With `c = p mod 3`, the two rows of top digits are `topRow c` and the four rows of low
digits are `lowRow c`, with digits `lowDig c`. -/

def topRow (c : Fin 3) : Fin 2 → Fin 12 :=
  match c with
  | 0 => ![1, 4]
  | 1 => ![2, 5]
  | 2 => ![0, 3]

def lowRow (c : Fin 3) : Fin 4 → Fin 12 :=
  match c with
  | 0 => ![0, 2, 3, 5]
  | 1 => ![0, 1, 3, 4]
  | 2 => ![1, 2, 4, 5]

def lowDig (c : Fin 3) : Fin 4 → Fin 2 :=
  match c with
  | 0 => ![0, 1, 0, 1]
  | 1 => ![1, 0, 1, 0]
  | 2 => ![1, 0, 1, 0]

/-- The rows of a position with six field rows. -/
def rhoA (c : Fin 3) : (Fin 2 ⊕ Fin 4) ⊕ (Fin 6 ⊕ Fin 0) → Fin 12 :=
  Sum.elim (Sum.elim (topRow c) (lowRow c))
    (Sum.elim (fun i => ⟨6 + i.val, by omega⟩) fun i => i.elim0)

/-- The rows of a position with five field rows and one further row. -/
def rhoB (c : Fin 3) : (Fin 2 ⊕ Fin 4) ⊕ (Fin 5 ⊕ Fin 1) → Fin 12 :=
  Sum.elim (Sum.elim (topRow c) (lowRow c)) (Sum.elim (fun i => ⟨6 + i.val, by omega⟩) fun _ => 11)

theorem rhoA_bij : ∀ c, Function.Bijective (rhoA c) := by decide +kernel

theorem rhoB_bij : ∀ c, Function.Bijective (rhoB c) := by decide +kernel

theorem rows_lt : ∀ (c : Fin 3) (x : Fin 2 ⊕ Fin 4),
    (Sum.elim (topRow c) (lowRow c) x).val < 6 := by decide +kernel

theorem rows_inj : ∀ c : Fin 3, Function.Injective (Sum.elim (topRow c) (lowRow c)) := by
  decide +kernel

theorem top_dig : ∀ (c : Fin 3) (m : Fin 2), ((topRow c m).val * 2 + c.val) % 3 = 2 := by
  decide +kernel

theorem low_dig : ∀ (c : Fin 3) (i : Fin 4),
    ((lowRow c i).val * 2 + c.val) % 3 = (lowDig c i).val := by decide +kernel

def resC (p : Fin 512) : Fin 3 := ⟨p.val % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The response element under row `r` of position `p`. -/
def elemOf (p : Fin 512) (r : Fin 12) : Fin 1024 :=
  ⟨(r.val * 512 + p.val) / 3 % 1024, Nat.mod_lt _ (by norm_num)⟩

/-- The field element under field row `i` of position `p`. -/
def fElem (p : Fin 512) (nF : ℕ) (i : Fin nF) : Fin (30 + 300) :=
  ⟨(64 * i.val + p.val / 8) % 330, Nat.mod_lt _ (by norm_num)⟩

def dOf (p : Fin 512) : Fin 8 := ⟨p.val % 8, Nat.mod_lt _ (by norm_num)⟩

theorem resp_row (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2)
    (φ : Offs 300 384 × Offs 30 384)
    (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (p : Fin 512) (r : Fin 12)
    (hr : r.val < 6) (dg : ℕ) (hd : (r.val * 2 + p.val) % 3 = dg) :
    rowCell bl (mkWit (y2 s a2) φ) p r = fun j => digit 16 3 (y2 s a2 (elemOf p r) j) dg := by
  funext j
  have hp := p.isLt
  have hlt : r.val * 512 + p.val < 3072 := by omega
  rw [rowCell_resp bl _ p r hlt j]
  have e1 : (⟨(r.val * 512 + p.val) / 3, by omega⟩ : Fin 1024) = elemOf p r :=
    Fin.ext (by
      unfold elemOf
      simp only
      omega)
  have e2 : (r.val * 512 + p.val) % 3 = dg := by omega
  rw [e2]
  exact congrArg (fun e => digit 16 3 (y2 s a2 e j) dg) e1

theorem hT_all (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Fin 512)
    (φ : Offs 300 384 × Offs 30 384)
    (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (m : Fin 2) :
    rowCell bl (mkWit (y2 s a2) φ) p (topRow (resC p) m) =
      fun j => digit 16 3 (y2 s a2 (elemOf p (topRow (resC p) m)) j) 2 := by
  have h := top_dig (resC p) m
  have hc : (resC p).val = p.val % 3 := rfl
  have hr : (topRow (resC p) m).val < 6 := rows_lt (resC p) (Sum.inl m)
  have hd : ((topRow (resC p) m).val * 2 + p.val) % 3 = 2 := by omega
  exact resp_row bl s φ a2 p _ hr 2 hd

theorem hL_all (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Fin 512)
    (φ : Offs 300 384 × Offs 30 384)
    (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (i : Fin 4) :
    rowCell bl (mkWit (y2 s a2) φ) p (lowRow (resC p) i) =
      fun j => digit 16 3 (y2 s a2 (elemOf p (lowRow (resC p) i)) j) (lowDig (resC p) i).val := by
  have h := low_dig (resC p) i
  have hc : (resC p).val = p.val % 3 := rfl
  have hr : (lowRow (resC p) i).val < 6 := rows_lt (resC p) (Sum.inr i)
  have hd : ((lowRow (resC p) i).val * 2 + p.val) % 3 = (lowDig (resC p) i).val := by omega
  exact resp_row bl s φ a2 p _ hr _ hd

theorem elem_inj (p : Fin 512) (c : Fin 3) : Function.Injective
    (Sum.elim (fun m => elemOf p (topRow c m)) fun i => elemOf p (lowRow c i)) := by
  intro x y h
  have e : ∀ x, Sum.elim (fun m => elemOf p (topRow c m)) (fun i => elemOf p (lowRow c i)) x =
      elemOf p (Sum.elim (topRow c) (lowRow c) x) := by
    rintro (m | i) <;> rfl
  rw [e, e] at h
  have hx := rows_lt c x
  have hy := rows_lt c y
  have hp := p.isLt
  have h' : ((Sum.elim (topRow c) (lowRow c) x).val * 512 + p.val) / 3 % 1024 =
      ((Sum.elim (topRow c) (lowRow c) y).val * 512 + p.val) / 3 % 1024 := congrArg Fin.val h
  exact rows_inj c (Fin.ext (by omega))

theorem fElem_inj (p : Fin 512) (nF : ℕ) (h : ∀ i : Fin nF, 64 * i.val + p.val / 8 < 330) :
    Function.Injective (fElem p nF) := by
  intro x y hxy
  have hx := h x
  have hy := h y
  have h' : (64 * x.val + p.val / 8) % 330 = (64 * y.val + p.val / 8) % 330 :=
    congrArg Fin.val hxy
  exact Fin.ext (by omega)

theorem hF_all (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Fin 512)
    (φ : Offs 300 384 × Offs 30 384)
    (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (nF : ℕ) (i : Fin nF)
    (h : 64 * i.val + p.val / 8 < 330) (r : Fin 12) (hr : r.val = 6 + i.val) :
    rowCell bl (mkWit (y2 s a2) φ) p r = fCell (dOf p) (fldOf φ (fElem p nF i)) := by
  funext j
  have hp := p.isLt
  have h1 : 3072 ≤ r.val * 512 + p.val := by omega
  have h2 : r.val * 512 + p.val < 5712 := by omega
  rw [rowCell_fld bl _ p r h1 h2 j]
  have e1 : (⟨(r.val * 512 + p.val - 3072) / 8, by omega⟩ : Fin (30 + 300)) = fElem p nF i :=
    Fin.ext (by
      unfold fElem
      simp only
      omega)
  have e2 : (r.val * 512 + p.val - 3072) % 8 = (dOf p).val := by
    unfold dOf
    simp only
    omega
  rw [e2]
  exact congrArg (fun e => digit 16 8 (fieldRep 16 8 (fldOf φ e j)) (dOf p).val) e1

/-- The binary cell of position `p`, `80 ≤ p < 272`. -/
def binCell (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (p : Fin 512) (β : Bins)
    (j : Fin 128) : ℤ :=
  digit 2 32 (fieldRep 2 32 (binOf β (bl (⟨(p.val - 80) % 192, Nat.mod_lt _ (by norm_num)⟩, j)).1))
    (bl (⟨(p.val - 80) % 192, Nat.mod_lt _ (by norm_num)⟩, j)).2.val

theorem bin_row (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Fin 512)
    (φ : Offs 300 384 × Offs 30 384)
    (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (hp1 : 80 ≤ p.val)
    (hp2 : p.val < 272) (r : Fin 12) (hr : r.val = 11) :
    rowCell bl (mkWit (y2 s a2) φ) p r = binCell bl p (φ.1.2, φ.2.2) := by
  funext j
  have h1 : 5712 ≤ r.val * 512 + p.val := by omega
  have h2 : r.val * 512 + p.val < 5904 := by omega
  rw [rowCell_bin bl _ p r h1 h2 j]
  have e1 : (⟨r.val * 512 + p.val - 3072 - 2640, by omega⟩ : Fin 192) =
      ⟨(p.val - 80) % 192, Nat.mod_lt _ (by norm_num)⟩ := Fin.ext (by
    simp only
    omega)
  exact congrArg (fun e => digit 2 32 (fieldRep 2 32 (binOf (φ.1.2, φ.2.2) (bl (e, j)).1))
    (bl (e, j)).2.val) e1

theorem zero_row (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (W : Wit 1024 (30 + 300) (384 + 384)) (p : Fin 512) (hp : 272 ≤ p.val) (r : Fin 12)
    (hr : r.val = 11) : rowCell bl W p r = fun _ => 0 :=
  funext fun j => rowCell_zero bl W p r (by omega) j

theorem rv_zero (k : Fin 128) (m : Fin 128 → ℤ) : rv k m (fun _ => 0) = 0 := by
  have e : ∀ x, pack128.pack (fun _ => (0 : ℤ)) x = 0 := fun x => by
    rw [pack128_pack]
    simp only [pack, mul_zero, sum_const_zero]
  unfold rv nega
  refine sum_eq_zero fun i _ => ?_
  have h : aligned (pack128.pack fun _ => 0) k i = 0 := by
    unfold aligned
    split_ifs
    · exact e _
    · rw [e, neg_zero]
  rw [h, mul_zero]

/-! ### The constants of `hr/params.txt` and of the kernel facts are the same numbers -/

theorem psiN_same : (Pi3.psiN 43 : ℚ) / 2 ^ 52 = 3245273637605977 / 2251799813685248 ∧
    (Pi3.psiN 46 : ℚ) / 2 ^ 52 = 7034040918126361 / 4503599627370496 ∧
    (Pi3.psiN 47 : ℚ) / 2 ^ 52 = 7254530164122609 / 4503599627370496 := by
  norm_num [Pi3.psiN]

theorem bin46_same : ∀ k : Fin 128,
    binTable46.getD k.val 0 = (Pi3.binN 46 k.val : ℚ) / 2 ^ 52 := by decide +kernel

theorem bin47_same : ∀ k : Fin 128,
    binTable47.getD k.val 0 = (Pi3.binN 47 k.val : ℚ) / 2 ^ 52 := by decide +kernel

/-- The moment of the binary row (`TopRows.binary_row_bound`) over the answers of the model. -/
theorem bin_moment (hn : ℕ) (hhn : hn = 46 ∨ hn = 47) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (b : Fin 128 → ℤ) (hb : ∀ j, b j = 0 ∨ b j = -1) (k : Fin 128) :
    ∑ c : Fin (2 ^ 129), Real.exp (σ * ((hn : ℝ) / 1000) * ((rv k (mask31 c.val) b : ℤ) : ℝ)) ≤
      2 ^ 129 * ((Pi3.binN hn k.val : ℝ) / 2 ^ 52) := by
  unfold rv
  rcases hhn with rfl | rfl
  · have h := binary_row_bound (h := 46 / 1000) (tbl := binTable46) (Or.inr (Or.inl rfl)) hσ b hb k
    rw [bin46_same k] at h
    have e := mask31_sum'
      (fun c => Real.exp (σ * ((46 / 1000 : ℚ) : ℝ) * ((nega c (pack128.pack b) k : ℤ) : ℝ)))
    have e46 : ((46 / 1000 : ℚ) : ℝ) = ((46 : ℕ) : ℝ) / 1000 := by norm_num
    rw [e46] at e h
    refine (le_of_eq e).trans (mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (by positivity))
    norm_num
  · have h := binary_row_bound (h := 47 / 1000) (tbl := binTable47) (Or.inr (Or.inr rfl)) hσ b hb k
    rw [bin47_same k] at h
    have e := mask31_sum'
      (fun c => Real.exp (σ * ((47 / 1000 : ℚ) : ℝ) * ((nega c (pack128.pack b) k : ℤ) : ℝ)))
    have e47 : ((47 / 1000 : ℚ) : ℝ) = ((47 : ℕ) : ℝ) / 1000 := by norm_num
    rw [e47] at e h
    refine (le_of_eq e).trans (mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (by positivity))
    norm_num

/-! ### One coefficient of one position, both directions -/

/-- L2 passes, the L3 masks are in the cylinders `0..7`, and coefficient `k` of position `p` fails
the L3 range test. -/
def badAt (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2) (p : Fin 512) (k : Fin 128)
    (w : Om3) : Prop :=
  ok2 s w.1.2 ∧ Early w.2.1 ∧ ¬(-528 ≤ y3 bl (mkWit (y2 s w.1.2) w.1.1) w.2 p k ∧
    y3 bl (mkWit (y2 s w.1.2) w.1.1) w.2 p k ≤ 495)

theorem class_both (K : Pi3.Pi3Kernel) (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (s : S2) (p : Fin 512) (k : Fin 128) {nF nb : ℕ}
    (ρ : (Fin 2 ⊕ Fin 4) ⊕ (Fin nF ⊕ Fin nb) ≃ Fin 12)
    (eT : Fin 2 → Fin 1024) (eL : Fin 4 → Fin 1024)
    (heI : Function.Injective (Sum.elim eT eL)) (δ : Fin 4 → Fin 2)
    (fe : Fin nF → Fin (30 + 300)) (hfe : Function.Injective fe) (d : Fin 8)
    (bcell : Fin nb → Bins → Fin 128 → ℤ)
    (hT : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (m : Fin 2),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inl m))) =
        fun j => digit 16 3 (y2 s a2 (eT m) j) 2)
    (hL : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (i : Fin 4),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inl (Sum.inr i))) =
        fun j => digit 16 3 (y2 s a2 (eL i) j) (δ i).val)
    (hF : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (i : Fin nF),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inl i))) = fCell d (fldOf φ (fe i)))
    (hB : ∀ (φ : Offs 300 384 × Offs 30 384)
      (a2 : (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)) (i : Fin nb),
      rowCell bl (mkWit (y2 s a2) φ) p (ρ (Sum.inr (Sum.inr i))) = bcell i (φ.1.2, φ.2.2))
    (hn : ℕ) (hhn : hn = 43 ∨ hn = 46 ∨ hn = 47) (rows : ℕ) (hr : 4 + nF = rows) (cp cm : ℕ)
    (Bn : ℝ)
    (hBn : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ (i : Fin nb) (β : Bins), ∑ c : Fin (2 ^ 129),
      Real.exp (σ * ((hn : ℝ) / 1000) * ((rv k (mask31 c.val) (bcell i β) : ℤ) : ℝ)) ≤
        2 ^ 129 * Bn)
    (hKu : ∀ t : ℕ, (Pi3.upN (Pi3.xP k.val rows) t : ℝ) *
      Real.exp ((hn : ℝ) / 1000 * ((t : ℝ) - (496 * rows + 512 : ℕ))) ≤
        (cp : ℝ) / 2 ^ 100 * (2 ^ (60 * rows) * 32 : ℕ))
    (hKl : ∀ t : ℕ, (Pi3.loN (Pi3.xP k.val rows) t : ℝ) *
      Real.exp (-((hn : ℝ) / 1000) * ((t : ℝ) - (496 * rows - 513 : ℕ))) ≤
        (cm : ℝ) / 2 ^ 100 * (2 ^ (60 * rows) * 32 : ℕ)) :
    uPr Om3 (badAt bl s p k) ≤ (2 ^ 32 / qR) ^ (62 * nF) * (((cp : ℝ) + cm) / 2 ^ 100) *
      ((Pi3.psiN hn : ℝ) / 2 ^ 52 * Bn ^ nb) := by
  obtain ⟨hq, Ψq, hh, e1, e2⟩ : ∃ hq Ψq : ℚ,
      ((hq, Ψq) = (43 / 1000, 3245273637605977 / 2251799813685248) ∨
        (hq, Ψq) = (46 / 1000, 7034040918126361 / 4503599627370496) ∨
        (hq, Ψq) = (47 / 1000, 7254530164122609 / 4503599627370496)) ∧
      (hq : ℝ) = (hn : ℝ) / 1000 ∧ (Ψq : ℝ) = (Pi3.psiN hn : ℝ) / 2 ^ 52 := by
    rcases hhn with rfl | rfl | rfl
    · exact ⟨43 / 1000, 3245273637605977 / 2251799813685248, Or.inl rfl, by norm_num,
        by norm_num [Pi3.psiN]⟩
    · exact ⟨46 / 1000, 7034040918126361 / 4503599627370496, Or.inr (Or.inl rfl), by norm_num,
        by norm_num [Pi3.psiN]⟩
    · exact ⟨47 / 1000, 7254530164122609 / 4503599627370496, Or.inr (Or.inr rfl), by norm_num,
        by norm_num [Pi3.psiN]⟩
  have hh0 : (0 : ℝ) ≤ (hn : ℝ) / 1000 := by positivity
  have hup := class_bound bl s p k ρ eT eL heI δ fe hfe d bcell hT hL hF hB hh 1 (Or.inl rfl) 496
    ((2 ^ 32 / qR) ^ (62 * nF) * ((cp : ℝ) / 2 ^ 100)) Bn
    (mul_nonneg (rho_nonneg _) (by positivity))
    (fun i β => by
      rw [e1]
      exact hBn _ (Or.inl Int.cast_one) i β)
    (by
      rw [e1]
      exact Xc_up K nF rows hr k δ d _ _ hh0 (by positivity) hKu)
  have hlo := class_bound bl s p k ρ eT eL heI δ fe hfe d bcell hT hL hF hB hh (-1) (Or.inr rfl) 529
    ((2 ^ 32 / qR) ^ (62 * nF) * ((cm : ℝ) / 2 ^ 100)) Bn
    (mul_nonneg (rho_nonneg _) (by positivity))
    (fun i β => by
      rw [e1]
      exact hBn _ (Or.inr (by norm_num)) i β)
    (by
      rw [e1]
      exact Xc_lo K nF rows hr k δ d _ _ (by positivity) hKl)
  rw [e2] at hup hlo
  have hcov : ∀ w : Om3, badAt bl s p k w →
      (ok2 s w.1.2 ∧ Early w.2.1 ∧ (496 : ℤ) ≤ 1 * y3 bl (mkWit (y2 s w.1.2) w.1.1) w.2 p k) ∨
      (ok2 s w.1.2 ∧ Early w.2.1 ∧
        (529 : ℤ) ≤ -1 * y3 bl (mkWit (y2 s w.1.2) w.1.1) w.2 p k) := by
    rintro w ⟨h1, h2, h3⟩
    by_cases h4 : (496 : ℤ) ≤ y3 bl (mkWit (y2 s w.1.2) w.1.1) w.2 p k
    · exact Or.inl ⟨h1, h2, by omega⟩
    · exact Or.inr ⟨h1, h2, by omega⟩
  refine ((uPr_le_add_of_imp hcov).trans (add_le_add hup hlo)).trans (le_of_eq ?_)
  ring

/-! ### The cost of the field digits -/

theorem rho6 (K : Pi3.Pi3Kernel) : (2 ^ 32 / qR) ^ 372 ≤ (Pi3.r6 : ℝ) / 10 ^ 8 := by
  have h := (Nat.cast_le (α := ℝ)).mpr K.r6_spec
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have hQ : (Pi3.Q : ℝ) = qR := by
    unfold Pi3.Q qR
    norm_num
  rw [hQ] at h
  have hq : (0 : ℝ) < qR := by
    unfold qR
    norm_num
  rw [div_pow, ← pow_mul, div_le_div_iff₀ (pow_pos hq _) (by norm_num)]
  exact h

theorem rho5 (K : Pi3.Pi3Kernel) : (2 ^ 32 / qR) ^ 310 ≤ (Pi3.r5 : ℝ) / 10 ^ 8 := by
  have h := (Nat.cast_le (α := ℝ)).mpr K.r5_spec
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have hQ : (Pi3.Q : ℝ) = qR := by
    unfold Pi3.Q qR
    norm_num
  rw [hQ] at h
  have hq : (0 : ℝ) < qR := by
    unfold qR
    norm_num
  rw [div_pow, ← pow_mul, div_le_div_iff₀ (pow_pos hq _) (by norm_num)]
  exact h

/-! ### The three classes of positions -/

/-- A position with six field rows (`p < 80`), `h = 0.043`. -/
def bA (k : ℕ) : ℝ :=
  (Pi3.r6 : ℝ) / 10 ^ 8 * ((((Pi3.cst k).2.1 : ℝ) + ((Pi3.cst k).2.2.1 : ℝ)) / 2 ^ 100) *
    ((Pi3.psiN 43 : ℝ) / 2 ^ 52)

/-- A position with five field rows and the binary row (`80 ≤ p < 272`), `h = 0.046` or
`0.047`. -/
def bB (k : ℕ) : ℝ :=
  (Pi3.r5 : ℝ) / 10 ^ 8 *
    ((((Pi3.cst k).2.2.2.1 : ℝ) + ((Pi3.cst k).2.2.2.2.1 : ℝ)) / 2 ^ 100) *
    ((Pi3.psiN (Pi3.cst k).1 : ℝ) / 2 ^ 52 * ((Pi3.binN (Pi3.cst k).1 k : ℝ) / 2 ^ 52))

/-- A position with five field rows and a zero row (`272 ≤ p`), `h = 0.047`. -/
def bC (k : ℕ) : ℝ :=
  (Pi3.r5 : ℝ) / 10 ^ 8 *
    ((((Pi3.cst k).2.2.2.2.2.1 : ℝ) + ((Pi3.cst k).2.2.2.2.2.2 : ℝ)) / 2 ^ 100) *
    ((Pi3.psiN 47 : ℝ) / 2 ^ 52)

theorem classA (K : Pi3.Pi3Kernel) (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2)
    (p : Fin 512) (hp : p.val < 80) (k : Fin 128) : uPr Om3 (badAt bl s p k) ≤ bA k.val := by
  have hK := K.coeff_sound k.val k.isLt
  refine (class_both K bl s p k (Equiv.ofBijective _ (rhoA_bij (resC p)))
    (fun m => elemOf p (topRow (resC p) m)) (fun i => elemOf p (lowRow (resC p) i))
    (elem_inj p (resC p)) (lowDig (resC p)) (fElem p 6)
    (fElem_inj p 6 fun i => by have := i.isLt; omega) (dOf p) (fun i _ _ => i.elim0)
    (fun φ a2 m => hT_all bl s p φ a2 m) (fun φ a2 i => hL_all bl s p φ a2 i)
    (fun φ a2 i => hF_all bl s p φ a2 6 i (by have := i.isLt; omega) _ rfl)
    (fun φ a2 i => i.elim0) 43 (Or.inl rfl) 10 rfl (Pi3.cst k.val).2.1 (Pi3.cst k.val).2.2.1 1
    (fun σ hσ i β => i.elim0) (fun t => (hK t).1.1) (fun t => (hK t).1.2)).trans ?_
  rw [show 62 * 6 = 372 from rfl, pow_zero, mul_one]
  unfold bA
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rho6 K) (by positivity))
    (by positivity)

theorem classB (K : Pi3.Pi3Kernel) (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2)
    (p : Fin 512) (hp1 : 80 ≤ p.val) (hp2 : p.val < 272) (k : Fin 128) :
    uPr Om3 (badAt bl s p k) ≤ bB k.val := by
  have hK := K.coeff_sound k.val k.isLt
  have h1 := K.h1_spec k.val k.isLt
  refine (class_both K bl s p k (Equiv.ofBijective _ (rhoB_bij (resC p)))
    (fun m => elemOf p (topRow (resC p) m)) (fun i => elemOf p (lowRow (resC p) i))
    (elem_inj p (resC p)) (lowDig (resC p)) (fElem p 5)
    (fElem_inj p 5 fun i => by have := i.isLt; have := p.isLt; omega) (dOf p)
    (fun _ β => binCell bl p β)
    (fun φ a2 m => hT_all bl s p φ a2 m) (fun φ a2 i => hL_all bl s p φ a2 i)
    (fun φ a2 i => hF_all bl s p φ a2 5 i (by have := i.isLt; have := p.isLt; omega) _ rfl)
    (fun φ a2 i => bin_row bl s p φ a2 hp1 hp2 _ rfl) (Pi3.cst k.val).1 (Or.inr h1) 9 rfl
    (Pi3.cst k.val).2.2.2.1 (Pi3.cst k.val).2.2.2.2.1
    ((Pi3.binN (Pi3.cst k.val).1 k.val : ℝ) / 2 ^ 52)
    (fun σ hσ i β => bin_moment _ h1 σ hσ _ (fun j => bin_digit _ _) k)
    (fun t => (hK t).2.1.1) (fun t => (hK t).2.1.2)).trans ?_
  rw [show 62 * 5 = 310 from rfl, pow_one]
  unfold bB
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rho5 K) (by positivity))
    (by positivity)

theorem classC (K : Pi3.Pi3Kernel) (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : S2)
    (p : Fin 512) (hp : 272 ≤ p.val) (k : Fin 128) : uPr Om3 (badAt bl s p k) ≤ bC k.val := by
  have hK := K.coeff_sound k.val k.isLt
  refine (class_both K bl s p k (Equiv.ofBijective _ (rhoB_bij (resC p)))
    (fun m => elemOf p (topRow (resC p) m)) (fun i => elemOf p (lowRow (resC p) i))
    (elem_inj p (resC p)) (lowDig (resC p)) (fElem p 5)
    (fElem_inj p 5 fun i => by have := i.isLt; have := p.isLt; omega) (dOf p)
    (fun _ _ _ => 0)
    (fun φ a2 m => hT_all bl s p φ a2 m) (fun φ a2 i => hL_all bl s p φ a2 i)
    (fun φ a2 i => hF_all bl s p φ a2 5 i (by have := i.isLt; have := p.isLt; omega) _ rfl)
    (fun φ a2 i => zero_row bl _ p hp _ rfl) 47 (Or.inr (Or.inr rfl)) 9 rfl
    (Pi3.cst k.val).2.2.2.2.2.1 (Pi3.cst k.val).2.2.2.2.2.2 1
    (fun σ hσ i β => by
      simp only [rv_zero, Int.cast_zero, mul_zero, Real.exp_zero, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, le_refl])
    (fun t => (hK t).2.2.1) (fun t => (hK t).2.2.2)).trans ?_
  rw [show 62 * 5 = 310 from rfl, one_pow, mul_one]
  unfold bC
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rho5 K) (by positivity))
    (by positivity)

theorem pos_bound (K : Pi3.Pi3Kernel) (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32)
    (s : S2) (p : Fin 512) (k : Fin 128) : uPr Om3 (badAt bl s p k) ≤
      if p.val < 80 then bA k.val else if p.val < 272 then bB k.val else bC k.val := by
  split_ifs with h1 h2
  · exact classA K bl s p h1 k
  · exact classB K bl s p (by omega) h2 k
  · exact classC K bl s p (by omega) k

/-! ### The sum over positions and coefficients -/

theorem sum_classes (a b c : ℝ) :
    ∑ p : Fin 512, (if p.val < 80 then a else if p.val < 272 then b else c) =
      80 * a + 192 * b + 240 * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < 80 then a else if i < 272 then b else c) 512,
    range_eq_Ico, ← sum_Ico_consecutive _ (show 0 ≤ 80 by norm_num) (show 80 ≤ 512 by norm_num),
    ← sum_Ico_consecutive _ (show 80 ≤ 272 by norm_num) (show 272 ≤ 512 by norm_num)]
  have h1 : ∑ i ∈ Ico 0 80, (if i < 80 then a else if i < 272 then b else c) = 80 * a := by
    have e : ∀ i ∈ Ico 0 80, (if i < 80 then a else if i < 272 then b else c) = a :=
      fun i hi => by
        have h := mem_Ico.mp hi
        split_ifs <;> first | rfl | exact (by omega : False).elim
    rw [sum_congr rfl e, sum_const, Nat.card_Ico, nsmul_eq_mul]
    norm_num
  have h2 : ∑ i ∈ Ico 80 272, (if i < 80 then a else if i < 272 then b else c) = 192 * b := by
    have e : ∀ i ∈ Ico 80 272, (if i < 80 then a else if i < 272 then b else c) = b :=
      fun i hi => by
        have h := mem_Ico.mp hi
        split_ifs <;> first | rfl | exact (by omega : False).elim
    rw [sum_congr rfl e, sum_const, Nat.card_Ico, nsmul_eq_mul]
    norm_num
  have h3 : ∑ i ∈ Ico 272 512, (if i < 80 then a else if i < 272 then b else c) = 240 * c := by
    have e : ∀ i ∈ Ico 272 512, (if i < 80 then a else if i < 272 then b else c) = c :=
      fun i hi => by
        have h := mem_Ico.mp hi
        split_ifs <;> first | rfl | exact (by omega : False).elim
    rw [sum_congr rfl e, sum_const, Nat.card_Ico, nsmul_eq_mul]
    norm_num
  rw [h1, h2, h3]
  ring

theorem term_eq (k : ℕ) : Pi3.term k =
    80 * Pi3.psiN 43 * Pi3.r6 * ((Pi3.cst k).2.1 + (Pi3.cst k).2.2.1) * 2 ^ 52 +
      192 * Pi3.psiN (Pi3.cst k).1 * Pi3.binN (Pi3.cst k).1 k * Pi3.r5 *
        ((Pi3.cst k).2.2.2.1 + (Pi3.cst k).2.2.2.2.1) +
      240 * Pi3.psiN 47 * Pi3.r5 * ((Pi3.cst k).2.2.2.2.2.1 + (Pi3.cst k).2.2.2.2.2.2) *
        2 ^ 52 := by
  unfold Pi3.term
  generalize Pi3.cst k = c
  obtain ⟨h1, cp0, cm0, cp1, cm1, cp2, cm2⟩ := c
  rfl

theorem sum_positions (k : Fin 128) :
    ∑ p : Fin 512, (if p.val < 80 then bA k.val else if p.val < 272 then bB k.val else bC k.val) =
      (Pi3.term k.val : ℝ) / (2 ^ 204 * 10 ^ 8) := by
  rw [sum_classes, term_eq]
  unfold bA bB bC
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- A mask of L3 falls outside the cylinders `0..7` with probability at most `lateW / 2^98`. -/
theorem late_row (r : Fin 12) :
    uPr Om3 (fun w => ¬earlyM (mask31 (w.2.1 r).val)) ≤ (Pi3.lateW : ℝ) / 2 ^ 98 := by
  have h3 : Bal (fun ω : Fin 12 → Fin (2 ^ 129) => ω r) :=
    bal_eval (W := fun _ : Fin 12 => Fin (2 ^ 129)) r
  have h2 : Bal (fun a : (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32) => a.1 r) :=
    Bal.comp (g := fun ω : Fin 12 → Fin (2 ^ 129) => ω r)
      (f := (Prod.fst : (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32) → _)) h3 bal_fst
  have hb : Bal (fun w : Om3 => w.2.1 r) :=
    Bal.comp (g := fun a : (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32) => a.1 r)
      (f := (Prod.snd : Om3 → _)) h2 bal_snd
  have h := hb.uPr (fun c : Fin (2 ^ 129) => ¬earlyM (mask31 c.val))
  refine (le_of_eq h).trans ?_
  have e : ∀ c : Fin (2 ^ 129), ind (¬earlyM (mask31 c.val)) =
      if earlyM (mask31 c.val) then (0 : ℝ) else 1 := fun c => by
    by_cases hc : earlyM (mask31 c.val)
    · rw [ind_false (not_not.mpr hc)]
      simp only [hc, ↓reduceIte]
    · rw [ind_true hc]
      simp only [hc, ↓reduceIte]
  rw [uPr_eq_ind, sum_congr rfl fun c _ => e c, Fintype.card_fin]
  refine (div_le_div_of_nonneg_right late_mask (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2 : ℝ) ^ 129 = 2 ^ 31 * 2 ^ 98 by norm_num, mul_div_mul_left _ _ (by positivity)]

/-- **The L3 row.** For every layout of the binary cells and every `S_2`, the probability that
the L2 attempt passes and the L3 attempt fails its range test is at most `0.119194`. The only
hypothesis is the structure of kernel facts of `Pi3Rows.lean`. -/
theorem row3 (K : Pi3.Pi3Kernel) : Row3 0.119194 := by
  intro bl s
  change uPr Om3 (fun w => ok2 s w.1.2 ∧ ¬ok3 bl (mkWit (y2 s w.1.2) w.1.1) w.2) ≤ _
  have hcov : ∀ w : Om3, (ok2 s w.1.2 ∧ ¬ok3 bl (mkWit (y2 s w.1.2) w.1.1) w.2) →
      (∃ r : Fin 12, ¬earlyM (mask31 (w.2.1 r).val)) ∨
        ∃ p : Fin 512, ∃ k : Fin 128, badAt bl s p k w := by
    rintro w ⟨h1, h2⟩
    by_cases hE : Early w.2.1
    · right
      by_contra hcon
      refine h2 fun p k => ?_
      by_contra h3
      exact hcon ⟨p, k, h1, hE, h3⟩
    · left
      unfold Early at hE
      exact not_forall.mp hE
  have hlate : uPr Om3 (fun w => ∃ r : Fin 12, ¬earlyM (mask31 (w.2.1 r).val)) ≤
      12 * ((Pi3.lateW : ℝ) / 2 ^ 98) := by
    refine (uPr_exists_le fun (r : Fin 12) (w : Om3) => ¬earlyM (mask31 (w.2.1 r).val)).trans
      ((sum_le_sum fun r _ => late_row r).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hpos : uPr Om3 (fun w => ∃ p : Fin 512, ∃ k : Fin 128, badAt bl s p k w) ≤
      ∑ k : Fin 128, (Pi3.term k.val : ℝ) / (2 ^ 204 * 10 ^ 8) := by
    refine (uPr_exists_le fun (p : Fin 512) (w : Om3) => ∃ k : Fin 128, badAt bl s p k w).trans ?_
    refine (sum_le_sum fun p _ =>
      (uPr_exists_le fun (k : Fin 128) (w : Om3) => badAt bl s p k w).trans
        (sum_le_sum fun k _ => pos_bound K bl s p k)).trans (le_of_eq ?_)
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_positions k
  refine ((uPr_le_add_of_imp hcov).trans (add_le_add hlate hpos)).trans ?_
  have hT := K.total_le
  rw [ksum_fin] at hT
  have hR := (Nat.cast_le (α := ℝ)).mpr hT
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum] at hR
  rw [← sum_div]
  generalize (∑ k : Fin 128, (Pi3.term k.val : ℝ)) = S at hR ⊢
  generalize (Pi3.lateW : ℝ) = L at hR ⊢
  have e : 12 * (L / 2 ^ 98) + S / (2 ^ 204 * 10 ^ 8) =
      (S * 10 ^ 6 + 12 * L * 2 ^ 106 * 10 ^ 14) / (2 ^ 204 * 10 ^ 14) := by ring
  rw [e, div_le_iff₀ (by positivity)]
  refine hR.trans (le_of_eq ?_)
  norm_num

end L3Row
