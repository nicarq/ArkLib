namespace AkitaOffset

namespace C1

open OffsetDigit L5Range

/-! ## From the pool to the signed shell (hr.md Section 4, first paragraph) -/

section PoolShell

abbrev Pool5 : Type := Fin 165 → Fin (2 ^ 130)

theorem density_arith {C T a i : ℕ} (h2 : T * 2 ^ 97 = C * 2 ^ 128)
    (h1 : 25 * a = 12 * (C * 2 ^ 31)) (h3 : a ≤ i) : 12 * T ≤ 25 * i := by
  have hT : T = C * 2 ^ 31 := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 97) ?_
    rw [h2]
    ring
  subst hT
  generalize C * 2 ^ 31 = X at h1 ⊢
  omega

/-- The accepted set has at least `12/25` of the signed shell. -/
theorem shell_density {I : Finset (Fin 128 → ℤ)} (hfloor : AkitaFilter.accFloor ≤ #I) :
    12 * Fintype.card TS ≤ 25 * #I :=
  density_arith card_TS AkitaFilter.accFloor_eq hfloor

/-- **The density step.** An event of the seven masks on the event that the pool gives seven
accepted masks has at most `(25/12)^7` times its probability under seven independent masks
uniform on the signed shell. From the exact product law (`poolUpper_of`) and the acceptance
floor. -/
theorem pool_shell {α : Type} [Fintype α] [Nonempty α] {I : Finset (Fin 128 → ℤ)}
    (hI : ∀ c, c ∈ I ↔ Shell31 c ∧ Outer c) (hne : I.Nonempty)
    (hfloor : AkitaFilter.accFloor ≤ #I) (Q : α → (Fin 7 → Fin 128 → ℤ) → Prop) :
    uPr (α × Pool5) (fun w => ∃ m, poolMasks outerFilter 7 w.2 = some m ∧ (∀ r, Outer (m r)) ∧
        Q w.1 m) ≤
      (25 / 12) ^ 7 * uPr (α × (Fin 7 → TS)) (fun w => Q w.1 fun r => sgv (w.2 r).val) := by
  refine uPr_prod_le_mul (fun a (pool : Pool5) => ∃ m, poolMasks outerFilter 7 pool = some m ∧
    (∀ r, Outer (m r)) ∧ Q a m) (fun a (τ : Fin 7 → TS) => Q a fun r => sgv (τ r).val)
    fun a => ?_
  have h1 := poolUpper_of (F := outerFilter) hI 7 165 Outer (Q a)
  have h2 : (#((Fintype.piFinset fun _ : Fin 7 => I).filter (Q a)) : ℝ) ≤
      #(univ.filter fun τ : Fin 7 → TS => Q a fun r => sgv (τ r).val) := by
    exact_mod_cast tuples_le (fun c hc => ((hI c).1 hc).1) 7 (Q a)
  have h3 := uPr_mul_card (α := Fin 7 → TS) (fun τ => Q a fun r => sgv (τ r).val)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h3
  have hI0 : (0 : ℝ) < #I := by exact_mod_cast card_pos.2 hne
  have h4 : (Fintype.card TS : ℝ) ≤ 25 / 12 * #I := by
    have h := (Nat.cast_le (α := ℝ)).2 (shell_density hfloor)
    rw [Nat.cast_mul, Nat.cast_mul] at h
    simp only [Nat.cast_ofNat] at h
    linarith
  have h5 : (Fintype.card TS : ℝ) ^ 7 ≤ (25 / 12 * #I) ^ 7 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h4 7
  have hP := uPr_nonneg (α := Fin 7 → TS) (fun τ => Q a fun r => sgv (τ r).val)
  refine le_of_mul_le_mul_left ?_ (pow_pos hI0 7)
  calc (#I : ℝ) ^ 7 * uPr Pool5 (fun pool => ∃ m, poolMasks outerFilter 7 pool = some m ∧
        (∀ r, Outer (m r)) ∧ Q a m)
      ≤ uPr (Fin 7 → TS) (fun τ => Q a fun r => sgv (τ r).val) * (Fintype.card TS : ℝ) ^ 7 :=
        (h1.trans h2).trans (le_of_eq h3.symm)
    _ ≤ uPr (Fin 7 → TS) (fun τ => Q a fun r => sgv (τ r).val) * (25 / 12 * #I) ^ 7 :=
        mul_le_mul_of_nonneg_left h5 hP
    _ = (#I : ℝ) ^ 7 * ((25 / 12) ^ 7 *
          uPr (Fin 7 → TS) (fun τ => Q a fun r => sgv (τ r).val)) := by ring

/-- Rotating every mask is a bijection of the shell. -/
theorem uPr_rot {α : Type} [Fintype α] [Nonempty α] (k : Fin 128)
    (A : α → (Fin 7 → TS) → Prop) :
    uPr (α × (Fin 7 → TS)) (fun w => A w.1 fun r => rotS k (w.2 r)) =
      uPr (α × (Fin 7 → TS)) (fun w => A w.1 w.2) :=
  (Bal.prodMap (bal_id (α := α))
    (bal_equiv (Equiv.piCongrRight fun _ : Fin 7 => rotS k))).uPr fun w => A w.1 w.2

/-- **One coefficient of a fold of seven rows**, with the cells `C` and the offset `off`
functions of the other randomness: the pool is replaced by the shell at the price `(25/12)^7`
and the negacyclic product by the sum over the coordinates. -/
theorem coef_pool_le {α : Type} [Fintype α] [Nonempty α] {I : Finset (Fin 128 → ℤ)}
    (hI : ∀ c, c ∈ I ↔ Shell31 c ∧ Outer c) (hne : I.Nonempty)
    (hfloor : AkitaFilter.accFloor ≤ #I) (Gd : α → Prop) (C : α → Fin 7 → Fin 128 → ℤ)
    (off : α → ℤ) (k : Fin 128) :
    uPr (α × Pool5) (fun w => Gd w.1 ∧ ∃ m, poolMasks outerFilter 7 w.2 = some m ∧
        (∀ r, Outer (m r)) ∧ Out (∑ r, negMul (m r) (C w.1 r) k + off w.1)) ≤
      (25 / 12) ^ 7 * uPr (α × (Fin 7 → TS)) (fun w => Gd w.1 ∧
        Out (∑ r, dot (sgv (w.2 r).val) (C w.1 r) + off w.1)) := by
  have h := pool_shell hI hne hfloor
    (fun (a : α) m => Gd a ∧ Out (∑ r, negMul (m r) (C a r) k + off a))
  refine (uPr_mono ?_).trans (h.trans ?_)
  · rintro w ⟨hg, m, hm, ho, hq⟩
    exact ⟨m, hm, ho, hg, hq⟩
  · refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
    rw [← uPr_rot k fun a τ => Gd a ∧ Out (∑ r, dot (sgv (τ r).val) (C a r) + off a)]
    refine uPr_congr fun w => ?_
    have e : ∑ r, negMul (sgv (w.2 r).val) (C w.1 r) k =
        ∑ r, dot (sgv (rotS k (w.2 r)).val) (C w.1 r) :=
      sum_congr rfl fun r _ => negMul_sgv k _ _
    rw [e]

end PoolShell

/-! ## The layout of `S_5` at one position

Position `p` of `S_5` reads, in rows 0 to 3, digit `p mod 2` of the response elements
`64 r + ⌊p/2⌋`, and in rows 4 to 6 the digits `2 i + (p mod 2)`, `i < 3`, of three distinct field
elements, in an order that depends on `p`. -/

section Layout

variable (p : Fin 128)

/-- The response element that row `r` reads at position `p`. -/
def mA (r : Fin 4) : Fin 256 :=
  ⟨64 * r.val + p.val / 2, by have := r.isLt; have := p.isLt; omega⟩

/-- The field row (counted from row 4) that holds digit `2 i + (p mod 2)` at position `p`. -/
def cB (i : Fin 3) : ℕ := (i.val + 63 - p.val / 2) % 3

theorem cB_lt (i : Fin 3) : cB p i < 3 := Nat.mod_lt _ (by norm_num)

/-- The digit number of class `i`. -/
def dB (i : Fin 3) : Fin 6 := ⟨2 * i.val + p.val % 2, by have := i.isLt; omega⟩

/-- The field element whose digit `dB p i` is read at position `p`. -/
def fB (i : Fin 3) : Fin (8 + 56) :=
  ⟨(128 * cB p i + p.val) / 6, by have := cB_lt p i; have := p.isLt; omega⟩

def rowA (r : Fin 4) : Fin 7 := ⟨r.val, by have := r.isLt; omega⟩

def rowB (i : Fin 3) : Fin 7 := ⟨4 + cB p i, by have := cB_lt p i; omega⟩

theorem mA_injective : Function.Injective (mA p) := by
  intro r r' h
  have h1 := congrArg Fin.val h
  simp only [mA] at h1
  exact Fin.ext (by omega)

theorem rows_bij : Function.Bijective (Sum.elim rowA (rowB p)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  rintro (a | a) (b | b) h <;> have ha := a.isLt <;> have hb := b.isLt <;>
    have hp := p.isLt <;>
    simp only [Sum.elim_inl, Sum.elim_inr, rowA, rowB, cB, Fin.mk.injEq] at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq] <;> omega

theorem sum_rows {M : Type} [AddCommMonoid M] (g : Fin 7 → M) :
    ∑ r, g r = ∑ r : Fin 4, g (rowA r) + ∑ i : Fin 3, g (rowB p i) := by
  rw [← (Equiv.ofBijective _ (rows_bij p)).sum_comp g, Fintype.sum_sum_type]
  rfl

theorem fB_injective : Function.Injective fun a : Fin 3 × Fin 128 => (fB p a.1, a.2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have h1 := congrArg (fun x => (x.1 : Fin (8 + 56)).val) h
  have h2 := congrArg Prod.snd h
  simp only [fB, cB] at h1
  have hi := i.isLt
  have hi' := i'.isLt
  have hp := p.isLt
  have hv : i.val = i'.val := by omega
  have hj : j = j' := h2
  rw [Fin.ext hv, hj]

theorem cellA (S : Wit 256 (8 + 56) (0 + 0)) (r : Fin 4) (j : Fin 128) :
    cells lay5 noBin S ((rowA r).val * 128 + p.val) j =
      digit 64 2 (S.y (mA p r) j) (p.val % 2) := by
  have h := cells_resp S (mA p r) ⟨p.val % 2, Nat.mod_lt _ (by norm_num)⟩ j
  have e : (rowA r).val * 128 + p.val = p.val % 2 + 2 * (mA p r).val := by
    simp only [rowA, mA]
    omega
  rw [e]
  exact h

theorem cellB (S : Wit 256 (8 + 56) (0 + 0)) (i : Fin 3) (j : Fin 128) :
    cells lay5 noBin S ((rowB p i).val * 128 + p.val) j =
      digit 64 6 (fieldRep 64 6 (S.fld (fB p i) j)) (dB p i).val := by
  have h := cells_fld S (fB p i) (dB p i) j
  have hi := i.isLt
  have e : (rowB p i).val * 128 + p.val = 256 * 2 + ((dB p i).val + 6 * (fB p i).val) := by
    simp only [rowB, dB, fB, cB]
    omega
  rw [e]
  exact h

end Layout

/-! ## The sample spaces and their projections to the sources of one coefficient -/

section Spaces

abbrev O4 : Type := Fin 256 → Fin 128 → Fin 64

abbrev Phi4 : Type := Offs 56 0 × Offs 8 0

abbrev U5 : Type := Fin 128 → Fin 128 → Fin 64

/-- The tested value of L4 for the response `z` and the offset `o`. -/
def yOf (z : Fin 256 → Fin 128 → ℤ) (o : O4) : Fin 256 → Fin 128 → ℤ :=
  fun m j => z m j + (((o m j).val : ℤ) - 32)

variable (p k : Fin 128)

def pO (o : O4) : XA := fun r => o (mA p r)

def pF (φ : Phi4) : XB :=
  Equiv.curry (Fin 3) (Fin 128) Zq fun a => fldEquiv 56 8 φ (fB p a.1, a.2)

theorem pF_apply (φ : Phi4) (i : Fin 3) (j : Fin 128) :
    pF p φ i j = fldEquiv 56 8 φ (fB p i, j) := rfl

def pT (τ : Fin 7 → TS) : (Fin 4 → TS) × (Fin 3 → TS) :=
  Equiv.sumArrowEquivProdArrow (Fin 4) (Fin 3) TS fun s => τ (Sum.elim rowA (rowB p) s)

theorem pT_fst (τ : Fin 7 → TS) (r : Fin 4) : (pT p τ).1 r = τ (rowA r) := rfl

theorem pT_snd (τ : Fin 7 → TS) (i : Fin 3) : (pT p τ).2 i = τ (rowB p i) := rfl

theorem bal_pO : Bal (pO p) := bal_restrict (mA p) (mA_injective p)

theorem bal_pF : Bal (pF p) :=
  (bal_equiv (Equiv.curry (Fin 3) (Fin 128) Zq)).comp
    ((bal_restrict (fun a : Fin 3 × Fin 128 => (fB p a.1, a.2)) (fB_injective p)).comp
      (bal_equiv (fldEquiv 56 8)))

theorem bal_pT : Bal (pT p) :=
  (bal_equiv (Equiv.sumArrowEquivProdArrow (Fin 4) (Fin 3) TS)).comp
    (bal_restrict (Sum.elim rowA (rowB p)) (rows_bij p).1)

/-- A rearrangement of five independent sources. -/
def rearr (A B F TA TB : Type) : ((A × B) × F) × (TA × TB) ≃ (A × TA) × ((B × TB) × F) where
  toFun a := ((a.1.1.1, a.2.1), ((a.1.1.2, a.2.2), a.1.2))
  invFun b := (((b.1.1, b.2.1.1), b.2.2), (b.1.2, b.2.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def projE (w : ((O4 × Phi4) × U5) × (Fin 7 → TS)) : (XA × (Fin 4 → TS)) × YB :=
  rearr XA XB (Fin 64) (Fin 4 → TS) (Fin 3 → TS)
    (Prod.map (Prod.map (Prod.map (pO p) (pF p)) fun u : U5 => u p k) (pT p) w)

theorem bal_projE : Bal (projE p k) :=
  (bal_equiv (rearr XA XB (Fin 64) (Fin 4 → TS) (Fin 3 → TS))).comp
    (Bal.prodMap (Bal.prodMap (Bal.prodMap (bal_pO p) (bal_pF p)) (bal_eval_eval p k))
      (bal_pT p))

theorem projE_eq (w : ((O4 × Phi4) × U5) × (Fin 7 → TS)) :
    projE p k w = ((pO p w.1.1.1, (pT p w.2).1), ((pF p w.1.1.2, (pT p w.2).2), w.1.2 p k)) := rfl

def projO (w : ((O4 × Phi4) × U5) × (Fin 7 → TS)) : XA × ((Fin 4 → TS) × YB) :=
  Equiv.prodAssoc XA (Fin 4 → TS) YB (projE p k w)

theorem bal_projO : Bal (projO p k) :=
  (bal_equiv (Equiv.prodAssoc XA (Fin 4 → TS) YB)).comp (bal_projE p k)

theorem projO_eq (w : ((O4 × Phi4) × U5) × (Fin 7 → TS)) :
    projO p k w = (pO p w.1.1.1, ((pT p w.2).1, ((pF p w.1.1.2, (pT p w.2).2), w.1.2 p k))) := rfl

end Spaces

/-! ## One coefficient of `z_5 + u^(5)` on the sources -/

section Values

variable (z : Fin 256 → Fin 128 → ℤ) (p k : Fin 128)

/-- The committed cells of the seven rows at position `p`. -/
def cell5 (o : O4) (φ : Phi4) (r : Fin 7) : Fin 128 → ℤ :=
  pack (cells lay5 noBin (mkWit (yOf z o) φ) (r.val * 128 + p.val))

/-- The committed top cells of the four response rows at an odd position. -/
def sTop (x : XA) (r : Fin 4) : Fin 128 → ℤ :=
  pack fun j => top 64 (z (mA p r) j + (((x r j).val : ℤ) - 32))

theorem cell5_B (o : O4) (φ : Phi4) (i : Fin 3) :
    cell5 z p o φ (rowB p i) = pack fun j => ((Df (dB p i).val (pF p φ i j)).val : ℤ) - 32 := by
  unfold cell5
  congr 1
  funext j
  rw [cellB, Df_val _ (dB p i).2]
  rfl

theorem cell5_even (hp : p.val % 2 = 0) (o : O4) (φ : Phi4) (r : Fin 4) :
    cell5 z p o φ (rowA r) =
      pack fun j => ((Dl (z (mA p r) j) (pO p o r j)).val : ℤ) - 32 := by
  unfold cell5
  congr 1
  funext j
  rw [cellA, hp, digit2_zero, Dl_val]
  rfl

theorem cell5_odd (hp : p.val % 2 = 1) (o : O4) (φ : Phi4) (r : Fin 4) :
    cell5 z p o φ (rowA r) = sTop z p (pO p o) r := by
  unfold cell5 sTop
  congr 1
  funext j
  rw [cellA, hp, digit2_one]
  rfl

theorem val_B (o : O4) (φ : Phi4) (u : U5) (τ : Fin 7 → TS) :
    ∑ i : Fin 3, dot (sgv (τ (rowB p i)).val) (cell5 z p o φ (rowB p i)) +
        (((u p k).val : ℤ) - 32) =
      valB (dB p) ((pF p φ, (pT p τ).2), u p k) := by
  simp only [cell5_B]
  rfl

theorem val_even (hp : p.val % 2 = 0) (o : O4) (φ : Phi4) (u : U5) (τ : Fin 7 → TS) :
    ∑ r : Fin 7, dot (sgv (τ r).val) (cell5 z p o φ r) + (((u p k).val : ℤ) - 32) =
      rowsVal (fun r j => Dl (z (mA p r) j) (pO p o r j)) (pT p τ).1 +
        valB (dB p) ((pF p φ, (pT p τ).2), u p k) := by
  rw [sum_rows p, add_assoc, val_B]
  simp only [cell5_even z p hp]
  rfl

theorem val_odd (hp : p.val % 2 = 1) (o : O4) (φ : Phi4) (u : U5) (τ : Fin 7 → TS) :
    ∑ r : Fin 7, dot (sgv (τ r).val) (cell5 z p o φ r) + (((u p k).val : ℤ) - 32) =
      ∑ r : Fin 4, dot (sgv ((pT p τ).1 r).val) (sTop z p (pO p o) r) +
        valB (dB p) ((pF p φ, (pT p τ).2), u p k) := by
  rw [sum_rows p, add_assoc, val_B]
  simp only [cell5_odd z p hp]
  rfl

end Values

/-! ## hr.md Lemma 4.3 for a fixed `z_4`: the range link -/

section Link

variable (z : Fin 256 → Fin 128 → ℤ)

/-- The failure of coefficient `(p, k)` of the L5 range test, with the L4 range and the L5
pool. -/
def Bpk (p k : Fin 128) (w : (O4 × Phi4) × (Pool5 × U5)) : Prop :=
  InRange (-2080) 2015 (yOf z w.1.1) ∧ ∃ m, poolMasks outerFilter 7 w.2.1 = some m ∧
    (∀ r, Outer (m r)) ∧
      Out (z5 (mkWit (yOf z w.1.1) w.1.2) m p k + (((w.2.2 p k).val : ℤ) - 32))

/-- Moving the pool to the last coordinate. -/
def poolLast : (O4 × Phi4) × (Pool5 × U5) ≃ ((O4 × Phi4) × U5) × Pool5 where
  toFun w := ((w.1, w.2.2), w.2.1)
  invFun v := (v.1.1, (v.2, v.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- One coefficient: the pool replaced by the signed shell and the product by a sum over the
coordinates. -/
theorem coef_le (p k : Fin 128) :
    uPr ((O4 × Phi4) × (Pool5 × U5)) (Bpk z p k) ≤
      (25 / 12) ^ 7 * uPr (((O4 × Phi4) × U5) × (Fin 7 → TS)) (fun w =>
        InRange (-2080) 2015 (yOf z w.1.1.1) ∧
          Out (∑ r : Fin 7, dot (sgv (w.2 r).val) (cell5 z p w.1.1.1 w.1.1.2 r) +
            (((w.1.2 p k).val : ℤ) - 32))) := by
  have h := coef_pool_le mem_outerMasks outerMasks_nonempty accFloor_le_outerMasks
    (α := (O4 × Phi4) × U5) (fun a => InRange (-2080) 2015 (yOf z a.1.1))
    (fun a r => cell5 z p a.1.1 a.1.2 r) (fun a => (((a.2 p k).val : ℤ) - 32)) k
  refine le_trans (le_of_eq ?_) h
  exact Bal.uPr (bal_equiv poolLast) fun w : ((O4 × Phi4) × U5) × Pool5 =>
    InRange (-2080) 2015 (yOf z w.1.1.1) ∧ ∃ m, poolMasks outerFilter 7 w.2 = some m ∧
      (∀ r, Outer (m r)) ∧ Out (∑ r, negMul (m r) (cell5 z p w.1.1.1 w.1.1.2 r) k +
        (((w.1.2 p k).val : ℤ) - 32))

theorem Kodd_nonneg : 0 ≤ Kodd := by
  unfold Kodd
  positivity

theorem coef_even (hE : EvenCoefficient) (p k : Fin 128) (hp : p.val % 2 = 0) :
    uPr ((O4 × Phi4) × (Pool5 × U5)) (Bpk z p k) ≤
      (25 / 12) ^ 7 * (1283716364298 / 10 ^ 20) := by
  refine (coef_le z p k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine uPr_comp_le (bal_projE p k) (fun w hw => ?_)
    (even_core hE (fun r j => z (mA p r) j) (dB p) fun i => by simp only [dB, hp, add_zero])
  have h := hw.2
  rw [val_even z p k hp] at h
  rw [projE_eq]
  exact h

/-- The energy of the four `z_4` elements under position `p`. -/
def Zp (p : Fin 128) : ℝ := ∑ r : Fin 4, ∑ j : Fin 128, (z (mA p r) j : ℝ) ^ 2

theorem sTop_abs (p : Fin 128) (x : XA)
    (hx : ∀ r j, -2080 ≤ z (mA p r) j + (((x r j).val : ℤ) - 32) ∧
      z (mA p r) j + (((x r j).val : ℤ) - 32) ≤ 2015) (r : Fin 4) (c : Fin 128) :
    |sTop z p x r c| ≤ 64 := by
  have h := pack_abs_le (l := fun j => top 64 (z (mA p r) j + (((x r j).val : ℤ) - 32)))
    (B := 32) (fun j => by
      have h1 := hx r j
      rw [top_eq (by norm_num), half_64, abs_le]
      constructor <;> omega) c
  exact h

/-- **hr.md Lemma 4.2 Step 1 on the model's cells**: the committed top cells of one odd
position have energy at most `φ(Z_p) = (√(2 Z_p)/64 + √896)²`. -/
theorem sTop_energy (p : Fin 128) (x : XA) :
    ∑ r : Fin 4, ∑ c : Fin 128, (sTop z p x r c : ℝ) ^ 2 ≤
      (√(2 * Zp z p) / 64 + √896) ^ 2 := by
  refine le_trans (le_of_eq ?_) (top_energy_le (fun r j => z (mA p r) j) x)
  refine sum_congr rfl fun r _ => ?_
  have h := congrArg (Int.cast : ℤ → ℝ)
    (pack_sq_sum fun j => top 64 (z (mA p r) j + (((x r j).val : ℤ) - 32)))
  rw [Int.cast_sum, Int.cast_sum] at h
  simp only [Int.cast_mul, Int.cast_pow] at h
  exact h

theorem coef_odd (hO : OddCoefficient) (p k : Fin 128) (hp : p.val % 2 = 1) :
    uPr ((O4 × Phi4) × (Pool5 × U5)) (Bpk z p k) ≤
      (25 / 12) ^ 7 * (Kodd * Real.exp (codd * (√(2 * Zp z p) / 64 + √896) ^ 2)) := by
  refine (coef_le z p k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine uPr_comp_le (bal_projO p k)
    (A := fun v : XA × ((Fin 4 → TS) × YB) =>
      (∀ r j, -2080 ≤ z (mA p r) j + (((v.1 r j).val : ℤ) - 32) ∧
        z (mA p r) j + (((v.1 r j).val : ℤ) - 32) ≤ 2015) ∧
      Out (∑ r : Fin 4, dot (sgv (v.2.1 r).val) (sTop z p v.1 r) + valB (dB p) v.2.2))
    (fun w hw => by
      have h := hw.2
      rw [val_odd z p k hp] at h
      rw [projO_eq]
      exact ⟨fun r j => hw.1 (mA p r) j, h⟩) ?_
  refine uPr_prod_le_of
    (fun x : XA => ∀ r j, -2080 ≤ z (mA p r) j + (((x r j).val : ℤ) - 32) ∧
      z (mA p r) j + (((x r j).val : ℤ) - 32) ≤ 2015)
    (fun (x : XA) (b : (Fin 4 → TS) × YB) =>
      Out (∑ r : Fin 4, dot (sgv (b.1 r).val) (sTop z p x r) + valB (dB p) b.2))
    (mul_nonneg Kodd_nonneg (Real.exp_pos _).le) fun x hx => ?_
  refine (odd_core hO (sTop z p x) (sTop_abs z p x hx) (dB p)
    fun i => by simp only [dB, hp]).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sTop_energy z p x) codd_nonneg)) Kodd_nonneg

/-- The even and the odd position number `e`. -/
def evP (e : Fin 64) : Fin 128 := ⟨2 * e.val, by have := e.isLt; omega⟩

def odP (e : Fin 64) : Fin 128 := ⟨2 * e.val + 1, by have := e.isLt; omega⟩

theorem parity_bij : Function.Bijective (Sum.elim evP odP) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  rintro (a | a) (b | b) h <;>
    simp only [Sum.elim_inl, Sum.elim_inr, evP, odP, Fin.mk.injEq] at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq] <;> omega

theorem sum_parity (g : Fin 128 → ℝ) : ∑ p, g p = ∑ e, g (evP e) + ∑ e, g (odP e) := by
  rw [← (Equiv.ofBijective _ parity_bij).sum_comp g, Fintype.sum_sum_type]
  rfl

/-- The odd positions partition the 256 response elements. -/
def elt (a : Fin 64 × Fin 4) : Fin 256 :=
  ⟨64 * a.2.val + a.1.val, by have := a.1.isLt; have := a.2.isLt; omega⟩

theorem elt_bij : Function.Bijective elt := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  rintro ⟨e, r⟩ ⟨e', r'⟩ h
  have h1 := congrArg Fin.val h
  simp only [elt] at h1
  have := e.isLt
  have := e'.isLt
  have he : e.val = e'.val := by omega
  have hr : r.val = r'.val := by omega
  rw [Fin.ext he, Fin.ext hr]

theorem mA_odP (e : Fin 64) (r : Fin 4) : mA (odP e) r = elt (e, r) := by
  apply Fin.ext
  simp only [mA, odP, elt]
  omega

/-- `Σ_p Z_p = ‖z_4‖²` over the odd positions. -/
theorem sum_Zp : ∑ e : Fin 64, Zp z (odP e) = (normSq z : ℝ) := by
  unfold Zp normSq
  rw [Int.cast_sum, ← (Equiv.ofBijective elt elt_bij).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => sum_congr rfl fun r _ => ?_
  rw [Int.cast_sum, mA_odP]
  refine sum_congr rfl fun j _ => ?_
  rw [Int.cast_pow]
  rfl

/-- **The range link** (hr.md Lemma 4.3 for a fixed `z_4`, with Lemmas 4.1 and 4.2 on the cells
of the model): for every `z_4` under the cap, over the response offset `o^(4)`, the fresh field
cells of `S_5` and one L5 attempt, the L4 range holds and the L5 range fails on the pool event
with probability at most `0.017913084 + 0.003845529`. -/
theorem rangeLink (hE : EvenCoefficient) (hO : OddCoefficient) :
    RangeLink (17913084 / 10 ^ 9 + 3845529 / 10 ^ 9) := by
  intro z hz
  have hU : uPr ((O4 × Phi4) × (Pool5 × U5)) (fun w =>
      InRange (-2080) 2015 (fun p k => z p k + ((w.1.1 p k).val - 32)) ∧
        bad5 (mkWit (fun p k => z p k + ((w.1.1 p k).val - 32)) w.1.2) w.2) ≤
      ∑ p : Fin 128, ∑ k : Fin 128, uPr ((O4 × Phi4) × (Pool5 × U5)) (Bpk z p k) := by
    refine (uPr_mono (B := fun w => ∃ p, ∃ k, Bpk z p k w) ?_).trans
      ((uPr_exists_le _).trans (sum_le_sum fun p _ => uPr_exists_le _))
    rintro w ⟨hG, m, hm, ho, hr⟩
    obtain ⟨p, hp⟩ := not_forall.1 hr
    obtain ⟨k, hk⟩ := not_forall.1 hp
    exact ⟨p, k, hG, m, hm, ho, hk⟩
  refine hU.trans ?_
  rw [sum_parity]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum fun e _ => sum_le_sum fun k _ =>
      coef_even z hE (evP e) k (by simp only [evP]; omega)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · refine odd_positions (fun e => Zp z (odP e))
      (fun e => (√(2 * Zp z (odP e)) / 64 + √896) ^ 2)
      (fun e => ∑ k : Fin 128, uPr ((O4 × Phi4) × (Pool5 × U5)) (Bpk z (odP e) k))
      (fun e => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ?_ (fun _ => le_rfl)
      fun e => ?_
    · rw [sum_Zp]
      exact_mod_cast hz
    · refine (sum_le_sum fun k _ =>
        coef_odd z hO (odP e) k (by simp only [odP]; omega)).trans (le_of_eq ?_)
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

/-- **Row `T_5in`, range state, for the exact filter** at `θ_5 = 0.12611`: at most `0.17398`,
from the two coefficient bounds of `L5Range.lean` and the L4 ratio of `L4Attempt.lean`. -/
theorem row5inSExact_final (hE : EvenCoefficient) (hO : OddCoefficient) {e4 : ℝ}
    (hR : L4RatioExact e4 (10083621 / 10 ^ 7)) :
    Row5inSExact e4 (12611 / 100000) (17398 / 10 ^ 5) :=
  row5inSExact_table hR (rangeLink hE hO)

end Link

end C1

end AkitaOffset
