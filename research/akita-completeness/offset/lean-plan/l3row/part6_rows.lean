import L3RowPrelude
import part1_tools
import part2_units
import part3_rowlaw
import part4_count
import part5_masks

/-! ## The law of one offset row on the cylinders `0..7`: uniform digits, low digits of `y_2`,
field digits (field-digit domination) -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset.C1 ColexLaw OffsetDigit

/-- The uniform-digit row law on the cylinders `0..7`, with real coefficients. -/
def rowU (k : Fin 128) : ℝ[X] := (Pi3.rowGF Pi3.cntU 16 k.val).map (Nat.castRingHom ℝ)

/-- The rounded-up row law of `Pi3Rows.lean`, with real coefficients. -/
def rowPR (k : Fin 128) : ℝ[X] := (Pi3.rowP k.val).map (Nat.castRingHom ℝ)

/-- The cell of digit codes `d`: digit `d j - 8`. -/
def cellU (d : Fin 128 → Fin 16) (j : Fin 128) : ℤ := ((d j).val : ℤ) - 8

theorem cellU_mem (d : Fin 128 → Fin 16) (j : Fin 128) : -8 ≤ cellU d j ∧ cellU d j ≤ 7 := by
  have := (d j).isLt
  unfold cellU
  constructor <;> omega

theorem coeff_ite_pow (c : Prop) (m n : ℕ) :
    (if c then (X : ℝ[X]) ^ m else 0).coeff n = if c ∧ m = n then 1 else 0 := by
  by_cases hc : c <;> by_cases hm : m = n <;> simp [hc, hm, coeff_X_pow, eq_comm]

/-- The real value of a coefficient of a polynomial with natural coefficients. -/
def cz (p : ℕ[X]) (n : ℕ) : ℝ := ((p.coeff n : ℕ) : ℝ)

theorem cz_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ[X]) (n : ℕ) :
    cz (∑ i ∈ s, f i) n = ∑ i ∈ s, cz (f i) n := by simp [cz]

theorem cz_X (m n : ℕ) : cz ((X : ℕ[X]) ^ m) n = if m = n then 1 else 0 := by
  by_cases h : m = n <;> simp [cz, coeff_X_pow, h, eq_comm]

theorem natmap_coeff (p : ℕ[X]) (n : ℕ) : (p.map (Nat.castRingHom ℝ)).coeff n = cz p n := by
  simp [cz]

theorem rowU_coeff (k : Fin 128) (n : ℕ) : (rowU k).coeff n =
    ∑ c ∈ range 8, ∑ B ∈ (cylN c).free.powersetCard (cylN c).kk, ∑ e : Fin 128 → Bool,
      ∑ d : Fin 128 → Fin 16,
        if ex (rv k (maskOf ((cylN c).fixed ∪ B) e) (cellU d)) = n then (1 : ℝ) else 0 := by
  unfold rowU
  rw [natmap_coeff, rowGF_count, cz_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [cz_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [cz_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [cz_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [cz_X]
  rfl

theorem rowU_coeff_high (k : Fin 128) {n : ℕ} (hn : 993 ≤ n) : (rowU k).coeff n = 0 := by
  rw [rowU_coeff]
  refine sum_eq_zero fun c hc => sum_eq_zero fun B hB => sum_eq_zero fun e _ =>
    sum_eq_zero fun d _ => ?_
  have hcard : #(suppM (maskOf ((cylN c).fixed ∪ B) e)) = 31 := by
    rw [suppM_maskOf]
    exact earlyS_card ⟨c, hc, B, hB, rfl⟩
  have h := rv_abs_le k _ (cellU d) (maskOf_abs _ e) hcard (cellU_mem d)
  rw [abs_le] at h
  have hne : ex (rv k (maskOf ((cylN c).fixed ∪ B) e) (cellU d)) ≠ n := by
    unfold ex
    omega
  simp only [hne, ↓reduceIte]

theorem cle_of_window (c : ℝ) (hc : 0 ≤ c) (U : ℝ[X]) (p : ℕ[X])
    (h1 : ∀ n, n < 1024 → U.coeff n ≤ c * cz p n) (h2 : ∀ n, 993 ≤ n → U.coeff n = 0) :
    CLE U (c • p.map (Nat.castRingHom ℝ)) := by
  intro n
  rw [coeff_smul_r, natmap_coeff]
  by_cases hn : n < 1024
  · exact h1 n hn
  · rw [h2 n (by omega)]
    exact mul_nonneg hc (Nat.cast_nonneg _)

/-- `rowU ≤ 2^678 rowPR` coefficientwise. -/
theorem rowU_le (K : Pi3.Pi3Kernel) (k : Fin 128) : CLE (rowU k) ((2 : ℝ) ^ 678 • rowPR k) := by
  refine cle_of_window _ (pow_nonneg zero_le_two _) _ _ (fun n hn => ?_)
    fun n hn => rowU_coeff_high k hn
  have h := K.rowGF_le_rowP k.val n hn
  unfold rowU
  rw [natmap_coeff]
  have h3 := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h3
  exact h3

/-! ### A row with any digit source -/

/-- The monomial `X^m`. -/
def mono (m : ℕ) : ℝ[X] := X ^ m

theorem coeff_mono (m n : ℕ) : (mono m).coeff n = if m = n then 1 else 0 := by
  by_cases h : m = n <;> simp [mono, coeff_X_pow, h, eq_comm]

/-- A coefficient of a real polynomial. -/
def cf (P : ℝ[X]) (n : ℕ) : ℝ := P.coeff n

theorem cf_eq (P : ℝ[X]) (n : ℕ) : P.coeff n = cf P n := rfl

theorem cf_sum_ite_mono {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (m : ι → ℕ) (n : ℕ) : cf (∑ i ∈ s, if P i then mono (m i) else 0) n =
      ∑ i ∈ s, if P i then (if m i = n then (1 : ℝ) else 0) else 0 := by
  unfold cf
  rw [coeff_fsum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : P i
  · simp only [h, ↓reduceIte, coeff_mono]
  · simp only [h, ↓reduceIte, coeff_zero]

/-- The law of one row on the cylinders `0..7`: the sum over the candidates with an early support
and the digit sources `δ` of `X^(value + 496)`. -/
def rowPoly {D : Type} [Fintype D] (k : Fin 128) (cell : D → Fin 128 → ℤ) : ℝ[X] :=
  ∑ p : Fin (2 ^ 129) × D,
    if earlyM (mask31 p.1.val) then mono (ex (rv k (mask31 p.1.val) (cell p.2))) else 0

theorem rowPoly_coeff {D : Type} [Fintype D] (k : Fin 128) (cell : D → Fin 128 → ℤ) (n : ℕ) :
    (rowPoly k cell).coeff n = ∑ c : Fin (2 ^ 129), if earlyM (mask31 c.val) then
      ∑ δ : D, (if ex (rv k (mask31 c.val) (cell δ)) = n then (1 : ℝ) else 0) else 0 := by
  rw [cf_eq]
  unfold rowPoly
  rw [cf_sum_ite_mono, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  by_cases he : earlyM (mask31 c.val)
  · simp only [he, ↓reduceIte]
  · simp only [he, ↓reduceIte, sum_const_zero]

theorem rowPoly_le {D : Type} [Fintype D] (k : Fin 128) (cell : D → Fin 128 → ℤ) (κ : ℝ)
    (h : ∀ (A : Finset (Fin 128)) (e : Fin 128 → Bool) (n : ℕ), #A = 31 →
      (∑ δ : D, if ex (rv k (maskOf A e) (cell δ)) = n then (1 : ℝ) else 0) ≤
        κ * ∑ d : Fin 128 → Fin 16, if ex (rv k (maskOf A e) (cellU d)) = n then (1 : ℝ) else 0) :
    CLE (rowPoly k cell) ((κ / 2 ^ 97) • rowU k) := by
  intro n
  rw [coeff_smul_r, rowU_coeff, rowPoly_coeff]
  refine (early_mask_sum (fun m => ∑ δ : D, if ex (rv k m (cell δ)) = n then (1 : ℝ) else 0)
    fun m => sum_nonneg fun δ _ => by split_ifs <;> norm_num).trans ?_
  rw [div_mul_eq_mul_div, mul_sum]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine sum_le_sum fun c hc => ?_
  rw [mul_sum]
  refine sum_le_sum fun B hB => ?_
  rw [mul_sum]
  exact sum_le_sum fun e _ => h _ e n (earlyS_card ⟨c, hc, B, hB, rfl⟩)

/-! ### Digit sources given by codes -/

/-- If every code value has exactly `M` preimages in each coordinate, the code vector of a uniform
source is uniform. -/
theorem sum_codes_eq {ι α δ : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype δ]
    (ψ : ι → α → δ) (M : ℕ) (hM : ∀ i e, #(univ.filter fun a => ψ i a = e) = M)
    (F : (ι → δ) → ℝ) :
    ∑ v : ι → α, F (fun i => ψ i (v i)) = (M : ℝ) ^ Fintype.card ι * ∑ d : ι → δ, F d := by
  rw [← sum_fiberwise (s := univ) (g := fun v : ι → α => fun i => ψ i (v i)), mul_sum]
  refine sum_congr rfl fun d _ => ?_
  have hfib : (univ.filter fun v : ι → α => (fun i => ψ i (v i)) = d) =
      Fintype.piFinset fun i => univ.filter fun a => ψ i a = d i := by
    ext v
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, hfib,
    Fintype.card_piFinset, nsmul_eq_mul]
  simp only [hM, prod_const, card_univ]
  push_cast
  rfl

/-- The code of low digit `δ` (0 or 1) of `y_2 = z + u - 136`: the digit is the code minus 8. -/
def lowCode (δ : Fin 2) (z : ℤ) (u : Fin 256) : Fin 16 :=
  if δ = 0 then ⟨(lowPart z u).val % 16, Nat.mod_lt _ (by norm_num)⟩
  else ⟨(lowPart z u).val / 16, by have := (lowPart z u).isLt; omega⟩

theorem card_low0 : ∀ e : Fin 16, #(univ.filter fun w : Fin 256 =>
    (⟨w.val % 16, Nat.mod_lt _ (by norm_num)⟩ : Fin 16) = e) = 16 := by decide +kernel

theorem card_low1 : ∀ e : Fin 16, #(univ.filter fun w : Fin 256 =>
    (⟨w.val / 16, by have := w.isLt; omega⟩ : Fin 16) = e) = 16 := by decide +kernel

theorem lowCode_card (δ : Fin 2) (z : ℤ) (e : Fin 16) :
    #(univ.filter fun u : Fin 256 => lowCode δ z u = e) = 16 := by
  by_cases hδ : δ = 0
  · refine Eq.trans (Finset.card_bijective (lowPart z) (lowPart_bijective z) fun u => ?_)
      (card_low0 e)
    simp [lowCode, hδ]
  · refine Eq.trans (Finset.card_bijective (lowPart z) (lowPart_bijective z) fun u => ?_)
      (card_low1 e)
    simp [lowCode, hδ]

/-- The cell of low digits `δ` of the response coefficients `z j + u j - 136`. -/
def lowCell (δ : Fin 2) (z : Fin 128 → ℤ) (u : Fin 128 → Fin 256) : Fin 128 → ℤ :=
  cellU fun j => lowCode δ (z j) (u j)

theorem lowRow_le (k : Fin 128) (δ : Fin 2) (z : Fin 128 → ℤ) :
    CLE (rowPoly k (lowCell δ z)) (((16 : ℝ) ^ 128 / 2 ^ 97) • rowU k) := by
  refine rowPoly_le k _ _ fun A e n _ => le_of_eq ?_
  have h := sum_codes_eq (fun j : Fin 128 => lowCode δ (z j)) 16
    (fun j e => by convert lowCode_card δ (z j) e)
    fun d => if ex (rv k (maskOf A e) (cellU d)) = n then (1 : ℝ) else 0
  rw [Fintype.card_fin] at h
  exact_mod_cast h

/-- The code of base-16 digit `i` of a field element. -/
def fCode (i : Fin 8) (v : Zq) : Fin 16 :=
  ⟨(digit 16 8 (fieldRep 16 8 v) i.val + 8).toNat, by
    have := FieldDigits.digit16_mem v i
    omega⟩

/-- The cell of digits `i` of 128 field elements. -/
def fCell (i : Fin 8) (v : Fin 128 → Zq) (j : Fin 128) : ℤ := digit 16 8 (fieldRep 16 8 (v j)) i.val

theorem fCell_eq (i : Fin 8) (v : Fin 128 → Zq) : fCell i v = cellU fun j => fCode i (v j) := by
  funext j
  have := FieldDigits.digit16_mem (v j) i
  simp only [fCell, cellU, fCode]
  omega

theorem law16_le : ∀ i : Fin 8, ∀ e : Fin 16,
    (FieldDigits.law16.getD i.val []).getD e.val 0 ≤ 2 ^ 28 := by decide +kernel

/-- Each value of a base-16 field digit is taken by at most `2^28` field elements. -/
theorem fCode_card (i : Fin 8) (e : Fin 16) : #(univ.filter fun v : Zq => fCode i v = e) ≤ 2 ^ 28 := by
  have h := FieldDigits.marginal16 i e
  have h2 := law16_le i e
  have h3 : (univ.filter fun v : Zq => fCode i v = e) =
      univ.filter fun v : Zq => digit 16 8 (fieldRep 16 8 v) i.val = ((e : ℕ) : ℤ) - 8 := by
    ext v
    have := FieldDigits.digit16_mem v i
    simp only [mem_filter, mem_univ, true_and, fCode, Fin.ext_iff]
    omega
  rw [h3]
  have h4 : (#(univ.filter fun v : Zq => digit 16 8 (fieldRep 16 8 v) i.val = ((e : ℕ) : ℤ) - 8) : ℤ)
      ≤ 2 ^ 28 := h ▸ h2
  exact_mod_cast h4

/-- The logical digits that the hit coordinates of the support `A` read at coefficient `k`. -/
def readS (k : Fin 128) (A : Finset (Fin 128)) : Finset (Fin 128) :=
  A.biUnion fun i => univ.filter fun a => pc a (k - i) ≠ 0

theorem pc_col_card : ∀ p : Fin 128, #(univ.filter fun a : Fin 128 => pc a p ≠ 0) ≤ 2 := by
  decide +kernel

theorem readS_card (k : Fin 128) (A : Finset (Fin 128)) (hA : #A = 31) : #(readS k A) ≤ 62 := by
  refine (card_biUnion_le_card_mul _ _ 2 fun i _ => pc_col_card (k - i)).trans ?_
  rw [hA]

theorem rv_congr (k : Fin 128) (A : Finset (Fin 128)) (e : Fin 128 → Bool) (l l' : Fin 128 → ℤ)
    (h : ∀ a ∈ readS k A, l a = l' a) : rv k (maskOf A e) l = rv k (maskOf A e) l' := by
  unfold rv nega
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · have hp : pack128.pack l (k - i) = pack128.pack l' (k - i) := by
      rw [pack128_pack, pack128_pack, pack_eq, pack_eq]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : pc a (k - i) = 0
      · rw [ha, zero_mul, zero_mul]
      · rw [h a (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, ha⟩⟩)]
    unfold aligned
    rw [hp]
  · simp [maskOf, hi]

/-- `q = 2^32 - 99` as a real number. -/
def qR : ℝ := 4294967197

/-- **Field-digit domination.** A row of field digits has law at most `(2^32 / q)^62` times the
uniform-digit row, coefficientwise, after normalisation. -/
theorem fRow_le (k : Fin 128) (i : Fin 8) :
    CLE (rowPoly k (fCell i)) (((qR / 16) ^ 128 * (2 ^ 32 / qR) ^ 62 / 2 ^ 97) • rowU k) := by
  refine rowPoly_le k _ _ fun A e n hA => ?_
  let F : (Fin 128 → Fin 16) → ℝ := fun d => if ex (rv k (maskOf A e) (cellU d)) = n then 1 else 0
  have hF : ∀ d, 0 ≤ F d := fun d => by
    simp only [F]
    split_ifs <;> norm_num
  have hR : ∀ d d' : Fin 128 → Fin 16, (∀ a ∈ readS k A, d a = d' a) → F d = F d' := by
    intro d d' hdd
    simp only [F]
    rw [rv_congr k A e (cellU d) (cellU d') fun a ha => by unfold cellU; rw [hdd a ha]]
  have h := dom_sum (ι := Fin 128) (fCode i) (2 ^ 28)
    (fun e => by convert fCode_card i e) F hF (readS k A) hR
  have hr := readS_card k A hA
  rw [Fintype.card_fin, Fintype.card_fin, ZMod.card] at h
  simp only [fCell_eq]
  set r := #(readS k A) with hr'
  set S := ∑ d : Fin 128 → Fin 16, F d with hS
  have hS0 : 0 ≤ S := sum_nonneg fun d _ => hF d
  set T := ∑ v : Fin 128 → Zq, F fun j => fCode i (v j) with hT
  have hq : ((q : ℕ) : ℝ) = qR := by norm_num [q, qR]
  have h16 : ((16 : ℕ) : ℝ) = 16 := by norm_num
  have h28 : (((2 ^ 28 : ℕ) : ℕ) : ℝ) = 2 ^ 28 := by norm_num
  rw [hq, h16, h28] at h
  have hqpos : (0 : ℝ) < qR := by norm_num [qR]
  have hρ : (1 : ℝ) ≤ 2 ^ 32 / qR := by
    rw [le_div_iff₀ hqpos]
    norm_num [qR]
  have e1 : ((2 : ℝ) ^ 28) ^ r * qR ^ (128 - r) =
      (16 : ℝ) ^ (128 - r) * ((qR / 16) ^ 128 * (2 ^ 32 / qR) ^ r) := by
    have e128 : (qR / 16) ^ 128 = (qR / 16) ^ r * (qR / 16) ^ (128 - r) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega : r ≤ 128)]
    rw [e128, mul_assoc, mul_comm ((qR / 16) ^ (128 - r)), ← mul_assoc ((qR / 16) ^ r),
      ← mul_pow, ← mul_assoc, mul_comm ((16 : ℝ) ^ (128 - r)), mul_assoc, ← mul_pow]
    have a1 : qR / 16 * (2 ^ 32 / qR) = 2 ^ 28 := by
      field_simp
      norm_num
    have a2 : (16 : ℝ) * (qR / 16) = qR := by ring
    rw [a1, a2]
  rw [e1, mul_assoc] at h
  have h2 := le_of_mul_le_mul_left h (by positivity : (0 : ℝ) < 16 ^ (128 - r))
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ hS0)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ hr) (by positivity)

end L3Row
