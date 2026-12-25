import L3RowPrelude
import part1_tools
import part2_units
import part3_rowlaw
import part4_count
import part5_masks
import part6_rows

/-! ## The law of the low rows, the field rows and the offset: counts of the tails -/

open Finset Polynomial

open scoped Classical

noncomputable section

namespace L3Row

open TopRows AkitaOffset AkitaOffset.C1 ColexLaw OffsetDigit

/-- The indicator of a proposition. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_eq (P : Prop) [Decidable P] : (if P then (1 : ℝ) else 0) = ind P := by
  unfold ind
  by_cases h : P <;> simp [h]

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  unfold ind
  split_ifs <;> norm_num

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

theorem ind_true {P : Prop} (h : P) : ind P = 1 := by
  unfold ind
  simp only [h, ↓reduceIte]

theorem ind_false {P : Prop} (h : ¬P) : ind P = 0 := by
  unfold ind
  simp only [h, ↓reduceIte]

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hp : P
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]
    exact ind_nonneg Q

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [ind, hp, hq]

theorem uPr_eq_ind {α : Type} [Fintype α] (A : α → Prop) :
    uPr α A = (∑ x, ind (A x)) / Fintype.card α := by
  rw [uPr_def, Finset.natCast_card_filter]
  rfl

theorem mono_mul (a b : ℕ) : mono a * mono b = mono (a + b) := (pow_add _ _ _).symm

/-- A counting polynomial: the sum over the `x` with `E x` of `X^(m x)`. -/
def cpoly {α : Type} [Fintype α] (E : α → Prop) (m : α → ℕ) : ℝ[X] :=
  ∑ x : α, if E x then mono (m x) else 0

theorem cpoly_CN {α : Type} [Fintype α] (E : α → Prop) (m : α → ℕ) :
    CN (cpoly E m) :=
  CN.sum fun _ _ => CN.ite (CN.X_pow _) _

theorem cpoly_mul {α β : Type} [Fintype α] [Fintype β] (E : α → Prop)
    (m : α → ℕ) (E' : β → Prop) (m' : β → ℕ) :
    cpoly E m * cpoly E' m' =
      cpoly (fun p : α × β => E p.1 ∧ E' p.2) (fun p => m p.1 + m' p.2) := by
  unfold cpoly
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h1 : E a <;> by_cases h2 : E' b <;> simp [h1, h2, mono_mul]

theorem cpoly_prod {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (E : ι → α → Prop) (m : ι → α → ℕ) :
    ∏ i, cpoly (E i) (m i) =
      cpoly (fun x : ι → α => ∀ i, E i (x i)) (fun x => ∑ i, m i (x i)) := by
  unfold cpoly
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∀ i, E i (x i)
  · have h1 : ∀ i ∈ (univ : Finset ι), (if E i (x i) then mono (m i (x i)) else 0) =
        (X : ℝ[X]) ^ m i (x i) := fun i _ => by
      simp only [h i, ↓reduceIte]
      rfl
    rw [prod_congr rfl h1, ite_eq_left_of_eq_true _ _ (eq_true h), prod_pow_eq_pow_sum]
    rfl
  · have h' := h
    push Not at h'
    obtain ⟨i, hi⟩ := h'
    rw [prod_eq_zero (mem_univ i) (by simp only [hi, ↓reduceIte]),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem upR_cpoly {α : Type} [Fintype α] (E : α → Prop) (m : α → ℕ) (t : ℕ) :
    upR (cpoly E m) t = ∑ x : α, ind (E x ∧ t ≤ m x) := by
  unfold cpoly
  rw [upR_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : E x
  · simp only [h, ↓reduceIte, true_and]
    unfold mono
    rw [upR_X_pow, ind_eq]
  · simp only [h, ↓reduceIte, false_and]
    rw [upR_zero, ind_false not_false]

theorem loR_cpoly {α : Type} [Fintype α] (E : α → Prop) (m : α → ℕ) (t : ℕ) :
    loR (cpoly E m) t = ∑ x : α, ind (E x ∧ m x ≤ t) := by
  unfold cpoly
  rw [loR_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : E x
  · simp only [h, ↓reduceIte, true_and]
    unfold mono
    rw [loR_X_pow, ind_eq]
  · simp only [h, ↓reduceIte, false_and]
    rw [loR_zero, ind_false not_false]

theorem rowPoly_cpoly {D : Type} [Fintype D] (k : Fin 128) (cell : D → Fin 128 → ℤ) :
    rowPoly k cell = cpoly (fun p : Fin (2 ^ 129) × D => earlyM (mask31 p.1.val))
      (fun p => ex (rv k (mask31 p.1.val) (cell p.2))) := by
  unfold rowPoly cpoly
  refine sum_congr rfl fun p _ => ?_
  by_cases h : earlyM (mask31 p.1.val)
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]

/-- The law of the offset on `[-16, 15]`, shifted by 16. -/
def uPR : ℝ[X] := cpoly (fun _ : Fin 32 => True) (fun u => u.val)

theorem uPR_eq : (Pi3.uP).map (Nat.castRingHom ℝ) = uPR := by
  unfold Pi3.uP uPR cpoly mono
  rw [ksum_fin, Polynomial.map_sum]
  simp

theorem xPR_eq (k : Fin 128) (n : ℕ) :
    (Pi3.xP k.val n).map (Nat.castRingHom ℝ) = rowPR k ^ n * uPR := by
  unfold Pi3.xP rowPR
  rw [Polynomial.map_mul, Polynomial.map_pow, uPR_eq]

/-- The answers a low row reads: its mask candidate and the L2 offsets of its element. -/
abbrev CL : Type := Fin (2 ^ 129) × (Fin 128 → Fin 256)

/-- The answers a field row reads: its mask candidate and its field element. -/
abbrev CF : Type := Fin (2 ^ 129) × (Fin 128 → Zq)

/-- The answers the four low rows, `nF` field rows and the offset read. -/
abbrev Xz (nF : ℕ) : Type := ((Fin 4 → CL) × (Fin nF → CF)) × Fin 32

/-- Every mask of the low and field rows has its support in the cylinders `0..7`. -/
def EX {nF : ℕ} (x : Xz nF) : Prop :=
  ((∀ i, earlyM (mask31 (x.1.1 i).1.val)) ∧ ∀ i, earlyM (mask31 (x.1.2 i).1.val)) ∧ True

/-- The exponent of the low rows, the field rows and the offset: their value plus
`496 (4 + nF) + 16`. -/
def mX {nF : ℕ} (k : Fin 128) (δ : Fin 4 → Fin 2) (z : Fin 4 → Fin 128 → ℤ) (d : Fin 8)
    (x : Xz nF) : ℕ :=
  (∑ i, ex (rv k (mask31 (x.1.1 i).1.val) (lowCell (δ i) (z i) (x.1.1 i).2)) +
    ∑ i, ex (rv k (mask31 (x.1.2 i).1.val) (fCell d (x.1.2 i).2))) + x.2.val

/-- The generating polynomial of the low rows, the field rows and the offset. -/
def PX (nF : ℕ) (k : Fin 128) (δ : Fin 4 → Fin 2) (z : Fin 4 → Fin 128 → ℤ) (d : Fin 8) : ℝ[X] :=
  (∏ i : Fin 4, rowPoly k (lowCell (δ i) (z i))) * (∏ _i : Fin nF, rowPoly k (fCell d)) * uPR

theorem PX_eq (nF : ℕ) (k : Fin 128) (δ : Fin 4 → Fin 2) (z : Fin 4 → Fin 128 → ℤ) (d : Fin 8) :
    PX nF k δ z d = cpoly (EX (nF := nF)) (mX k δ z d) := by
  unfold PX uPR
  simp only [rowPoly_cpoly]
  have e1 := cpoly_prod (ι := Fin 4) (α := CL) (fun _ p => earlyM (mask31 p.1.val))
    (fun i p => ex (rv k (mask31 p.1.val) (lowCell (δ i) (z i) p.2)))
  have e2 := cpoly_prod (ι := Fin nF) (α := CF) (fun _ p => earlyM (mask31 p.1.val))
    (fun _ p => ex (rv k (mask31 p.1.val) (fCell d p.2)))
  rw [e1, e2, cpoly_mul]
  refine (cpoly_mul _ _ _ _).trans ?_
  unfold EX mX
  rfl

theorem rowPoly_CN {D : Type} [Fintype D] (k : Fin 128) (cell : D → Fin 128 → ℤ) :
    CN (rowPoly k cell) := by
  rw [rowPoly_cpoly]
  exact cpoly_CN _ _

/-- The constant of a low row against the rounded-up uniform row. -/
def cLow : ℝ := 16 ^ 128 / 2 ^ 97 * 2 ^ 678

/-- The constant of a field row against the rounded-up uniform row. -/
def cFld : ℝ := (qR / 16) ^ 128 * (2 ^ 32 / qR) ^ 62 / 2 ^ 97 * 2 ^ 678

theorem cLow_nonneg : 0 ≤ cLow := by
  unfold cLow
  exact mul_nonneg (div_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg zero_le_two _))
    (pow_nonneg zero_le_two _)

theorem cFld_nonneg : 0 ≤ cFld := by
  unfold cFld qR
  exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
    (pow_nonneg (by norm_num) _)) (pow_nonneg zero_le_two _)) (pow_nonneg zero_le_two _)

theorem lowRow_le' (K : Pi3.Pi3Kernel) (k : Fin 128) (δ : Fin 2) (z : Fin 128 → ℤ) :
    CLE (rowPoly k (lowCell δ z)) (cLow • rowPR k) := by
  have h := (lowRow_le k δ z).trans
    (CLE.smul (div_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg zero_le_two _)) (rowU_le K k))
  rw [smul_smul] at h
  exact h

theorem fRow_le' (K : Pi3.Pi3Kernel) (k : Fin 128) (d : Fin 8) :
    CLE (rowPoly k (fCell d)) (cFld • rowPR k) := by
  have h := (fRow_le k d).trans
    (CLE.smul (div_nonneg (mul_nonneg (pow_nonneg (by norm_num [qR]) _)
      (pow_nonneg (by norm_num [qR]) _)) (pow_nonneg zero_le_two _)) (rowU_le K k))
  rw [smul_smul] at h
  exact h

theorem PX_le (K : Pi3.Pi3Kernel) (nF : ℕ) (k : Fin 128) (δ : Fin 4 → Fin 2)
    (z : Fin 4 → Fin 128 → ℤ) (d : Fin 8) :
    CLE (PX nF k δ z d)
      ((cLow ^ 4 * cFld ^ nF) • (Pi3.xP k.val (4 + nF)).map (Nat.castRingHom ℝ)) := by
  have h1 : CLE (∏ i : Fin 4, rowPoly k (lowCell (δ i) (z i))) (∏ _i : Fin 4, cLow • rowPR k) :=
    CLE.prod (fun i _ => rowPoly_CN k _) fun i _ => lowRow_le' K k (δ i) (z i)
  have h2 : CLE (∏ _i : Fin nF, rowPoly k (fCell d)) (∏ _i : Fin nF, cFld • rowPR k) :=
    CLE.prod (fun i _ => rowPoly_CN k _) fun i _ => fRow_le' K k d
  have h3 := CLE.mul (CN.mul (CN.prod fun i _ => rowPoly_CN k (lowCell (δ i) (z i)))
    (CN.prod fun (_ : Fin nF) _ => rowPoly_CN k (fCell d))) (cpoly_CN _ _)
    (CLE.mul (CN.prod fun i _ => rowPoly_CN k (lowCell (δ i) (z i)))
      (CN.prod fun (_ : Fin nF) _ => rowPoly_CN k (fCell d)) h1 h2) (CLE.refl uPR)
  have e : (∏ _i : Fin 4, cLow • rowPR k) * (∏ _i : Fin nF, cFld • rowPR k) * uPR =
      (cLow ^ 4 * cFld ^ nF) • (Pi3.xP k.val (4 + nF)).map (Nat.castRingHom ℝ) := by
    rw [xPR_eq, prod_const, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
      _root_.smul_pow, _root_.smul_pow, smul_mul_smul_comm, smul_mul_assoc, pow_add]
  rw [e] at h3
  exact h3

theorem kappa_arith (A B r N : ℝ) (nF : ℕ) :
    (A / 2 ^ 60) ^ 4 * (B * r ^ 62 / 2 ^ 60) ^ nF * N =
      A ^ 4 * B ^ nF * 32 * (r ^ (62 * nF) * N / (2 ^ (60 * (4 + nF)) * 32)) := by
  have e : (2 : ℝ) ^ (60 * (4 + nF)) = 2 ^ (60 * 4) * 2 ^ (60 * nF) := by rw [← pow_add, mul_add]
  rw [div_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, e]
  field_simp

set_option exponentiation.threshold 2048 in
theorem cLow_eq : cLow = 2 ^ 129 * 256 ^ 128 / 2 ^ 60 := by
  unfold cLow
  norm_num

set_option exponentiation.threshold 2048 in
theorem cFld_eq : cFld = 2 ^ 129 * qR ^ 128 * (2 ^ 32 / qR) ^ 62 / 2 ^ 60 := by
  unfold cFld
  generalize (2 ^ 32 / qR : ℝ) ^ 62 = r
  rw [div_pow]
  ring

theorem card_Xz (nF : ℕ) : (Fintype.card (Xz nF) : ℝ) =
    (2 ^ 129 * 256 ^ 128) ^ 4 * (2 ^ 129 * qR ^ 128) ^ nF * 32 := by
  have h : Fintype.card (Xz nF) = ((2 ^ 129 * 256 ^ 128) ^ 4 * (2 ^ 129 * q ^ 128) ^ nF) * 32 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hq : ((q : ℕ) : ℝ) = qR := by norm_num [q, qR]
  simp only [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hq]

/-- The upper tail of the low rows, the field rows and the offset. -/
theorem X_up (K : Pi3.Pi3Kernel) (nF : ℕ) (k : Fin 128) (δ : Fin 4 → Fin 2)
    (z : Fin 4 → Fin 128 → ℤ) (d : Fin 8) (t : ℕ) :
    ∑ x : Xz nF, ind (EX x ∧ t ≤ mX k δ z d x) ≤
      Fintype.card (Xz nF) * ((2 ^ 32 / qR) ^ (62 * nF) *
        (Pi3.upN (Pi3.xP k.val (4 + nF)) t : ℝ) / (2 ^ (60 * (4 + nF)) * 32)) := by
  rw [← upR_cpoly, ← PX_eq, card_Xz, ← kappa_arith, ← cLow_eq, ← cFld_eq, ← upR_natMap,
    ← upR_smul]
  exact upR_mono (PX_le K nF k δ z d) t

/-- The lower tail of the low rows, the field rows and the offset. -/
theorem X_lo (K : Pi3.Pi3Kernel) (nF : ℕ) (k : Fin 128) (δ : Fin 4 → Fin 2)
    (z : Fin 4 → Fin 128 → ℤ) (d : Fin 8) (t : ℕ) :
    ∑ x : Xz nF, ind (EX x ∧ mX k δ z d x ≤ t) ≤
      Fintype.card (Xz nF) * ((2 ^ 32 / qR) ^ (62 * nF) *
        (Pi3.loN (Pi3.xP k.val (4 + nF)) t : ℝ) / (2 ^ (60 * (4 + nF)) * 32)) := by
  rw [← loR_cpoly, ← PX_eq, card_Xz, ← kappa_arith, ← cLow_eq, ← cFld_eq, ← loR_natMap,
    ← loR_smul]
  exact loR_mono (PX_le K nF k δ z d) t

end L3Row
