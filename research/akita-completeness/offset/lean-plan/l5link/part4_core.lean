namespace AkitaOffset

namespace C1

open OffsetDigit L5Range

/-! ## The statements taken from `L5Range.lean`

`L5Range.lean` proves both (`L5Range.even_coefficient`, `L5Range.odd_coefficient`); its check
takes 11 minutes and 23 GB, so they are hypotheses here, with the text of those theorems. -/

/-- The statement of `L5Range.even_coefficient` (hr.md Lemma 4.1, one coefficient). -/
def EvenCoefficient : Prop :=
  outW 64 32 48 cntsE (-2080) 2015 * 10 ^ 20 ≤ 1283716364298 * goodW 64 32 48 cntsE

/-- The statement of `L5Range.odd_coefficient` (hr.md Lemma 4.2, one coefficient). -/
def OddCoefficient : Prop :=
  ∀ (s : Fin 4 → Fin 128 → ℤ) (_ : ∀ r i, |s r i| ≤ 64),
    ∑ c ∈ shellTs 128 31 4, (outWy 64 32 48 cntsO (-2080) 2015 (topSum s c) : ℝ) ≤
      Kodd * Real.exp (codd * ∑ r, ∑ i, (s r i : ℝ) ^ 2) * goodW 64 32 48 cntsO *
        (shellN 128 31 : ℝ) ^ 4

/-! ## The two coefficient laws on product spaces -/

section Core

/-- The range failure of one coefficient. -/
def Out (v : ℤ) : Prop := ¬ (-2080 ≤ v ∧ v ≤ 2015)

/-- One coefficient of `n` fold rows with digit indices `d r j` under the masks `t`. -/
def rowsVal {n : ℕ} (d : Fin n → Fin 128 → Fin 64) (t : Fin n → TS) : ℤ :=
  ∑ r, dot (sgv (t r).val) (pack fun j => ((d r j).val : ℤ) - 32)

/-- A block of rows and the offset, counted on its sources. -/
theorem block_sum {n : ℕ} {V : Type} [Fintype V] (D : Fin n → Fin 128 → V → Fin 64)
    (cnts : Fin n → ℕ → ℕ)
    (hD : ∀ r j (e : Fin 64), #(univ.filter fun v => D r j v = e) = cnts r e.val) (G : ℤ → ℕ) :
    ∑ x : Fin n → Fin 128 → V, ∑ t : Fin n → TS, ∑ u : Fin 64,
        G (rowsVal (fun r j => D r j (x r j)) t + ((u.val : ℤ) - 32)) = genW cnts G :=
  block_count D cnts hD G

/-- Two blocks of rows with different sources and the offset, counted on their sources. -/
theorem two_blocks {a b : ℕ} {VA VB : Type} [Fintype VA] [Fintype VB]
    (DA : Fin a → Fin 128 → VA → Fin 64) (cA : Fin a → ℕ → ℕ)
    (hA : ∀ r j (e : Fin 64), #(univ.filter fun v => DA r j v = e) = cA r e.val)
    (DB : Fin b → Fin 128 → VB → Fin 64) (cB : Fin b → ℕ → ℕ)
    (hB : ∀ r j (e : Fin 64), #(univ.filter fun v => DB r j v = e) = cB r e.val)
    (cnts : Fin (a + b) → ℕ → ℕ) (h1 : ∀ r, cnts (Fin.castAdd b r) = cA r)
    (h2 : ∀ i, cnts (Fin.natAdd a i) = cB i) (G : ℤ → ℕ) :
    ∑ xA : Fin a → Fin 128 → VA, ∑ tA : Fin a → TS,
      ∑ xB : Fin b → Fin 128 → VB, ∑ tB : Fin b → TS, ∑ u : Fin 64,
        G (rowsVal (fun r j => DA r j (xA r j)) tA +
          (rowsVal (fun r j => DB r j (xB r j)) tB + ((u.val : ℤ) - 32))) = genW cnts G := by
  have hB' : ∀ Y : ℤ, ∑ xB : Fin b → Fin 128 → VB, ∑ tB : Fin b → TS, ∑ u : Fin 64,
      G (Y + (rowsVal (fun r j => DB r j (xB r j)) tB + ((u.val : ℤ) - 32))) =
        genW cB fun v => G (Y + v) := fun Y => block_sum DB cB hB fun v => G (Y + v)
  have hA' := rows_count DA cA hA fun ρ => genW cB fun v => G (∑ r, zRow (ρ r) + v)
  rw [genW_split cnts G]
  simp only [h1, h2]
  rw [← hA']
  refine sum_congr rfl fun xA _ => sum_congr rfl fun tA _ => ?_
  rw [hB']
  simp only [zRow_rowOf]
  rfl

/-- The digit laws by digit number. -/
def cntD (d : ℕ) : ℕ → ℕ :=
  if d = 0 then cntF0 else if d = 1 then cntF1 else if d = 5 then cntF5 else cntF2

theorem law64_cntD : ∀ (i : Fin 6) (e : Fin 64),
    (FieldDigits.law64.getD i []).getD e 0 = ((cntD i.val e.val : ℕ) : ℤ) := by
  decide +kernel

/-- The counts `L5Range.lean` uses are the marginal laws of `FieldDigits.marginal64`. -/
theorem Df_count (i : Fin 6) (e : Fin 64) :
    #(univ.filter fun v : Zq => Df i.val v = e) = cntD i.val e.val := by
  have h := FieldDigits.marginal64 i e
  rw [law64_cntD] at h
  have hset : (univ.filter fun v : Zq => Df i.val v = e) =
      univ.filter fun v : Zq => digit 64 6 (fieldRep 64 6 v) i = ((e : ℕ) : ℤ) - 32 := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    have hv := Df_val v i.2
    constructor
    · intro he
      rw [← hv, he]
    · intro he
      apply Fin.ext
      omega
  rw [hset]
  exact_mod_cast h

abbrev XA : Type := Fin 4 → Fin 128 → Fin 64

abbrev XB : Type := Fin 3 → Fin 128 → Zq

/-- The sources of the three field rows and the offset of one coefficient. -/
abbrev YB : Type := (XB × (Fin 3 → TS)) × Fin 64

/-- The three field rows with digit numbers `dg` and the offset, at one coefficient. -/
def valB (dg : Fin 3 → Fin 6) (y : YB) : ℤ :=
  rowsVal (fun i j => Df (dg i).val (y.1.1 i j)) y.1.2 + ((y.2.val : ℤ) - 32)

theorem cntsE_A : ∀ r : Fin 4, cntsE (Fin.castAdd 3 r) = cntU := by
  intro r
  fin_cases r <;> rfl

theorem cntsE_B : ∀ i : Fin 3, cntsE (Fin.natAdd 4 i) = cntD (2 * i.val) := by
  intro i
  fin_cases i <;> rfl

theorem cntsO_eq : ∀ i : Fin 3, cntsO i = cntD (2 * i.val + 1) := by
  intro i
  fin_cases i <;> rfl

theorem card_eq_sum_one (α : Type) [Fintype α] : Fintype.card α = ∑ _a : α, 1 := by
  rw [sum_const, card_univ, smul_eq_mul, mul_one]

/-- **Even positions, one coefficient, on the sources.** Four rows of low digits of `c + o` with
`o` uniform, three field rows with digits 0, 2, 4, the offset, and seven masks uniform on the
signed shell. -/
theorem even_core (hE : EvenCoefficient) (c : Fin 4 → Fin 128 → ℤ) (dg : Fin 3 → Fin 6)
    (hdg : ∀ i, (dg i).val = 2 * i.val) :
    uPr ((XA × (Fin 4 → TS)) × YB) (fun ω =>
      Out (rowsVal (fun r j => Dl (c r j) (ω.1.1 r j)) ω.1.2 + valB dg ω.2)) ≤
      1283716364298 / 10 ^ 20 := by
  have key : ∀ G : ℤ → ℕ, ∑ ω : (XA × (Fin 4 → TS)) × YB,
      G (rowsVal (fun r j => Dl (c r j) (ω.1.1 r j)) ω.1.2 + valB dg ω.2) = genW cntsE G := by
    intro G
    have h := two_blocks (a := 4) (b := 3) (fun r j v => Dl (c r j) v) (fun _ => cntU)
      (fun r j e => Dl_count (c r j) e) (fun i _ v => Df (dg i).val v)
      (fun i => cntD (dg i).val) (fun i _ e => Df_count (dg i) e) cntsE cntsE_A
      (fun i => by rw [cntsE_B, hdg]) G
    refine (Fintype.sum_prod_type _).trans ((Fintype.sum_prod_type _).trans ?_)
    refine Eq.trans ?_ h
    refine sum_congr rfl fun xA _ => sum_congr rfl fun tA _ => ?_
    exact (Fintype.sum_prod_type _).trans (Fintype.sum_prod_type _)
  refine uPr_le_of_card _ ?_
  have e1 : (genW cntsE fun v => ind (Out v)) = outW 64 32 48 cntsE (-2080) 2015 :=
    (outW_eq cntsE (-2080) 2015).symm
  rw [card_filter_ind, key fun v => ind (Out v), card_eq_sum_one, key fun _ => 1, e1, ← goodW_eq]
  have hE' : outW 64 32 48 cntsE (-2080) 2015 * 10 ^ 20 ≤
      1283716364298 * goodW 64 32 48 cntsE := hE
  have h := (Nat.cast_le (α := ℝ)).2 hE'
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h
  simp only [Nat.cast_ofNat] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact h

/-- **Odd positions, one coefficient, on the sources.** Four rows with fixed cells `s`,
`|s| ≤ 64`, three field rows with digits 1, 3, 5, the offset, and seven masks uniform on the
signed shell. -/
theorem odd_core (hO : OddCoefficient) (s : Fin 4 → Fin 128 → ℤ) (hs : ∀ r x, |s r x| ≤ 64)
    (dg : Fin 3 → Fin 6) (hdg : ∀ i, (dg i).val = 2 * i.val + 1) :
    uPr ((Fin 4 → TS) × YB) (fun ω =>
      Out (∑ r, dot (sgv (ω.1 r).val) (s r) + valB dg ω.2)) ≤
      Kodd * Real.exp (codd * ∑ r, ∑ x, (s r x : ℝ) ^ 2) := by
  have hcn : (fun i : Fin 3 => cntD (dg i).val) = cntsO := funext fun i => by
    rw [cntsO_eq, hdg]
  have key : ∀ G : ℤ → ℕ, ∑ y : YB, G (valB dg y) = genW cntsO G := by
    intro G
    have h := block_sum (fun i _ v => Df (dg i).val v) (fun i => cntD (dg i).val)
      (fun i _ e => Df_count (dg i) e) G
    rw [hcn] at h
    exact (Fintype.sum_prod_type _).trans ((Fintype.sum_prod_type _).trans h)
  have hcount : ∑ ω : (Fin 4 → TS) × YB, ind (Out (∑ r, dot (sgv (ω.1 r).val) (s r) + valB dg ω.2))
      = ∑ τ : Fin 4 → TS, outWy 64 32 48 cntsO (-2080) 2015 (∑ r, dot (sgv (τ r).val) (s r)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun τ _ => ?_
    rw [outWy_eq, ← key]
    refine sum_congr rfl fun y _ => ?_
    rw [add_comm]
    rfl
  have hcard : Fintype.card ((Fin 4 → TS) × YB) = Fintype.card TS ^ 4 * goodW 64 32 48 cntsO := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, goodW_eq, ← key fun _ => 1,
      card_eq_sum_one YB]
  refine uPr_le_of_card _ ?_
  rw [card_filter_ind, hcount, hcard]
  obtain ⟨c, hc0, hcT, hctop⟩ := top_const
  have htop := hctop s fun y => outWy 64 32 48 cntsO (-2080) 2015 y
  have h1 := hO s hs
  have hT : (shellN 128 31 : ℝ) = (Fintype.card TS : ℝ) * c := by
    rw [← hcT, Nat.cast_mul]
  have h2 := congrArg (Nat.cast : ℕ → ℝ) htop
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sum] at h2
  rw [h2, hT] at h1
  have hc : (0 : ℝ) < (c : ℝ) ^ 4 := pow_pos (by exact_mod_cast hc0) 4
  refine le_of_mul_le_mul_left (a := (c : ℝ) ^ 4) ?_ hc
  refine h1.trans (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_pow]
  ring

end Core

/-! ## hr.md Lemma 4.2 Step 1: the top energy of one odd position -/

section TopEnergy

open Real

/-- `|t| ≤ |x|/64 + 1` for the top digit `t` of `x + o`, `o ∈ [-32, 31]`. -/
theorem top_abs_le (x : ℤ) (o : Fin 64) :
    |((top 64 (x + ((o.val : ℤ) - 32)) : ℤ) : ℝ)| ≤ |(x : ℝ)| / 64 + 1 := by
  have hx := Int.mul_ediv_add_emod x 64
  have h0 := Int.emod_nonneg x (by norm_num : (64 : ℤ) ≠ 0)
  have h64 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 64)
  have h1 : (64 : ℝ) * ((x / 64 : ℤ) : ℝ) ≤ x := by
    have : 64 * (x / 64) ≤ x := by omega
    exact_mod_cast this
  have h2 : (x : ℝ) < 64 * ((x / 64 : ℤ) : ℝ) + 64 := by
    have : x < 64 * (x / 64) + 64 := by omega
    exact_mod_cast this
  have h3 := le_abs_self (x : ℝ)
  have h4 := neg_abs_le (x : ℝ)
  rcases top_cases x o with h | h <;> rw [h, abs_le] <;> push_cast <;> constructor <;> linarith

/-- Minkowski's inequality with weights, for a unit second vector. -/
theorem weighted_minkowski {ι : Type} [Fintype ι] (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * (a i + 1) ^ 2 ≤ (√(∑ i, w i * a i ^ 2) + √(∑ i, w i)) ^ 2 := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => √(w i) * a i) (fun i => √(w i))
  have e1 : ∀ i, √(w i) * a i * √(w i) = w i * a i := fun i => by
    rw [mul_right_comm, Real.mul_self_sqrt (hw i)]
  have e2 : ∀ i, (√(w i) * a i) ^ 2 = w i * a i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have e3 : ∀ i, √(w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  simp only [e1, e2, e3] at hcs
  have hA : 0 ≤ ∑ i, w i * a i ^ 2 := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hW : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  have e4 : ∑ i, w i * (a i + 1) ^ 2 = ∑ i, w i * a i ^ 2 + 2 * ∑ i, w i * a i + ∑ i, w i := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e4, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hW]
  linarith

/-- **hr.md Lemma 4.2 Step 1.** The top digits of four elements `z + o`, `o ∈ [-32, 31]`, have
weighted energy at most `(√(2 Z)/64 + √896)²`, where `Z` is the energy of the four `z` and
`896 = 4 · 224` is the total logical weight of four cells. -/
theorem top_energy_le (zc : Fin 4 → Fin 128 → ℤ) (o : Fin 4 → Fin 128 → Fin 64) :
    ∑ r, ∑ j : Fin 128, wR j * ((top 64 (zc r j + (((o r j).val : ℤ) - 32)) : ℤ) : ℝ) ^ 2 ≤
      (√(2 * ∑ r, ∑ j, (zc r j : ℝ) ^ 2) / 64 + √896) ^ 2 := by
  have hw : ∀ i : Fin 4 × Fin 128, 0 ≤ wR i.2 := fun i => zero_le_one.trans (wR_pos i.2)
  have hmk := weighted_minkowski (fun i : Fin 4 × Fin 128 => wR i.2)
    (fun i => |(zc i.1 i.2 : ℝ)| / 64) hw
  have hW : ∑ i : Fin 4 × Fin 128, wR i.2 = 896 := by
    rw [Fintype.sum_prod_type]
    simp only [wR_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hZ0 : 0 ≤ ∑ r, ∑ j, (zc r j : ℝ) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hA : ∑ i : Fin 4 × Fin 128, wR i.2 * (|(zc i.1 i.2 : ℝ)| / 64) ^ 2 ≤
      (√(2 * ∑ r, ∑ j, (zc r j : ℝ) ^ 2) / 64) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), Fintype.sum_prod_type, mul_sum, sum_div]
    refine sum_le_sum fun r _ => ?_
    rw [mul_sum, sum_div]
    refine sum_le_sum fun j _ => ?_
    rw [div_pow, sq_abs]
    have h2 := wR_le j
    have h3 := sq_nonneg (zc r j : ℝ)
    rw [mul_div_assoc]
    norm_num
    nlinarith
  have hsA : √(∑ i : Fin 4 × Fin 128, wR i.2 * (|(zc i.1 i.2 : ℝ)| / 64) ^ 2) ≤
      √(2 * ∑ r, ∑ j, (zc r j : ℝ) ^ 2) / 64 :=
    Real.sqrt_le_iff.2 ⟨by positivity, hA⟩
  rw [hW] at hmk
  have hstep : ∑ r, ∑ j : Fin 128,
      wR j * ((top 64 (zc r j + (((o r j).val : ℤ) - 32)) : ℤ) : ℝ) ^ 2 ≤
      ∑ i : Fin 4 × Fin 128, wR i.2 * (|(zc i.1 i.2 : ℝ)| / 64 + 1) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun r _ => sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hw (r, j))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (top_abs_le (zc r j) (o r j)) 2
  refine hstep.trans (hmk.trans ?_)
  exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (add_le_add hsA le_rfl) 2

end TopEnergy

end C1

end AkitaOffset
