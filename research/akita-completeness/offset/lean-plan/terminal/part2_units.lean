/-! ## The independent units of the energy of a base-64 stage input

completeness.md Lemma 7.9: the energy of `S_T` (and of `S_5`) is a sum of independent units, one
per coordinate of the tested value and one per field cell. -/

namespace AkitaOffset

namespace C1

open OffsetDigit Chain

/-! ### Response units (D1, D2, D3 at base 64) -/

/-- The low digit of `x + u`, with `u = o - 32` the response offset. -/
def lowR (x : ℤ) (o : Fin 64) : ℝ := ((lowDigit 64 (x + ((o.val : ℤ) - 32)) : ℤ) : ℝ)

/-- The top digit of `x + u`. -/
def topR (x : ℤ) (o : Fin 64) : ℝ := ((top 64 (x + ((o.val : ℤ) - 32)) : ℤ) : ℝ)

/-- The unit of one response coordinate with logical weight `w`: `w (l² + t²)`. -/
def respUnit (w : ℝ) (x : ℤ) (o : Fin 64) : ℝ := w * (lowR x o ^ 2 + topR x o ^ 2)

theorem sum_lowR_sq (x : ℤ) : ∑ o : Fin 64, lowR x o ^ 2 = 21856 := by
  have h := twelve_mul_sum_lowDigit_sq even_64 (by norm_num) x
  have e := sum_fin_offsets (fun u => lowDigit 64 (x + u) ^ 2)
  have h' : ∑ o : Fin 64, lowDigit 64 (x + ((o.val : ℤ) - 32)) ^ 2 = 21856 := by
    rw [e]
    push_cast at h
    linarith
  unfold lowR
  exact_mod_cast h'

theorem sum_lowR_four (x : ℤ) : ∑ o : Fin 64, lowR x o ^ 4 = 13443616 := by
  have h0 : ∑ o : Fin 64, ((o.val : ℤ) - 32) ^ 4 = 13443616 := by decide +kernel
  have h' : ∑ o : Fin 64, lowDigit 64 (x + ((o.val : ℤ) - 32)) ^ 4 = 13443616 :=
    (sum_fin_offsets (fun u => lowDigit 64 (x + u) ^ 4)).trans
      ((sum_lowDigit even_64 (by norm_num) x (fun d => d ^ 4)).trans
        ((sum_fin_offsets (fun d => d ^ 4)).symm.trans h0))
  unfold lowR
  exact_mod_cast h'

theorem lowR_sq_le (x : ℤ) (o : Fin 64) : lowR x o ^ 2 ≤ 1024 := by
  have h := lowDigit_mem even_64 (by norm_num) (x + ((o.val : ℤ) - 32))
  rw [offsets, half_64, mem_Ico] at h
  have h' : lowDigit 64 (x + ((o.val : ℤ) - 32)) ^ 2 ≤ 1024 := by nlinarith [h.1, h.2]
  unfold lowR
  exact_mod_cast h'

theorem top_cases (x : ℤ) (o : Fin 64) :
    top 64 (x + ((o.val : ℤ) - 32)) = x / 64 ∨ top 64 (x + ((o.val : ℤ) - 32)) = x / 64 + 1 := by
  have hx : x = ((64 : ℕ) : ℤ) * (x / 64) + x % 64 := by
    have := Int.mul_ediv_add_emod x 64
    push_cast
    linarith
  exact top_add_offset_cases even_64 (by norm_num) hx (Int.emod_nonneg _ (by norm_num))
    (by push_cast; exact Int.emod_lt_of_pos _ (by norm_num)) (off_mem o)

theorem sum_top_sq_fin (x : ℤ) :
    ∑ o : Fin 64, top 64 (x + ((o.val : ℤ) - 32)) ^ 2
      = 64 * (x / 64) ^ 2 + x % 64 * (2 * (x / 64) + 1) := by
  have hx : x = ((64 : ℕ) : ℤ) * (x / 64) + x % 64 := by
    have := Int.mul_ediv_add_emod x 64
    push_cast
    linarith
  have h := sum_top_sq even_64 (by norm_num) hx (Int.emod_nonneg _ (by norm_num))
    (by push_cast; exact Int.emod_lt_of_pos _ (by norm_num))
  rw [sum_fin_offsets (fun u => top 64 (x + u) ^ 2), h]
  push_cast
  ring

/-- The quotient and remainder of `x` by 64 as reals. -/
theorem divmod_real (x : ℤ) :
    (x : ℝ) = 64 * ((x / 64 : ℤ) : ℝ) + ((x % 64 : ℤ) : ℝ) ∧ 0 ≤ ((x % 64 : ℤ) : ℝ)
      ∧ ((x % 64 : ℤ) : ℝ) ≤ 64 := by
  have h := Int.mul_ediv_add_emod x 64
  have h0 : 0 ≤ x % 64 := Int.emod_nonneg _ (by norm_num)
  have h1 : x % 64 < 64 := Int.emod_lt_of_pos _ (by norm_num)
  refine ⟨?_, by exact_mod_cast h0, by exact_mod_cast h1.le⟩
  have : (x : ℝ) = ((64 * (x / 64) + x % 64 : ℤ) : ℝ) := by rw [h]
  rw [this]
  push_cast
  ring

theorem topR_cases (x : ℤ) (o : Fin 64) :
    topR x o = ((x / 64 : ℤ) : ℝ) ∨ topR x o = ((x / 64 : ℤ) : ℝ) + 1 := by
  unfold topR
  rcases top_cases x o with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h]; push_cast; ring)

theorem sum_topR_sq (x : ℤ) :
    ∑ o : Fin 64, topR x o ^ 2
      = 64 * ((x / 64 : ℤ) : ℝ) ^ 2 + ((x % 64 : ℤ) : ℝ) * (2 * ((x / 64 : ℤ) : ℝ) + 1) := by
  have h := sum_top_sq_fin x
  unfold topR
  exact_mod_cast h

/-- `|2⌊x/64⌋ + 1| ≤ 2|x|/64 + 1`. -/
theorem abs_two_floor (x : ℤ) :
    |2 * ((x / 64 : ℤ) : ℝ) + 1| ≤ 2 * |(x : ℝ)| / 64 + 1 := by
  obtain ⟨hx, h0, h1⟩ := divmod_real x
  rw [abs_le]
  constructor <;> linarith [le_abs_self (x : ℝ), neg_abs_le (x : ℝ)]

theorem uE64 (X : Fin 64 → ℝ) : (FinProb.uniform (Fin 64)).E X = (∑ o, X o) / 64 := by
  rw [FinProb.uniform_E, Fintype.card_fin]
  norm_num

theorem E_lowR_sq (x : ℤ) : (FinProb.uniform (Fin 64)).E (fun o => lowR x o ^ 2) = 683 / 2 := by
  rw [uE64, sum_lowR_sq]
  norm_num

theorem E_topR_sq (x : ℤ) : (FinProb.uniform (Fin 64)).E (fun o => topR x o ^ 2)
    = ((x / 64 : ℤ) : ℝ) ^ 2 + ((x % 64 : ℤ) : ℝ) * (2 * ((x / 64 : ℤ) : ℝ) + 1) / 64 := by
  rw [uE64, sum_topR_sq]
  ring

theorem E_respUnit (w : ℝ) (x : ℤ) : (FinProb.uniform (Fin 64)).E (respUnit w x)
    = w * (683 / 2 + (((x / 64 : ℤ) : ℝ) ^ 2
        + ((x % 64 : ℤ) : ℝ) * (2 * ((x / 64 : ℤ) : ℝ) + 1) / 64)) := by
  unfold respUnit
  rw [FinProb.E_const_mul, FinProb.E_add, E_lowR_sq, E_topR_sq]

/-- Lemma 7.9 (1), one response unit: D1 and D2. -/
theorem respUnit_mean {w : ℝ} (hw : 0 ≤ w) (x : ℤ) :
    (FinProb.uniform (Fin 64)).E (respUnit w x) ≤ w * (1367 / 4 + (x : ℝ) ^ 2 / 4096) := by
  rw [E_respUnit]
  obtain ⟨hx, -, -⟩ := divmod_real x
  refine mul_le_mul_of_nonneg_left ?_ hw
  rw [hx]
  nlinarith [sq_nonneg (((x % 64 : ℤ) : ℝ) / 64 - 1 / 2)]

/-- Lemma 7.9 (3), one response unit: `l² ≤ 1024` and D3. -/
theorem respUnit_centered {w : ℝ} (hw : 0 ≤ w) (x : ℤ) (o : Fin 64) :
    respUnit w x o - (FinProb.uniform (Fin 64)).E (respUnit w x)
      ≤ w * (1367 / 2 + 2 * |(x : ℝ)| / 64) := by
  rw [E_respUnit]
  unfold respUnit
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hw
  obtain ⟨-, h0, h1⟩ := divmod_real x
  have hl := lowR_sq_le x o
  have ha := abs_two_floor x
  set M := ((x / 64 : ℤ) : ℝ)
  set R := ((x % 64 : ℤ) : ℝ)
  have habs0 := abs_nonneg (2 * M + 1)
  have habs1 := le_abs_self (2 * M + 1)
  have habs2 := neg_abs_le (2 * M + 1)
  have hθ0 : 0 ≤ R / 64 := by positivity
  have hθ1 : R / 64 ≤ 1 := by linarith
  have ht : topR x o ^ 2 - (M ^ 2 + R * (2 * M + 1) / 64) ≤ |2 * M + 1| := by
    rcases topR_cases x o with h | h
    · rw [h]
      nlinarith
    · rw [h]
      nlinarith
  linarith

/-- Lemma 7.9 (2), one response unit: `sd(l² + t²) ≤ sd(l²) + |x|/64 + 1/2`. -/
theorem respUnit_var (w : ℝ) (x : ℤ) {rv : ℝ} (hrv0 : 0 < rv) (hrv : 373737 / 4 ≤ rv ^ 2) :
    (FinProb.uniform (Fin 64)).Var (respUnit w x)
      ≤ w ^ 2 * (rv + (|(x : ℝ)| / 64 + 1 / 2)) ^ 2 := by
  unfold respUnit
  rw [FinProb.Var_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg w)
  have hb : 0 < |(x : ℝ)| / 64 + 1 / 2 := by positivity
  refine FinProb.Var_add_le _ _ _ hrv0 hb ?_ ?_
  · rw [FinProb.Var_eq, E_lowR_sq]
    have h4 : (fun o => (lowR x o ^ 2) ^ 2) = fun o => lowR x o ^ 4 := funext fun o => by ring
    rw [h4, uE64, sum_lowR_four]
    linarith
  · set M := ((x / 64 : ℤ) : ℝ) with hM
    refine (FinProb.Var_le_E_sq_sub _ _ (M ^ 2 + M + 1 / 2)).trans ?_
    have ha := abs_two_floor x
    rw [← hM] at ha
    have hsq : (M + 1 / 2) ^ 2 ≤ (|(x : ℝ)| / 64 + 1 / 2) ^ 2 := by
      rw [← sq_abs (M + 1 / 2)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have e : |M + 1 / 2| = |2 * M + 1| / 2 := by
        rw [show 2 * M + 1 = 2 * (M + 1 / 2) by ring, abs_mul]
        norm_num
      rw [e]
      linarith
    refine (FinProb.E_le_of_le _ fun o => ?_).trans hsq
    rcases topR_cases x o with h | h
    · rw [h]
      apply le_of_eq
      ring
    · rw [h]
      apply le_of_eq
      ring

/-! ### Field units -/

/-- The energy of the six base-64 digits of one field coefficient, without its weight. -/
def f64 (v : Zq) : ℤ := ∑ d ∈ range 6, digit 64 6 (fieldRep 64 6 v) d ^ 2

/-- **Hypothesis (slice 11, field digits).** The exact first two moments and a bound on the
digit energy of a uniform element of `Z_q` at base 64 and depth 6
(`budget.field_stats(64, 6)`: `E f = 7340099066751/q = 1709.0000296`,
`Var f = 467173.4707`, and the sum of the per-digit maxima `5·1024 + 4`). -/
structure FieldLaw64 : Prop where
  sum : ∑ v : Zq, f64 v = 7340099066751
  sumSq : ∑ v : Zq, f64 v ^ 2 = 14550724254099567
  max : ∀ v : Zq, f64 v ≤ 5124

/-- The unit of one field coefficient with logical weight `w`. -/
def fieldUnit (w : ℝ) (v : Zq) : ℝ := w * (f64 v : ℝ)

theorem uEq (X : Zq → ℝ) : (FinProb.uniform Zq).E X = (∑ v, X v) / 4294967197 := by
  rw [FinProb.uniform_E, ZMod.card]
  norm_num [q]

theorem E_f64 (h : FieldLaw64) :
    (FinProb.uniform Zq).E (fun v => (f64 v : ℝ)) = 7340099066751 / 4294967197 := by
  rw [uEq]
  have e : ∑ v : Zq, (f64 v : ℝ) = 7340099066751 := by exact_mod_cast h.sum
  rw [e]

theorem E_fieldUnit (h : FieldLaw64) (w : ℝ) :
    (FinProb.uniform Zq).E (fieldUnit w) = w * (7340099066751 / 4294967197) := by
  unfold fieldUnit
  rw [FinProb.E_const_mul, E_f64 h]

theorem fieldUnit_centered (h : FieldLaw64) {w : ℝ} (hw : 0 ≤ w) (hw2 : w ≤ 2) (v : Zq) :
    fieldUnit w v - (FinProb.uniform Zq).E (fieldUnit w) ≤ 6830 := by
  rw [E_fieldUnit h]
  unfold fieldUnit
  have hm : (f64 v : ℝ) ≤ 5124 := by exact_mod_cast h.max v
  have h1 : w * (f64 v : ℝ) ≤ w * 5124 := mul_le_mul_of_nonneg_left hm hw
  nlinarith

theorem Var_fieldUnit (h : FieldLaw64) (w : ℝ) :
    (FinProb.uniform Zq).Var (fieldUnit w)
      = w ^ 2 * (14550724254099567 / 4294967197 - (7340099066751 / 4294967197) ^ 2) := by
  unfold fieldUnit
  rw [FinProb.Var_const_mul, FinProb.Var_eq, E_f64 h, uEq]
  have e : ∑ v : Zq, (f64 v : ℝ) ^ 2 = 14550724254099567 := by exact_mod_cast h.sumSq
  rw [e]

/-! ### The energy of a base-64 stage input as a sum of units -/

section Energy

variable {nR nF : ℕ}

theorem cells_resp (S : Wit nR nF (0 + 0)) (m : Fin nR) (e : Fin 2) (a : Fin 128) :
    cells lay5 noBin S (e.val + 2 * m.val) a = digit 64 2 (S.y m a) e.val := by
  have hm := m.isLt
  have he := e.isLt
  have h : e.val + 2 * m.val < nR * lay5.dr := by
    show e.val + 2 * m.val < nR * 2
    omega
  have h1 : (e.val + 2 * m.val) / 2 = m.val := by omega
  have h2 : (e.val + 2 * m.val) % 2 = e.val := by omega
  unfold cells
  rw [dite_eq_left_of_eq_true (eq_true h)]
  simp only [lay5, h1, h2, Fin.eta]

theorem cells_fld (S : Wit nR nF (0 + 0)) (f : Fin nF) (d : Fin 6) (a : Fin 128) :
    cells lay5 noBin S (nR * 2 + (d.val + 6 * f.val)) a
      = digit 64 6 (fieldRep 64 6 (S.fld f a)) d.val := by
  have hf := f.isLt
  have hd := d.isLt
  have h : ¬ nR * 2 + (d.val + 6 * f.val) < nR * lay5.dr := by
    show ¬ nR * 2 + (d.val + 6 * f.val) < nR * 2
    omega
  have h' : nR * 2 + (d.val + 6 * f.val) - nR * lay5.dr < nF * lay5.df := by
    show nR * 2 + (d.val + 6 * f.val) - nR * 2 < nF * 6
    omega
  have h1 : (nR * 2 + (d.val + 6 * f.val) - nR * 2) / 6 = f.val := by omega
  have h2 : (nR * 2 + (d.val + 6 * f.val) - nR * 2) % 6 = d.val := by omega
  unfold cells
  rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_left_of_eq_true (eq_true h')]
  simp only [lay5, h1, h2, Fin.eta]

theorem cells_zero (S : Wit nR nF (0 + 0)) (n : ℕ) (hn : nR * 2 + nF * 6 ≤ n) (a : Fin 128) :
    cells lay5 noBin S n a = 0 := by
  have h : ¬ n < nR * lay5.dr := by
    show ¬ n < nR * 2
    omega
  have h' : ¬ n - nR * lay5.dr < nF * lay5.df := by
    show ¬ n - nR * 2 < nF * 6
    omega
  unfold cells
  rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h'),
    dite_eq_right_of_eq_false (eq_false (Nat.not_lt_zero _))]

theorem digit2_zero (x : ℤ) : digit 64 2 x 0 = lowDigit 64 x := by
  simp [digit]

theorem digit2_one (x : ℤ) : digit 64 2 x 1 = top 64 x := by
  simp [digit]

/-- completeness.md Section 2.4 for a base-64 stage input: the physical energy is the weighted
sum of the squared logical digits, two per response coordinate and six per field coefficient. -/
theorem energy_lay5 (S : Wit nR nF (0 + 0)) (N : ℕ) (hN : nR * 2 + nF * 6 ≤ N) :
    energy N (cells lay5 noBin S)
      = ∑ p : Fin nR, ∑ a : Fin 128, (wLog a.val : ℝ)
          * (((lowDigit 64 (S.y p a) : ℤ) : ℝ) ^ 2 + ((top 64 (S.y p a) : ℤ) : ℝ) ^ 2)
        + ∑ f : Fin nF, ∑ a : Fin 128, (wLog a.val : ℝ) * (f64 (S.fld f a) : ℝ) := by
  obtain ⟨K, rfl⟩ : ∃ K, N = nR * 2 + (nF * 6 + K) := ⟨N - (nR * 2 + nF * 6), by omega⟩
  rw [energy_eq, sum_range_add, sum_range_add]
  have h3 : ∑ x ∈ range K, ∑ a : Fin 128,
      wLog a.val * cells lay5 noBin S (nR * 2 + (nF * 6 + x)) a ^ 2 = 0 :=
    sum_eq_zero fun x _ => sum_eq_zero fun a _ => by
      rw [cells_zero S _ (by omega)]
      ring
  have h1 : ∑ n ∈ range (nR * 2), ∑ a : Fin 128, wLog a.val * cells lay5 noBin S n a ^ 2
      = ∑ p : Fin nR, ∑ a : Fin 128,
          wLog a.val * (lowDigit 64 (S.y p a) ^ 2 + top 64 (S.y p a) ^ 2) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun n => ∑ a : Fin 128, wLog a.val * cells lay5 noBin S n a ^ 2) (nR * 2),
      ← (finProdFinEquiv (m := nR) (n := 2)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    rw [Fin.sum_univ_two, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    have e0 : ((finProdFinEquiv (p, (0 : Fin 2)) : Fin (nR * 2)) : ℕ)
        = (0 : Fin 2).val + 2 * p.val := rfl
    have e1 : ((finProdFinEquiv (p, (1 : Fin 2)) : Fin (nR * 2)) : ℕ)
        = (1 : Fin 2).val + 2 * p.val := rfl
    rw [e0, e1, cells_resp, cells_resp]
    simp only [Fin.val_zero, Fin.val_one, digit2_zero, digit2_one]
    ring
  have h2 : ∑ n ∈ range (nF * 6), ∑ a : Fin 128,
      wLog a.val * cells lay5 noBin S (nR * 2 + n) a ^ 2
      = ∑ f : Fin nF, ∑ a : Fin 128, wLog a.val * f64 (S.fld f a) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun n => ∑ a : Fin 128, wLog a.val * cells lay5 noBin S (nR * 2 + n) a ^ 2) (nF * 6),
      ← (finProdFinEquiv (m := nF) (n := 6)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    unfold f64
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun d => wLog a.val * digit 64 6 (fieldRep 64 6 (S.fld f a)) d ^ 2) 6]
    refine sum_congr rfl fun d _ => ?_
    have e : ((finProdFinEquiv (f, d) : Fin (nF * 6)) : ℕ) = d.val + 6 * f.val := rfl
    rw [e, cells_fld]
  rw [h1, h2, h3]
  push_cast
  ring

end Energy

end C1

end AkitaOffset
