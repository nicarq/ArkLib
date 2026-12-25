/-! ## The energy tail of a base-64 stage input (completeness.md Lemma 7.9 with Bernstein) -/

namespace AkitaOffset

namespace C1

open OffsetDigit Chain

/-- The logical weight as a real. -/
def wR (k : Fin 128) : ℝ := ((wLog k.val : ℤ) : ℝ)

theorem wR_pos (k : Fin 128) : 1 ≤ wR k := by
  unfold wR
  exact_mod_cast wLog_pos k.val

theorem wR_le (k : Fin 128) : wR k ≤ 2 := by
  unfold wR
  exact_mod_cast wLog_le k.val

theorem wR_sum : ∑ k : Fin 128, wR k = 224 := by
  unfold wR
  exact_mod_cast wLog_sum

theorem wR_sq_sum : ∑ k : Fin 128, wR k ^ 2 = 416 := by
  unfold wR
  exact_mod_cast wLog_sq_sum

theorem sum_wR_prod (n : ℕ) : ∑ i : Fin n × Fin 128, wR i.2 = n * 224 := by
  rw [Fintype.sum_prod_type]
  simp only [wR_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_wR_sq_prod (n : ℕ) : ∑ i : Fin n × Fin 128, wR i.2 ^ 2 = n * 416 := by
  rw [Fintype.sum_prod_type]
  simp only [wR_sq_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_sq_prod {n : ℕ} (z : Fin n → Fin 128 → ℤ) :
    ∑ i : Fin n × Fin 128, (z i.1 i.2 : ℝ) ^ 2 = (normSq z : ℝ) := by
  rw [Fintype.sum_prod_type]
  unfold normSq
  push_cast
  rfl

theorem sq_le_normSq {n : ℕ} (z : Fin n → Fin 128 → ℤ) (i : Fin n × Fin 128) :
    (z i.1 i.2 : ℝ) ^ 2 ≤ (normSq z : ℝ) := by
  rw [← sum_sq_prod]
  exact Finset.single_le_sum (f := fun i : Fin n × Fin 128 => (z i.1 i.2 : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

/-- The field cells of the next stage input as one family of uniform coefficients: openings
(key `E_h`) first, then images (key `T_h`), as in `mkWit`. -/
def fldEquiv (nT nE : ℕ) : Offs nT 0 × Offs nE 0 ≃ (Fin (nE + nT) × Fin 128 → Zq) where
  toFun c := fun j =>
    (if h : j.1.val < nE then c.2.1 ⟨j.1.val, h⟩ else c.1.1 ⟨j.1.val - nE, by omega⟩) j.2
  invFun φ := ((fun t k => φ (⟨nE + t.val, by omega⟩, k), fun i => i.elim0),
    (fun e k => φ (⟨e.val, by omega⟩, k), fun i => i.elim0))
  left_inv c := by
    refine Prod.ext (Prod.ext ?_ (funext fun i => i.elim0)) (Prod.ext ?_ (funext fun i => i.elim0))
    · funext t k
      simp
    · funext e k
      simp
  right_inv φ := by
    funext j
    obtain ⟨f, k⟩ := j
    by_cases h : f.val < nE
    · simp [h]
    · have e : (⟨nE + (f.val - nE), by omega⟩ : Fin (nE + nT)) = f := Fin.ext (by simp; omega)
      simp [h, e]

theorem mkWit_fld {nR nT nE : ℕ} (y : Fin nR → Fin 128 → ℤ) (c : Offs nT 0 × Offs nE 0)
    (f : Fin (nE + nT)) (k : Fin 128) : (mkWit y c).fld f k = fldEquiv nT nE c (f, k) := rfl

/-- The energy of the next stage input as a sum of units: one per response coordinate, a
function of its offset, and one per field coefficient. -/
theorem stage_energy {nR nT nE : ℕ} (z : Fin nR → Fin 128 → ℤ) (N : ℕ)
    (hN : nR * 2 + (nE + nT) * 6 ≤ N) (c : Offs nT 0 × Offs nE 0)
    (o : Fin nR → Fin 128 → Fin 64) :
    energy N (cells lay5 noBin (mkWit (fun p k => z p k + (((o p k).val : ℤ) - 32)) c))
      = ∑ i : Fin nR × Fin 128, respUnit (wR i.2) (z i.1 i.2) (o i.1 i.2)
        + ∑ j : Fin (nE + nT) × Fin 128, fieldUnit (wR j.2) (fldEquiv nT nE c j) := by
  rw [energy_lay5 _ _ hN, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

/-- **completeness.md Lemma 7.9 and the Bernstein tail of Lemma 7.10**, for a base-64 stage
input with `nR` response elements and `nE + nT` field elements. Fix the response `z` with
`‖z‖² ≤ cap`. Over the uniform response offset and the uniform field cells, the energy exceeds
`m + t` with probability at most `exp(-t²/(2(V + M t/3)))`, where `m`, `V` and `M` bound the
mean, the variance sum and the centered units. `rv`, `lam` and `B` are rational stand-ins for
`√Var(l²)`, `√(4 cap/(416 nR))` and `√cap`. -/
theorem stage_tail (hF : FieldLaw64) {nR nT nE : ℕ} (z : Fin nR → Fin 128 → ℤ) (N : ℕ)
    (hN : nR * 2 + (nE + nT) * 6 ≤ N) {cap rv lam B m V M t : ℝ} (hz : (normSq z : ℝ) ≤ cap)
    (hrv0 : 0 < rv) (hrv : 373737 / 4 ≤ rv ^ 2) (hlam : 0 < lam) (hB0 : 0 ≤ B)
    (hB : cap ≤ B ^ 2) (hMr : 1367 + B / 16 ≤ M) (hMf : 6830 ≤ M)
    (hm : nR * 224 * (1367 / 4) + cap * (2 / 4096)
      + ((nE + nT : ℕ) : ℝ) * 224 * (7340099066751 / 4294967197) ≤ m)
    (hV : nR * 416 * ((rv + 1 / 2) ^ 2 + (rv + 1 / 2) * lam / 64)
      + cap * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096)
      + ((nE + nT : ℕ) : ℝ) * 416
        * (14550724254099567 / 4294967197 - (7340099066751 / 4294967197) ^ 2) ≤ V)
    (hV0 : 0 < V) (ht : 0 ≤ t) :
    uPr ((Offs nT 0 × Offs nE 0) × (Fin nR → Fin 128 → Fin 64))
        (fun w => m + t ≤ energy N (cells lay5 noBin
          (mkWit (fun p k => z p k + (((w.2 p k).val : ℤ) - 32)) w.1)))
      ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  have hw0 : ∀ k, 0 ≤ wR k := fun k => zero_le_one.trans (wR_pos k)
  have hcap0 : 0 ≤ cap := by
    refine le_trans ?_ hz
    rw [← sum_sq_prod]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0 < rv + 1 / 2 := by positivity
  have hmean : ∑ i : Fin nR × Fin 128, (FinProb.uniform (Fin 64)).E (respUnit (wR i.2) (z i.1 i.2))
      + ∑ j : Fin (nE + nT) × Fin 128, (FinProb.uniform Zq).E (fieldUnit (wR j.2)) ≤ m := by
    have h1 : ∑ i : Fin nR × Fin 128,
        (FinProb.uniform (Fin 64)).E (respUnit (wR i.2) (z i.1 i.2))
        ≤ ∑ i : Fin nR × Fin 128, (wR i.2 * (1367 / 4) + (z i.1 i.2 : ℝ) ^ 2 * (2 / 4096)) :=
      sum_le_sum fun i _ => by
        refine (respUnit_mean (hw0 i.2) _).trans ?_
        have h2 := wR_le i.2
        have h3 := sq_nonneg (z i.1 i.2 : ℝ)
        nlinarith
    have h2 : ∑ i : Fin nR × Fin 128, (wR i.2 * (1367 / 4) + (z i.1 i.2 : ℝ) ^ 2 * (2 / 4096))
        = nR * 224 * (1367 / 4) + (normSq z : ℝ) * (2 / 4096) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_wR_prod, sum_sq_prod]
    have h3 : ∑ j : Fin (nE + nT) × Fin 128, (FinProb.uniform Zq).E (fieldUnit (wR j.2))
        = ((nE + nT : ℕ) : ℝ) * 224 * (7340099066751 / 4294967197) := by
      simp only [E_fieldUnit hF]
      rw [← sum_mul, sum_wR_prod]
    have h4 : (normSq z : ℝ) * (2 / 4096) ≤ cap * (2 / 4096) :=
      mul_le_mul_of_nonneg_right hz (by norm_num)
    linarith
  have hM₁ : ∀ (i : Fin nR × Fin 128) (d : Fin 64), respUnit (wR i.2) (z i.1 i.2) d
      - (FinProb.uniform (Fin 64)).E (respUnit (wR i.2) (z i.1 i.2)) ≤ M := by
    intro i d
    refine (respUnit_centered (hw0 i.2) _ d).trans ?_
    have habs : |(z i.1 i.2 : ℝ)| ≤ B :=
      abs_le_of_sq_le_sq ((sq_le_normSq z i).trans (hz.trans hB)) hB0
    have h1 : wR i.2 * (1367 / 2 + 2 * |(z i.1 i.2 : ℝ)| / 64) ≤ 2 * (1367 / 2 + 2 * B / 64) :=
      mul_le_mul (wR_le i.2) (by linarith) (by positivity) (by norm_num)
    linarith
  have hM₂ : ∀ (j : Fin (nE + nT) × Fin 128) (d : Zq),
      fieldUnit (wR j.2) d - (FinProb.uniform Zq).E (fieldUnit (wR j.2)) ≤ M :=
    fun j d => (fieldUnit_centered hF (hw0 j.2) (wR_le j.2) d).trans hMf
  have hVar : ∑ i : Fin nR × Fin 128, (FinProb.uniform (Fin 64)).Var (respUnit (wR i.2) (z i.1 i.2))
      + ∑ j : Fin (nE + nT) × Fin 128, (FinProb.uniform Zq).Var (fieldUnit (wR j.2)) ≤ V := by
    have h1 : ∑ i : Fin nR × Fin 128,
        (FinProb.uniform (Fin 64)).Var (respUnit (wR i.2) (z i.1 i.2))
        ≤ ∑ i : Fin nR × Fin 128, (wR i.2 ^ 2 * ((rv + 1 / 2) ^ 2 + (rv + 1 / 2) * lam / 64)
          + (z i.1 i.2 : ℝ) ^ 2 * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096)) :=
      sum_le_sum fun i _ => by
        refine (respUnit_var (wR i.2) (z i.1 i.2) hrv0 hrv).trans ?_
        have hsq : |(z i.1 i.2 : ℝ)| ^ 2 = (z i.1 i.2 : ℝ) ^ 2 := sq_abs _
        rw [← hsq]
        set a := |(z i.1 i.2 : ℝ)| with ha
        have ha0 : 0 ≤ a := abs_nonneg _
        have hw4 : wR i.2 ^ 2 ≤ 4 := by nlinarith [wR_le i.2, hw0 i.2]
        have hA : 0 ≤ a ^ 2 / lam := by positivity
        have hal : a ≤ (lam + a ^ 2 / lam) / 2 := by
          have e : (lam + a ^ 2 / lam) / 2 - a = (a - lam) ^ 2 / (2 * lam) := by
            field_simp
            ring
          have h0 : 0 ≤ (a - lam) ^ 2 / (2 * lam) := by positivity
          linarith
        have t1 : wR i.2 ^ 2 * a ≤ wR i.2 ^ 2 * ((lam + a ^ 2 / lam) / 2) :=
          mul_le_mul_of_nonneg_left hal (sq_nonneg _)
        have t2 : wR i.2 ^ 2 * (a ^ 2 / lam) ≤ 4 * (a ^ 2 / lam) :=
          mul_le_mul_of_nonneg_right hw4 hA
        have t3 : wR i.2 ^ 2 * a ^ 2 ≤ 4 * a ^ 2 := mul_le_mul_of_nonneg_right hw4 (sq_nonneg a)
        have t4 : 2 * (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * a)
            ≤ 2 * (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * ((lam + a ^ 2 / lam) / 2)) :=
          mul_le_mul_of_nonneg_left t1 (by positivity)
        have t5 : (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * (a ^ 2 / lam))
            ≤ (rv + 1 / 2) / 64 * (4 * (a ^ 2 / lam)) :=
          mul_le_mul_of_nonneg_left t2 (by positivity)
        have e1 : wR i.2 ^ 2 * (rv + (a / 64 + 1 / 2)) ^ 2
            = wR i.2 ^ 2 * (rv + 1 / 2) ^ 2 + 2 * (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * a)
              + wR i.2 ^ 2 * a ^ 2 / 4096 := by ring
        have e2 : 2 * (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * ((lam + a ^ 2 / lam) / 2))
            = wR i.2 ^ 2 * ((rv + 1 / 2) * lam / 64)
              + (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * (a ^ 2 / lam)) := by ring
        have e3 : a ^ 2 * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096)
            = (rv + 1 / 2) / 64 * (4 * (a ^ 2 / lam)) + 4 * a ^ 2 / 4096 := by
          field_simp
        rw [e1, e3]
        linarith
    have h2 : ∑ i : Fin nR × Fin 128, (wR i.2 ^ 2 * ((rv + 1 / 2) ^ 2 + (rv + 1 / 2) * lam / 64)
          + (z i.1 i.2 : ℝ) ^ 2 * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096))
        = nR * 416 * ((rv + 1 / 2) ^ 2 + (rv + 1 / 2) * lam / 64)
          + (normSq z : ℝ) * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_wR_sq_prod, sum_sq_prod]
    have h3 : ∑ j : Fin (nE + nT) × Fin 128, (FinProb.uniform Zq).Var (fieldUnit (wR j.2))
        = ((nE + nT : ℕ) : ℝ) * 416
          * (14550724254099567 / 4294967197 - (7340099066751 / 4294967197) ^ 2) := by
      simp only [Var_fieldUnit hF]
      rw [← sum_mul, sum_wR_sq_prod]
    have h4 : (normSq z : ℝ) * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096)
        ≤ cap * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096) :=
      mul_le_mul_of_nonneg_right hz (by positivity)
    linarith
  have hM0 : 0 ≤ M := le_trans (by norm_num) hMf
  have hb := FinProb.bernstein_two_blocks
    (fun _ : Fin nR × Fin 128 => FinProb.uniform (Fin 64))
    (fun _ : Fin (nE + nT) × Fin 128 => FinProb.uniform Zq)
    (fun i => respUnit (wR i.2) (z i.1 i.2)) (fun j => fieldUnit (wR j.2))
    hmean hM₁ hM₂ hVar hV0 hM0 ht
  rw [FinProb.piD_uniform, FinProb.piD_uniform] at hb
  have hp := FinProb.Pr_prod (FinProb.uniform (Fin nR × Fin 128 → Fin 64))
    (fun _ => FinProb.uniform (Fin (nE + nT) × Fin 128 → Zq))
    (fun w => m + t ≤ ∑ i : Fin nR × Fin 128, respUnit (wR i.2) (z i.1 i.2) (w.1 i)
      + ∑ j : Fin (nE + nT) × Fin 128, fieldUnit (wR j.2) (w.2 j))
  rw [FinProb.prod_uniform, FinProb.uniform_Pr, uniformPr_eq_uPr] at hp
  have hfin := hp.trans_le hb
  refine le_trans (le_of_eq ?_) hfin
  rw [← (bal_equiv ((Equiv.prodComm _ _).trans (Equiv.prodCongr
    (Equiv.curry (Fin nR) (Fin 128) (Fin 64)).symm (fldEquiv nT nE)))).uPr]
  refine uPr_congr fun w => ?_
  rw [stage_energy z N hN]
  rfl

/-- completeness-v2.md Section 7.6: for every `z_5` with `‖z_5‖² ≤ cap_L5 = 1,603,011,704`,
`Pr[E(S_T) > 36,098,785] ≤ 2.189·10⁻²¹` over the response offset and the field cells of `S_T`.
Here `m* ≤ 34,698,785`, `V_T ≤ 17,413,516,453` and `M_T ≤ 6,830`. -/
theorem entryT (hF : FieldLaw64) (z : Fin 128 → Fin 128 → ℤ) (hz : normSq z ≤ 1603011704) :
    uPr ((Offs 56 0 × Offs 7 0) × (Fin 128 → Fin 128 → Fin 64))
        (fun w => 36098785 < ET (mkWit (fun p k => z p k + (((w.2 p k).val : ℤ) - 32)) w.1))
      ≤ 2.189 / 10 ^ 21 := by
  have hz' : (normSq z : ℝ) ≤ 1603011704 := by exact_mod_cast hz
  have h := stage_tail hF (nT := 56) (nE := 7) z 640 (by norm_num) (cap := 1603011704)
    (rv := 305670165374379 / 1000000000000) (lam := 86753439 / 250000) (B := 40038)
    (m := 34698785) (V := 17413516453) (M := 6830) (t := 1400000) hz' (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (uPr_mono fun w hw => ?_) (h.trans Bernstein.tail_T_le)
  have e : (34698785 : ℝ) + 1400000 = 36098785 := by norm_num
  rw [e]
  exact hw.le

/-- The mean bound `μ_5` of completeness-v2.md Section 7.4 as an exact rational,
`44,476,455.4656…`: `57,344·341.5 + 14,336 + 64·224·E f_64 + 2·cap_L4/4096`. -/
def mu5 : ℝ :=
  256 * 224 * (1367 / 4) + 776026197 * (2 / 4096) + 64 * 224 * (7340099066751 / 4294967197)

/-- completeness-v2.md Section 7.4, energy: for every `z_4` with
`‖z_4‖² ≤ cap_L4 = 776,026,197` and every `e5 ≥ μ_5 + 572,607`, `Pr[E(S_5) > e5]` is at most
the Bernstein tail at `V_5 ≤ 22,595,696,813`, `M_5 ≤ 6,830`, `δ_5 = 572,607`. -/
theorem entry5 (hF : FieldLaw64) (z : Fin 256 → Fin 128 → ℤ) (hz : normSq z ≤ 776026197)
    {e5 : ℝ} (he5 : mu5 + 572607 ≤ e5) :
    uPr ((Offs 56 0 × Offs 8 0) × (Fin 256 → Fin 128 → Fin 64))
        (fun w => e5 < E5 (mkWit (fun p k => z p k + (((w.2 p k).val : ℤ) - 32)) w.1))
      ≤ Real.exp (-((572607 : ℝ) ^ 2) / (2 * (22595696813 + 6830 * 572607 / 3))) := by
  have hz' : (normSq z : ℝ) ≤ 776026197 := by exact_mod_cast hz
  have h := stage_tail hF (nT := 56) (nE := 8) z 896 (by norm_num) (cap := 776026197)
    (rv := 305670165374379 / 1000000000000) (lam := 10670421 / 62500) (B := 27858)
    (m := mu5) (V := 22595696813) (M := 6830) (t := 572607) hz' (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold mu5; norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (uPr_mono fun w hw => ?_) h
  exact he5.trans hw.le

end C1

end AkitaOffset
