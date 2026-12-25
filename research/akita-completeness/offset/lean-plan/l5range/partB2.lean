
/-! ## The four top rows (hr.md Lemma 4.2, Steps 2 and 3) -/

section TopMgf

open Real

/-- `κ(h) = (cosh 64h − 1) / 4096`, the chord slope of hr.md Lemma 4.2 Step 2. -/
noncomputable def kap (h : ℝ) : ℝ := (cosh (64 * h) - 1) / 4096

theorem kap_neg (h : ℝ) : kap (-h) = kap h := by
  rw [kap, kap, mul_neg, cosh_neg]

theorem kap_nonneg (h : ℝ) : 0 ≤ kap h :=
  div_nonneg (sub_nonneg.2 (one_le_cosh _)) (by norm_num)

/-- The chord of `cosh` in the square: `cosh (h s) ≤ 1 + κ(h) s²` for `|s| ≤ 64`. -/
theorem cosh_chord (h : ℝ) {s : ℝ} (hs : s ^ 2 ≤ 4096) : cosh (h * s) ≤ 1 + kap h * s ^ 2 := by
  set t : ℝ := s ^ 2 / 4096 with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by norm_num)]; exact hs
  have h1 := hasSum_cosh (h * s)
  have h2 := ((hasSum_cosh (64 * h)).mul_left t).add (hasSum_ite_eq (0 : ℕ) (1 - t))
  have hle := hasSum_le (fun n => ?_) h1 h2
  · rw [kap]
    have e : 1 + (cosh (64 * h) - 1) / 4096 * s ^ 2 = t * cosh (64 * h) + (1 - t) := by
      rw [ht]; ring
    rw [e]
    exact hle
  · have hterm : (h * s) ^ (2 * n) / ((2 * n).factorial : ℝ) =
        t ^ n * ((64 * h) ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
      rw [ht, pow_mul, pow_mul, div_pow]
      rw [show (h * s) ^ 2 = s ^ 2 / 4096 * (64 * h) ^ 2 by ring, mul_pow, div_pow]
      ring
    rw [hterm]
    have hc : 0 ≤ (64 * h) ^ (2 * n) / ((2 * n).factorial : ℝ) := by
      rw [pow_mul]
      positivity
    rcases n with _ | n
    · simp
    · have htn : t ^ (n + 1) ≤ t := by
        calc t ^ (n + 1) = t ^ n * t := pow_succ t n
          _ ≤ 1 * t := mul_le_mul_of_nonneg_right (pow_le_one₀ ht0 ht1) ht0
          _ = t := one_mul t
      simp only [Nat.add_one_ne_zero, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_right htn hc

theorem pow_le_exp_mul {a x : ℝ} (k : ℕ) (ha : 0 ≤ a) (h : a ≤ exp x) :
    a ^ k ≤ exp (k * x) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ ha h k

variable {N k nT : ℕ}

/-- A top-row mask on `N` positions: a support and a sign for every position (the signs outside
the support are not read). -/
abbrev TMask (N : ℕ) : Type := Finset (Fin N) × (Fin N → Bool)

/-- The masks of the signed shell: `k` support positions. -/
def shellT (N k : ℕ) : Finset (TMask N) := (univ : Finset (Fin N)).powersetCard k ×ˢ univ

/-- The number of elements of `shellT N k`. -/
def shellN (N k : ℕ) : ℕ := Nat.choose N k * 2 ^ N

/-- One coefficient of mask times row, on the cells `s` as the mask sees them. -/
def topY (s : Fin N → ℤ) (m : TMask N) : ℤ := ∑ i ∈ m.1, if m.2 i then s i else -s i

theorem topY_cast (s : Fin N → ℤ) (h : ℝ) (m : TMask N) :
    h * (topY s m : ℝ) = ∑ i, Top.sg (m.2 i) * (if i ∈ m.1 then h * (s i : ℝ) else 0) := by
  unfold topY
  push_cast
  rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun i => i ∈ m.1)]
  have h0 : ∑ i ∈ univ.filter (fun i => i ∉ m.1),
      Top.sg (m.2 i) * (if i ∈ m.1 then h * (s i : ℝ) else 0) = 0 :=
    sum_eq_zero fun i hi => by simp only [(mem_filter.mp hi).2, ↓reduceIte, mul_zero]
  rw [h0, add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun i hi => ?_
  simp only [hi, ↓reduceIte]
  cases m.2 i <;> simp [Top.sg]

theorem abs_topY_le (s : Fin N → ℤ) (hs : ∀ i, |s i| ≤ 64) (m : TMask N)
    (hm : m ∈ shellT N k) : |topY s m| ≤ (64 * k : ℕ) := by
  rw [shellT, mem_product, mem_powersetCard] at hm
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ i ∈ m.1, |if m.2 i then s i else -s i| ≤ ∑ _i ∈ m.1, (64 : ℤ) :=
    sum_le_sum fun i _ => by split_ifs <;> simp [hs i]
  rw [sum_const, hm.1.2, nsmul_eq_mul] at h1
  push_cast
  linarith

/-- **hr.md Lemma 4.2 Step 2**: signs, Maclaurin's inequality and the chord. The sum of
`e^{hY}` over the signed shell is at most `|shell| exp ((k/N) κ(h) ‖s‖²)`. -/
theorem shell_mgf (hN : 0 < N) (k : ℕ) (h : ℝ) (s : Fin N → ℤ) (hs : ∀ i, |s i| ≤ 64) :
    ∑ m ∈ shellT N k, exp (h * (topY s m : ℝ)) ≤
      shellN N k * exp (k / N * kap h * ∑ i, (s i : ℝ) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsign : ∀ A : Finset (Fin N), ∑ e : Fin N → Bool, exp (h * (topY s (A, e) : ℝ)) =
      2 ^ N * ∏ i ∈ A, cosh (h * s i) := by
    intro A
    simp_rw [topY_cast]
    rw [Top.rademacher_mgf (fun i => if i ∈ A then h * (s i : ℝ) else 0), Fintype.card_fin]
    simp_rw [apply_ite cosh, cosh_zero]
    rw [prod_ite_mem, univ_inter]
  have hx : ∀ i : Fin N, 0 ≤ cosh (h * s i) := fun i => (cosh_pos _).le
  have hmac := Top.esym_le hx (univ : Finset (Fin N)) k
  rw [card_univ, Fintype.card_fin] at hmac
  have hmean : (∑ i : Fin N, cosh (h * s i)) / (N : ℝ) ≤
      exp (kap h * (∑ i, (s i : ℝ) ^ 2) / N) := by
    have h1 : ∑ i : Fin N, cosh (h * s i) ≤ ∑ i : Fin N, (1 + kap h * (s i : ℝ) ^ 2) :=
      sum_le_sum fun i _ => cosh_chord h (by
        have := abs_le.mp (hs i)
        have h1 : (-64 : ℝ) ≤ s i := by exact_mod_cast this.1
        have h2 : (s i : ℝ) ≤ 64 := by exact_mod_cast this.2
        nlinarith)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← mul_sum, nsmul_eq_mul,
      mul_one] at h1
    have h2 := add_one_le_exp (kap h * (∑ i, (s i : ℝ) ^ 2) / N)
    rw [div_le_iff₀ hNr]
    have h3 : (kap h * (∑ i, (s i : ℝ) ^ 2) / N + 1) * N ≤
        exp (kap h * (∑ i, (s i : ℝ) ^ 2) / N) * N := mul_le_mul_of_nonneg_right h2 hNr.le
    have h4 : (kap h * (∑ i, (s i : ℝ) ^ 2) / N + 1) * N = kap h * (∑ i, (s i : ℝ) ^ 2) + N := by
      field_simp
    linarith
  have hpow : ((∑ i : Fin N, cosh (h * s i)) / (N : ℝ)) ^ k ≤
      exp (k / N * kap h * ∑ i, (s i : ℝ) ^ 2) := by
    refine (pow_le_exp_mul k (div_nonneg (sum_nonneg fun i _ => hx i) hNr.le) hmean).trans_eq ?_
    congr 1
    ring
  unfold shellT shellN
  rw [sum_product]
  simp_rw [hsign]
  rw [← mul_sum]
  have he : ∑ A ∈ (univ : Finset (Fin N)).powersetCard k, ∏ i ∈ A, cosh (h * s i) =
      Top.esym (fun i => cosh (h * s i)) univ k := rfl
  rw [he]
  push_cast
  calc (2 : ℝ) ^ N * Top.esym (fun i => cosh (h * s i)) univ k
      ≤ 2 ^ N * (Nat.choose N k * ((∑ i : Fin N, cosh (h * s i)) / (N : ℝ)) ^ k) :=
        mul_le_mul_of_nonneg_left hmac (by positivity)
    _ ≤ 2 ^ N * (Nat.choose N k * exp (k / N * kap h * ∑ i, (s i : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
          (by positivity)
    _ = _ := by ring

/-- The sum of the top rows at one coefficient. -/
def topSum (s : Fin nT → Fin N → ℤ) (c : Fin nT → TMask N) : ℤ := ∑ r, topY (s r) (c r)

/-- The masks of `nT` top rows, each in the signed shell. -/
def shellTs (N k nT : ℕ) : Finset (Fin nT → TMask N) := Fintype.piFinset fun _ => shellT N k

theorem abs_topSum_le (s : Fin nT → Fin N → ℤ) (hs : ∀ r i, |s r i| ≤ 64)
    (c : Fin nT → TMask N) (hc : c ∈ shellTs N k nT) : |topSum s c| ≤ (64 * k * nT : ℕ) := by
  rw [shellTs, Fintype.mem_piFinset] at hc
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∑ r : Fin nT, |topY (s r) (c r)| ≤ ∑ _r : Fin nT, ((64 * k : ℕ) : ℤ) :=
    sum_le_sum fun r _ => abs_topY_le (s r) (hs r) (c r) (hc r)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1 ⊢
  linarith

theorem shells_mgf (hN : 0 < N) (k : ℕ) (h : ℝ) (s : Fin nT → Fin N → ℤ)
    (hs : ∀ r i, |s r i| ≤ 64) :
    ∑ c ∈ shellTs N k nT, exp (h * (topSum s c : ℝ)) ≤
      (shellN N k : ℝ) ^ nT * exp (k / N * kap h * ∑ r, ∑ i, (s r i : ℝ) ^ 2) := by
  have h1 : ∀ c : Fin nT → TMask N, exp (h * (topSum s c : ℝ)) =
      ∏ r, exp (h * (topY (s r) (c r) : ℝ)) := by
    intro c
    rw [← exp_sum, topSum]
    push_cast
    rw [mul_sum]
  simp_rw [h1]
  have hps := prod_univ_sum (fun _ : Fin nT => shellT N k)
    (fun r m => exp (h * (topY (s r) m : ℝ)))
  rw [shellTs, ← hps, mul_sum, exp_sum, ← Fin.prod_const, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun r _ => sum_nonneg fun m _ => (exp_pos _).le)
    fun r _ => shell_mgf hN k h (s r) (hs r)

end TopMgf

/-! ## One odd coefficient: field rows by the hazard step, top rows by their moment -/

section OddCoefficient

open Real

variable {b nS nP n nT N k : ℕ}

/-- Weighted count of the shell outcomes whose coefficient plus `y` is outside `[lo, hi]`. -/
def outWy (b nS nP : ℕ) (cnts : Fin n → ℕ → ℕ) (lo hi y : ℤ) : ℕ :=
  ∑ ω ∈ univ.filter (fun ω : Om b nS nP n =>
    Good ω ∧ ¬ (lo ≤ total ω + y ∧ total ω + y ≤ hi)), wOm cnts ω

theorem outWy_le (cnts : Fin n → ℕ → ℕ) (lo hi y : ℤ) :
    outWy b nS nP cnts lo hi y ≤ upW b nS nP cnts hi y + dnW b nS nP cnts lo y := by
  simp only [outWy, upW, dnW, sum_filter]
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  by_cases hg : Good ω
  · simp only [hg, true_and]
    split_ifs <;> omega
  · simp [hg]

/-- **hr.md Lemma 4.2 Step 3 for one coefficient.** If the field rows and the offset satisfy the
hazard bounds with `e^h = ρ` for every shift `|y| ≤ 64 k nT`, then over the shell masks of the
`nT` top rows the weight outside `[lo, hi]` is at most
`(C⁺ + C⁻) exp ((k/N) κ(h) E)` times the full weight, with `E` the top energy. -/
theorem outside_le (hN : 0 < N) (cnts : Fin n → ℕ → ℕ) (lo hi : ℤ) {ρ Cp Cm : ℝ} (hρ : 0 < ρ)
    (hCp : 0 ≤ Cp) (hCm : 0 ≤ Cm)
    (hhaz : ∀ y : ℤ, |y| ≤ (64 * k * nT : ℕ) →
      (upW b nS nP cnts hi y : ℝ) ≤ Cp * ρ ^ y * goodW b nS nP cnts ∧
      (dnW b nS nP cnts lo y : ℝ) ≤ Cm * (ρ ^ y)⁻¹ * goodW b nS nP cnts)
    (s : Fin nT → Fin N → ℤ) (hs : ∀ r i, |s r i| ≤ 64) :
    ∑ c ∈ shellTs N k nT, (outWy b nS nP cnts lo hi (topSum s c) : ℝ) ≤
      (Cp + Cm) * exp (k / N * kap (log ρ) * ∑ r, ∑ i, (s r i : ℝ) ^ 2) *
        goodW b nS nP cnts * (shellN N k : ℝ) ^ nT := by
  have hz : ∀ y : ℤ, ρ ^ y = exp (log ρ * (y : ℝ)) := fun y => by
    rw [← rpow_intCast, rpow_def_of_pos hρ]
  have hG : (0 : ℝ) ≤ goodW b nS nP cnts := Nat.cast_nonneg _
  have hpt : ∀ c ∈ shellTs N k nT, (outWy b nS nP cnts lo hi (topSum s c) : ℝ) ≤
      Cp * goodW b nS nP cnts * exp (log ρ * (topSum s c : ℝ)) +
        Cm * goodW b nS nP cnts * exp (-log ρ * (topSum s c : ℝ)) := by
    intro c hc
    have h1 := hhaz (topSum s c) (abs_topSum_le s hs c hc)
    have h2 : (outWy b nS nP cnts lo hi (topSum s c) : ℝ) ≤
        (upW b nS nP cnts hi (topSum s c) : ℝ) + dnW b nS nP cnts lo (topSum s c) := by
      exact_mod_cast outWy_le cnts lo hi (topSum s c)
    rw [hz] at h1
    rw [neg_mul, exp_neg]
    linarith [h1.1, h1.2]
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hu := shells_mgf (nT := nT) hN k (log ρ) s hs
  have hd := shells_mgf (nT := nT) hN k (-log ρ) s hs
  rw [kap_neg] at hd
  have hA : 0 ≤ Cp * (goodW b nS nP cnts : ℝ) := mul_nonneg hCp hG
  have hB : 0 ≤ Cm * (goodW b nS nP cnts : ℝ) := mul_nonneg hCm hG
  nlinarith [mul_le_mul_of_nonneg_left hu hA, mul_le_mul_of_nonneg_left hd hB]

end OddCoefficient
