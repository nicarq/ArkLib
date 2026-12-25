/-! ### One coefficient: the packed law of `X + U` and its hazard bounds -/

/-- The rounded-up row law as a polynomial: coefficient `i` is `⌈rowGF_i / 2^678⌉`. -/
noncomputable def rowP (k : ℕ) : ℕ[X] := ∑ i ∈ range L, monomial i (rowDig k i)

theorem rowP_eval (k x : ℕ) : (rowP k).eval x = pack x (range L) (rowDig k) id := by
  unfold rowP pack
  rw [← coe_evalRingHom, map_sum]
  exact sum_congr rfl fun i _ => by simp

set_option linter.unusedSimpArgs false in
theorem coeff_rowP (k i : ℕ) : (rowP k).coeff i = if i < L then rowDig k i else 0 := by
  simp [rowP, coeff_monomial, Finsupp.single_apply]

/-- The uniform offset on `[-16, 15]`, shifted by 16. -/
noncomputable def uP : ℕ[X] := ksum (fun j => X ^ j) 32

/-- The rounded-up law of `rows` rows plus the offset: value `v` at exponent
`v + 496 rows + 16`, scale `2^(60 rows) * 32`. -/
noncomputable def xP (k rows : ℕ) : ℕ[X] := rowP k ^ rows * uP

theorem xNum_eq (k rows : ℕ) : xNum (rowR k) rows = (xP k rows).eval (2 ^ W2) := by
  have h := map_ksum (evalRingHom (2 ^ W2)) (fun j => (X : ℕ[X]) ^ j) 32
  simp only [coe_evalRingHom, eval_pow, eval_X] at h
  unfold xNum xP uP
  rw [eval_mul, eval_pow, rowP_eval, ← rowR_eq, h]

theorem rowDig_le (k i : ℕ) (hi : i < L) : rowDig k i ≤ 2 ^ 94 := by
  have hc := rowGF_coeff_lt k i hi
  have hW : (2 : ℕ) ^ W = 2 ^ RS * 2 ^ 94 := by
    unfold W RS
    rw [← pow_add]
  have hp : 0 < 2 ^ RS := by positivity
  rw [hW] at hc
  unfold rowDig
  refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
  rw [Nat.mul_succ]
  generalize 2 ^ RS * 2 ^ 94 = A at hc ⊢
  generalize 2 ^ RS = B at hp ⊢
  omega

theorem rowP_mass (k : ℕ) (hk : rowR k % (2 ^ W2 - 1) ≤ 2 ^ 60 + 1024) :
    (rowP k).eval 1 ≤ 2 ^ 60 + 1024 := by
  have hs : ∑ i ∈ range L, rowDig k i ≤ L * 2 ^ 94 :=
    (sum_le_card_nsmul _ _ _ fun i hi => rowDig_le k i (mem_range.mp hi)).trans (by simp)
  have e : (rowP k).eval 1 = ∑ i ∈ range L, rowDig k i := by simp [rowP_eval, pack]
  have hmod := pack_mod_pred (β := 2 ^ W2) Nat.one_le_two_pow (range L) (rowDig k) id
  rw [← rowR_eq, Nat.mod_eq_of_lt (lt_of_le_of_lt hs (by unfold L W2; decide +kernel))] at hmod
  rw [e, ← hmod]
  exact hk

theorem xP_mass (k rows : ℕ) (hr : rows ≤ 10) (hk : rowR k % (2 ^ W2 - 1) ≤ 2 ^ 60 + 1024) :
    (xP k rows).eval 1 + 1 < 2 ^ W2 := by
  have hu : uP.eval 1 = 32 := by
    have h := map_ksum (evalRingHom (1 : ℕ)) (fun j => (X : ℕ[X]) ^ j) 32
    simp only [coe_evalRingHom, eval_pow, eval_X, one_pow] at h
    rw [uP, h]
    decide
  have h2 : (rowP k).eval 1 ^ rows ≤ (2 ^ 60 + 1024) ^ 10 :=
    (Nat.pow_le_pow_left (rowP_mass k hk) rows).trans (Nat.pow_le_pow_right (by norm_num) hr)
  have h3 : (2 ^ 60 + 1024) ^ 10 * 32 + 1 < 2 ^ W2 := by
    unfold W2
    decide +kernel
  unfold xP
  rw [eval_mul, eval_pow, hu]
  exact lt_of_le_of_lt (Nat.succ_le_succ (Nat.mul_le_mul_right 32 h2)) h3

theorem xP_deg (k rows : ℕ) : (xP k rows).natDegree < 1024 * rows + 32 := by
  have h1 : (rowP k).natDegree ≤ 1023 :=
    natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans (by
      have := mem_range.mp hi
      unfold L at this
      omega)
  have h2 : uP.natDegree ≤ 31 :=
    natDegree_ksum_le _ _ _ fun j hj => (natDegree_X_pow_le j).trans (by omega)
  have h3 := natDegree_mul_le (p := rowP k ^ rows) (q := uP)
  have h4 := natDegree_pow_le (p := rowP k) (n := rows)
  have h5 : rows * (rowP k).natDegree ≤ rows * 1023 := Nat.mul_le_mul_left _ h1
  unfold xP
  omega

/-- **Hazard bounds for one coefficient.** If the kernel check passes, then for every slot `s`
the upper tail of the packed law times `e^{h (s - τ⁺)}` is at most `cp / 2^100` times the scale,
and the lower tail times `e^{-h (s - τ⁻)}` is at most `cm / 2^100` times the scale, where
`τ⁺ = 496 rows + 16 + 496` and `τ⁻ = 496 rows + 16 - 529` are the slots of the thresholds
`496` and `-529`. -/
theorem hazard_sound (k rows hn cp cm : ℕ) (h : ℝ) (hh : 0 ≤ h)
    (hep : Real.exp h ≤ epN hn / 2 ^ 64) (hem : Real.exp (-h) ≤ emN hn / 2 ^ 64) (hr : rows ≤ 10)
    (hk : rowR k % (2 ^ W2 - 1) ≤ 2 ^ 60 + 1024)
    (hok : hazardOk (xNum (rowR k) rows) rows hn cp cm = true) (s : ℕ) :
    (upN (xP k rows) s : ℝ) * Real.exp (h * ((s : ℝ) - (496 * rows + 512 : ℕ))) ≤
        cp / 2 ^ 100 * (2 ^ (60 * rows) * 32 : ℕ) ∧
      (loN (xP k rows) s : ℝ) * Real.exp (-h * ((s : ℝ) - (496 * rows - 513 : ℕ))) ≤
        cm / 2 ^ 100 * (2 ^ (60 * rows) * 32 : ℕ) := by
  have hm := xP_mass k rows hr hk
  have hdeg := xP_deg k rows
  unfold hazardOk at hok
  rw [xNum_eq, Bool.and_eq_true] at hok
  obtain ⟨hu, hl⟩ := hok
  constructor
  · by_cases hs : s < 1024 * rows + 32
    · obtain ⟨t, wd, ht, h1, h2⟩ := chkAll_cover hu hs
      exact okUp_sound (xP k rows) hm _ _ _ _ _ h hh hep hem ht h1 h2
    · rw [upN_eq_zero _ (by omega), Nat.cast_zero, zero_mul]
      positivity
  · by_cases hs : s < 1024 * rows + 32
    · obtain ⟨t, wd, ht, h1, h2⟩ := chkAll_cover hl hs
      exact okLo_sound (xP k rows) hm _ _ _ _ _ h hh hep hem ht h1 h2
    · obtain ⟨t, wd, ht, h1, h2⟩ := chkAll_cover hl (by omega : 1024 * rows + 31 < 1024 * rows + 32)
      have h3 := okLo_sound (xP k rows) hm _ _ _ _ _ h hh hep hem ht h1 h2
      have h4 : ((1024 * rows + 31 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (by omega)
      rw [loN_const _ (by omega : (xP k rows).natDegree ≤ s),
        ← loN_const _ (by omega : (xP k rows).natDegree ≤ 1024 * rows + 31)]
      exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (sub_le_sub_right h4 _) (neg_nonpos.mpr hh))) (Nat.cast_nonneg _)) h3

/-- The row law that the packed law bounds: `2^678 * (rowP k).coeff i ≥ (rowGF cntU 16 k).coeff i`,
so `rowP k / 2^60` dominates the uniform-digit row law `rowGF cntU 16 k / 2^738` coefficientwise. -/
theorem rowGF_le_rowP (k i : ℕ) (hi : i < L) :
    (rowGF cntU 16 k).coeff i ≤ 2 ^ RS * (rowP k).coeff i := by
  rw [coeff_rowP]
  split_ifs
  exact ceil_shift_le _ _

