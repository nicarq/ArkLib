/-! ### Soundness of the hazard check -/

/-- Upper and lower tail weights of a polynomial with natural coefficients. -/
noncomputable def upN (q : ℕ[X]) (s : ℕ) : ℕ :=
  ∑ i ∈ (range (q.natDegree + 1)).filter (fun i => s ≤ id i), q.coeff i

noncomputable def loN (q : ℕ[X]) (s : ℕ) : ℕ :=
  ∑ i ∈ (range (q.natDegree + 1)).filter (fun i => id i < s + 1), q.coeff i

theorem upT_eq (q : ℕ[X]) (hm : q.eval 1 + 1 < 2 ^ W2) (s : ℕ) : upT (q.eval (2 ^ W2)) s = upN q s := by
  unfold upT
  rw [eval_eq_pack q _ _ (Nat.lt_add_one _),
    tail_weight _ _ _ _ (by rwa [sum_coeff_eq_eval_one q _ (Nat.lt_add_one _)])]
  rfl

theorem loT_eq (q : ℕ[X]) (hm : q.eval 1 + 1 < 2 ^ W2) (s : ℕ) : loT (q.eval (2 ^ W2)) s = loN q s := by
  have hw : ∑ i ∈ range (q.natDegree + 1), q.coeff i + 1 < 2 ^ W2 := by
    rwa [sum_coeff_eq_eval_one q _ (Nat.lt_add_one _)]
  have hle : loN q s ≤ ∑ i ∈ range (q.natDegree + 1), q.coeff i :=
    sum_le_sum_of_subset (filter_subset _ _)
  unfold loT
  rw [eval_eq_pack q _ _ (Nat.lt_add_one _), pack_mod _ _ _ _ (by omega),
    pack_mod_pred (by omega)]
  exact Nat.mod_eq_of_lt (by unfold loN at hle; omega)

theorem upN_anti (q : ℕ[X]) {s t : ℕ} (h : t ≤ s) : upN q s ≤ upN q t :=
  sum_le_sum_of_subset fun i hi => by
    simp only [mem_filter, id] at hi ⊢
    exact ⟨hi.1, h.trans hi.2⟩

theorem loN_mono (q : ℕ[X]) {s t : ℕ} (h : s ≤ t) : loN q s ≤ loN q t :=
  sum_le_sum_of_subset fun i hi => by
    simp only [mem_filter, id] at hi ⊢
    exact ⟨hi.1, by omega⟩

theorem upN_eq_zero (q : ℕ[X]) {s : ℕ} (h : q.natDegree < s) : upN q s = 0 := by
  unfold upN
  rw [filter_false_of_mem, sum_empty]
  intro i hi
  simp only [mem_range, id] at hi ⊢
  omega

theorem loN_const (q : ℕ[X]) {s : ℕ} (h : q.natDegree ≤ s) : loN q s = loN q q.natDegree := by
  unfold loN
  congr 1
  ext i
  simp only [mem_filter, mem_range, id]
  omega

theorem haz_real (T cN σ a m : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ a / 2 ^ 64)
    (hnat : T * a ^ m * 2 ^ 100 ≤ cN * σ * 2 ^ (64 * m)) : (T : ℝ) * x ^ m ≤ cN / 2 ^ 100 * σ := by
  have h1 : (T : ℝ) * a ^ m * 2 ^ 100 ≤ cN * σ * 2 ^ (64 * m) := by exact_mod_cast hnat
  have h2 : (cN : ℝ) / 2 ^ 100 * σ = cN * σ * 2 ^ (64 * m) / 2 ^ 100 / 2 ^ (64 * m) := by
    field_simp
  have h3 : (T : ℝ) * ((a : ℝ) / 2 ^ 64) ^ m = T * a ^ m / 2 ^ (64 * m) := by
    rw [div_pow, ← pow_mul]
    ring
  calc (T : ℝ) * x ^ m ≤ T * ((a : ℝ) / 2 ^ 64) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx m) (Nat.cast_nonneg T)
    _ = T * a ^ m / 2 ^ (64 * m) := h3
    _ ≤ cN / 2 ^ 100 * σ := by
        rw [h2]
        gcongr
        rw [le_div_iff₀ (by positivity)]
        exact h1

section Blocks

variable (q : ℕ[X]) (hm : q.eval 1 + 1 < 2 ^ W2) (τ σ em ep cN : ℕ) (h : ℝ) (hh : 0 ≤ h)
  (hep : Real.exp h ≤ ep / 2 ^ 64) (hem : Real.exp (-h) ≤ em / 2 ^ 64)

include hm hh hep hem

theorem okUp_sound {t wd s : ℕ} (hok : okUp (q.eval (2 ^ W2)) τ σ em ep cN t wd = true)
    (hts : t ≤ s) (hs : s < t + wd) :
    (upN q s : ℝ) * Real.exp (h * ((s : ℝ) - τ)) ≤ cN / 2 ^ 100 * σ := by
  unfold okUp at hok
  rw [upT_eq q hm] at hok
  have hse' : s ≤ t + wd - 1 := by omega
  generalize t + wd - 1 = e at hok hse'
  have hse : (s : ℝ) ≤ (e : ℝ) := by exact_mod_cast hse'
  have h1 : (upN q s : ℝ) * Real.exp (h * ((s : ℝ) - τ)) ≤
      (upN q t : ℝ) * Real.exp (h * ((e : ℝ) - τ)) :=
    mul_le_mul (by exact_mod_cast upN_anti q hts)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hh)) (Real.exp_pos _).le
      (Nat.cast_nonneg _)
  refine h1.trans ?_
  split_ifs at hok with hc
  · have e1 : h * ((e : ℝ) - τ) = ((e - τ : ℕ) : ℝ) * h := by
      rw [Nat.cast_sub hc]
      ring
    rw [e1, Real.exp_nat_mul]
    exact haz_real _ _ _ _ _ _ (Real.exp_pos _).le hep (of_decide_eq_true hok)
  · have e1 : h * ((e : ℝ) - τ) = ((τ - e : ℕ) : ℝ) * -h := by
      rw [Nat.cast_sub (by omega)]
      ring
    rw [e1, Real.exp_nat_mul]
    exact haz_real _ _ _ _ _ _ (Real.exp_pos _).le hem (of_decide_eq_true hok)

theorem okLo_sound {t wd s : ℕ} (hok : okLo (q.eval (2 ^ W2)) τ σ em ep cN t wd = true)
    (hts : t ≤ s) (hs : s < t + wd) :
    (loN q s : ℝ) * Real.exp (-h * ((s : ℝ) - τ)) ≤ cN / 2 ^ 100 * σ := by
  unfold okLo at hok
  rw [loT_eq q hm] at hok
  have hse' : s ≤ t + wd - 1 := by omega
  generalize t + wd - 1 = e at hok hse'
  have hst : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast hts
  have h1 : (loN q s : ℝ) * Real.exp (-h * ((s : ℝ) - τ)) ≤
      (loN q e : ℝ) * Real.exp (-h * ((t : ℝ) - τ)) :=
    mul_le_mul (by exact_mod_cast loN_mono q hse')
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (Nat.cast_nonneg _)
  refine h1.trans ?_
  split_ifs at hok with hc
  · have e1 : -h * ((t : ℝ) - τ) = ((t - τ : ℕ) : ℝ) * -h := by
      rw [Nat.cast_sub hc]
      ring
    rw [e1, Real.exp_nat_mul]
    exact haz_real _ _ _ _ _ _ (Real.exp_pos _).le hem (of_decide_eq_true hok)
  · have e1 : -h * ((t : ℝ) - τ) = ((τ - t : ℕ) : ℝ) * h := by
      rw [Nat.cast_sub (by omega)]
      ring
    rw [e1, Real.exp_nat_mul]
    exact haz_real _ _ _ _ _ _ (Real.exp_pos _).le hep (of_decide_eq_true hok)

end Blocks

theorem chkBlocks_cover {ok : ℕ → ℕ → Bool} {start wd cnt : ℕ} (hwd : 0 < wd)
    (hc : chkBlocks ok start wd cnt = true) {s : ℕ} (h1 : start ≤ s) (h2 : s < start + cnt * wd) :
    ∃ t, ok t wd = true ∧ t ≤ s ∧ s < t + wd := by
  unfold chkBlocks at hc
  rw [List.all_eq_true] at hc
  have hi : (s - start) / wd < cnt := by
    rw [Nat.div_lt_iff_lt_mul hwd]
    omega
  have hd := Nat.div_add_mod (s - start) wd
  have hmod := Nat.mod_lt (s - start) hwd
  have hmul : (s - start) / wd * wd = wd * ((s - start) / wd) := Nat.mul_comm _ _
  exact ⟨start + (s - start) / wd * wd, hc _ (List.mem_range.mpr hi), by omega, by omega⟩

theorem chkAll_cover {ok : ℕ → ℕ → Bool} {τ n : ℕ} (hc : chkAll ok τ n = true) {s : ℕ} (hs : s < n) :
    ∃ t wd, ok t wd = true ∧ t ≤ s ∧ s < t + wd := by
  unfold chkAll at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  by_cases h1 : s < 16 * ((τ - 240) / 16)
  · obtain ⟨t, ht⟩ := chkBlocks_cover (start := 0) (wd := 16) (cnt := (τ - 240) / 16) (s := s) (by decide) c1
      (Nat.zero_le s) (by omega)
    exact ⟨t, 16, ht⟩
  · by_cases h2 : s < 16 * ((τ - 240) / 16) + 512
    · obtain ⟨t, ht⟩ := chkBlocks_cover (start := 16 * ((τ - 240) / 16)) (wd := 1) (cnt := 512)
        (s := s) (by decide) c2 (by omega) (by omega)
      exact ⟨t, 1, ht⟩
    · have hd := Nat.div_add_mod (n - (16 * ((τ - 240) / 16) + 512)) 16
      have hmod := Nat.mod_lt (n - (16 * ((τ - 240) / 16) + 512)) (by decide : 0 < 16)
      obtain ⟨t, ht⟩ := chkBlocks_cover (start := 16 * ((τ - 240) / 16) + 512) (wd := 16)
        (cnt := (n - (16 * ((τ - 240) / 16) + 512)) / 16 + 1) (s := s) (by decide) c3 (by omega) (by omega)
      exact ⟨t, 16, ht⟩

