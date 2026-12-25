namespace EarlyRows

section Numerics

/-- `x` rounded down to a multiple of `2^-100`. -/
def flo (x : ℚ) : ℚ := ⌊x * 2 ^ 100⌋ / 2 ^ 100

/-- `x` rounded up to a multiple of `2^-100`. -/
def cei (x : ℚ) : ℚ := ⌈x * 2 ^ 100⌉ / 2 ^ 100

theorem flo_le (x : ℚ) : flo x ≤ x := by
  unfold flo
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem le_cei (x : ℚ) : x ≤ cei x := by
  unfold cei
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

theorem one_le_flo {x : ℚ} (h : 1 ≤ x) : 1 ≤ flo x := by
  unfold flo
  rw [le_div_iff₀ (by positivity), one_mul]
  have h1 : ((2 ^ 100 : ℤ) : ℚ) ≤ x * 2 ^ 100 := by
    push_cast
    nlinarith
  have h2 := Int.le_floor.mpr h1
  exact_mod_cast h2

/-- The Taylor polynomial of `exp` of degree 15. -/
def tayLo (y : ℚ) : ℚ :=
  1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040 +
    y ^ 8 / 40320 + y ^ 9 / 362880 + y ^ 10 / 3628800 + y ^ 11 / 39916800 +
    y ^ 12 / 479001600 + y ^ 13 / 6227020800 + y ^ 14 / 87178291200 + y ^ 15 / 1307674368000

/-- The Taylor polynomial with the remainder bound of `Real.exp_bound'`. -/
def tayHi (y : ℚ) : ℚ := tayLo y + y ^ 16 * 17 / (20922789888000 * 16)

/-- `k` squarings, each rounded down. -/
def sqLo : ℕ → ℚ → ℚ
  | 0, v => v
  | k + 1, v => flo (sqLo k v ^ 2)

/-- `k` squarings, each rounded up. -/
def sqHi : ℕ → ℚ → ℚ
  | 0, v => v
  | k + 1, v => cei (sqHi k v ^ 2)

/-- A rational lower bound of `exp x` for `0 ≤ x`. -/
def expLo (x : ℚ) : ℚ := sqLo 6 (flo (tayLo (x / 64)))

/-- A rational upper bound of `exp x` for `0 ≤ x ≤ 64`. -/
def expHi (x : ℚ) : ℚ := sqHi 6 (cei (tayHi (x / 64)))

theorem sqLo_spec (k : ℕ) {v : ℚ} {y : ℝ} (h1 : 1 ≤ v) (h2 : (v : ℝ) ≤ Real.exp y) :
    1 ≤ sqLo k v ∧ ((sqLo k v : ℚ) : ℝ) ≤ Real.exp (2 ^ k * y) := by
  induction k with
  | zero => simpa [sqLo] using And.intro h1 h2
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih
    have i1' : (1 : ℝ) ≤ (sqLo k v : ℝ) := by exact_mod_cast i1
    refine ⟨one_le_flo (by nlinarith), ?_⟩
    have h3 : ((flo (sqLo k v ^ 2) : ℚ) : ℝ) ≤ ((sqLo k v ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast flo_le _
    have h4 : Real.exp (2 ^ (k + 1) * y) = Real.exp (2 ^ k * y) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h4]
    refine h3.trans ?_
    push_cast
    exact pow_le_pow_left₀ (by linarith) i2 2

theorem sqHi_spec (k : ℕ) {v : ℚ} {y : ℝ} (h2 : Real.exp y ≤ (v : ℝ)) :
    Real.exp (2 ^ k * y) ≤ ((sqHi k v : ℚ) : ℝ) := by
  induction k with
  | zero => simpa [sqHi] using h2
  | succ k ih =>
    have h3 : ((sqHi k v ^ 2 : ℚ) : ℝ) ≤ ((cei (sqHi k v ^ 2) : ℚ) : ℝ) := by
      exact_mod_cast le_cei _
    have h4 : Real.exp (2 ^ (k + 1) * y) = Real.exp (2 ^ k * y) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h4]
    refine le_trans ?_ h3
    push_cast
    exact pow_le_pow_left₀ (Real.exp_pos _).le ih 2

theorem tayLo_cast (y : ℚ) :
    ((tayLo y : ℚ) : ℝ) = ∑ m ∈ Finset.range 16, (y : ℝ) ^ m / (m.factorial : ℝ) := by
  unfold tayLo
  push_cast
  simp [Finset.sum_range_succ, Nat.factorial]

theorem one_le_tayLo {y : ℚ} (h : 0 ≤ y) : 1 ≤ tayLo y := by
  unfold tayLo
  have : ∀ n : ℕ, 0 ≤ y ^ n := fun n => pow_nonneg h n
  linarith [this 2, this 3, this 4, this 5, this 6, this 7, this 8, this 9, this 10, this 11,
    this 12, this 13, this 14, this 15,
    div_nonneg (this 2) (by norm_num : (0 : ℚ) ≤ 2)]

theorem expLo_spec {x : ℚ} (h0 : 0 ≤ x) :
    1 ≤ expLo x ∧ ((expLo x : ℚ) : ℝ) ≤ Real.exp (x : ℝ) := by
  have hy : (0 : ℚ) ≤ x / 64 := by positivity
  have h1 : 1 ≤ flo (tayLo (x / 64)) := one_le_flo (one_le_tayLo hy)
  have h2 : ((flo (tayLo (x / 64)) : ℚ) : ℝ) ≤ Real.exp ((x : ℝ) / 64) := by
    have a : ((flo (tayLo (x / 64)) : ℚ) : ℝ) ≤ ((tayLo (x / 64) : ℚ) : ℝ) := by
      exact_mod_cast flo_le _
    refine a.trans ?_
    rw [tayLo_cast]
    push_cast
    exact Real.sum_le_exp_of_nonneg (by positivity) 16
  have h := sqLo_spec 6 h1 h2
  have e : (2 : ℝ) ^ 6 * ((x : ℝ) / 64) = x := by ring
  rw [e] at h
  exact h

theorem expHi_spec {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 64) :
    Real.exp (x : ℝ) ≤ ((expHi x : ℚ) : ℝ) := by
  have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have hx1 : (x : ℝ) ≤ 64 := by exact_mod_cast h1
  have h2 : Real.exp ((x : ℝ) / 64) ≤ ((cei (tayHi (x / 64)) : ℚ) : ℝ) := by
    have a : ((tayHi (x / 64) : ℚ) : ℝ) ≤ ((cei (tayHi (x / 64)) : ℚ) : ℝ) := by
      exact_mod_cast le_cei _
    refine le_trans ?_ a
    have hb := Real.exp_bound' (x := (x : ℝ) / 64) (by positivity) (by linarith) (n := 16)
      (by norm_num)
    refine hb.trans (le_of_eq ?_)
    unfold tayHi
    push_cast
    rw [tayLo_cast]
    push_cast
    norm_num [Nat.factorial]
  have h := sqHi_spec 6 h2
  have e : (2 : ℝ) ^ 6 * ((x : ℝ) / 64) = x := by ring
  rw [e] at h
  exact h

/-- `exp (-x) ≤ 1 / expLo x`. -/
theorem exp_neg_le {x : ℚ} (h0 : 0 ≤ x) : Real.exp (-(x : ℝ)) ≤ ((1 / expLo x : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := expLo_spec h0
  have h1' : (0 : ℝ) < (expLo x : ℝ) := by
    have : (1 : ℝ) ≤ (expLo x : ℝ) := by exact_mod_cast h1
    linarith
  rw [Real.exp_neg]
  push_cast
  rw [one_div]
  exact inv_anti₀ h1' h2

/-- `1 / expHi x ≤ exp (-x)`. -/
theorem le_exp_neg {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 64) :
    ((1 / expHi x : ℚ) : ℝ) ≤ Real.exp (-(x : ℝ)) := by
  have h := expHi_spec h0 h1
  rw [Real.exp_neg]
  push_cast
  rw [one_div]
  exact inv_anti₀ (Real.exp_pos _) h

end Numerics

end EarlyRows
