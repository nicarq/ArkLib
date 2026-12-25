namespace AkitaOffset

namespace Enc

open TopRows

/-! ## The hinge and the chord of `cosh` as real numbers -/

theorem hinge_natCast (n : ℕ) :
    hinge (n : ℤ) = n + (if n = 0 then 4 else if n < 62 then 217 / (32 * (n : ℝ)) else 0) := by
  by_cases h0 : n = 0
  · subst h0
    simp [hinge]
  · have e1 : (n : ℤ) ≠ 0 := by exact_mod_cast h0
    have e3 : |((n : ℤ) : ℝ)| = n := by
      rw [Int.cast_natCast]
      exact abs_of_nonneg (Nat.cast_nonneg n)
    have e4 : max (((n : ℤ) : ℝ)) 0 = n := by
      rw [Int.cast_natCast]
      exact max_eq_left (Nat.cast_nonneg n)
    by_cases h1 : n < 62
    · have e2 : |(n : ℤ)| < 62 := by
        rw [abs_of_nonneg (Int.natCast_nonneg n)]
        exact_mod_cast h1
      simp only [hinge, e1, e2, h0, h1, ↓reduceIte, e3, e4]
    · have e2 : ¬ |(n : ℤ)| < 62 := by
        rw [abs_of_nonneg (Int.natCast_nonneg n)]
        exact_mod_cast h1
      simp only [hinge, e1, e2, h0, h1, ↓reduceIte, e4]

theorem hinge_neg_natCast (n : ℕ) (h0 : n ≠ 0) :
    hinge (-(n : ℤ)) = if n < 62 then 217 / (32 * (n : ℝ)) else 0 := by
  have e1 : -(n : ℤ) ≠ 0 := by
    rw [neg_ne_zero]
    exact_mod_cast h0
  have e3 : |((-(n : ℤ) : ℤ) : ℝ)| = n := by
    rw [Int.cast_neg, Int.cast_natCast, abs_neg]
    exact abs_of_nonneg (Nat.cast_nonneg n)
  have e4 : max (((-(n : ℤ) : ℤ) : ℝ)) 0 = 0 := by
    rw [Int.cast_neg, Int.cast_natCast]
    exact max_eq_right (neg_nonpos.2 (Nat.cast_nonneg n))
  by_cases h1 : n < 62
  · have e2 : |(-(n : ℤ))| < 62 := by
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg n)]
      exact_mod_cast h1
    simp only [hinge, e1, e2, h1, ↓reduceIte, e3, e4, zero_add]
  · have e2 : ¬ |(-(n : ℤ))| < 62 := by
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg n)]
      exact_mod_cast h1
    simp only [hinge, e1, e2, h1, ↓reduceIte, e4, zero_add]

theorem extraN_cast (a : ℕ) : (extraN a : ℝ) =
    32 * lcm61 * (if a = 0 then 4 else if a < 62 then 217 / (32 * (a : ℝ)) else 0) := by
  unfold extraN
  by_cases h0 : a = 0
  · subst h0
    simp only [↓reduceIte]
    push_cast
    ring
  · by_cases h1 : a < 62
    · simp only [h0, h1, ↓reduceIte]
      have hd : a ∣ 217 * lcm61 :=
        Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero (lcm61_dvd a h1 h0)) _
      have ha : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
      rw [Nat.cast_div hd ha]
      push_cast
      field_simp
    · simp [h0, h1]

theorem hingeN_cast (v H : ℕ) : (hingeN v H : ℝ) = 32 * lcm61 * hinge ((v : ℤ) - H) := by
  unfold hingeN
  by_cases h : H ≤ v
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : ((H + n : ℕ) : ℤ) - H = (n : ℤ) := by push_cast; ring
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), e, hinge_natCast, Nat.add_sub_cancel_left]
    push_cast
    rw [extraN_cast]
    ring
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 h)
    have e : (v : ℤ) - ((v + n + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have e' : v + n + 1 - v = n + 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), e, hinge_neg_natCast _ (Nat.succ_ne_zero n), e', extraN_cast]
    simp

/-- `Ftot` at the shifted value of seven rows is the scaled sum of the 128 hinges. -/
theorem Ftot_cast (g : ℕ) (D : ℤ) (hg : (g : ℤ) = D + 1792) :
    (Ftot g : ℝ) = 32 * lcm61 *
      (49 * ∑ v ∈ range 64, hinge (16 * D - (2000 - (v : ℤ))) +
        48 * ∑ v ∈ range 64, hinge (16 * D - (2000 + (v : ℤ)))) := by
  unfold Ftot
  rw [sumTo_eq, sumTo_eq]
  push_cast
  have h1 : ∀ v ∈ range 64, (hingeN (16 * g) (30672 - v) : ℝ) =
      32 * lcm61 * hinge (16 * D - (2000 - (v : ℤ))) := fun v hv => by
    have hv' := mem_range.1 hv
    rw [hingeN_cast]
    congr 2
    omega
  have h2 : ∀ v ∈ range 64, (hingeN (16 * g) (30672 + v) : ℝ) =
      32 * lcm61 * hinge (16 * D - (2000 + (v : ℤ))) := fun v _ => by
    rw [hingeN_cast]
    congr 2
    omega
  rw [sum_congr rfl h1, sum_congr rfl h2, ← mul_sum, ← mul_sum]
  ring

/-- The Chernoff base `r = 1.0238` of `orbit.md`. -/
noncomputable def rr : ℝ := 5119 / 5000

/-- `(cosh (L log r) − 1) / L²`. -/
noncomputable def kap (L : ℕ) : ℝ := ((rr ^ L + (rr ^ L)⁻¹) / 2 - 1) / (L : ℝ) ^ 2

theorem rr_pos : 0 < rr := by unfold rr; norm_num

theorem one_le_rr : 1 ≤ rr := by unfold rr; norm_num

theorem cosh_sub_one (v : ℕ) : (rr ^ v + (rr ^ v)⁻¹) / 2 - 1 =
    ((5119 : ℝ) ^ v - 5000 ^ v) ^ 2 / (2 * (5119 ^ v * 5000 ^ v)) := by
  unfold rr
  rw [div_pow]
  field_simp
  ring

theorem kap_nonneg (L : ℕ) : 0 ≤ kap L := by
  unfold kap
  rw [cosh_sub_one]
  positivity

theorem chord_real (L : ℕ) (hL : 0 < L)
    (hnat : ∀ v, v < L + 1 →
      L ^ 2 * (5119 ^ v - 5000 ^ v) ^ 2 * (5119 ^ L * 5000 ^ L) ≤
        v ^ 2 * (5119 ^ L - 5000 ^ L) ^ 2 * (5119 ^ v * 5000 ^ v))
    (z : ℤ) (hz : |z| ≤ L) : rr ^ z + rr ^ (-z) ≤ 2 * (1 + kap L * (z : ℝ) ^ 2) := by
  obtain ⟨v, hv⟩ := Int.eq_nat_or_neg z
  have hvL : v < L + 1 := by
    rcases hv with rfl | rfl
    · rw [abs_of_nonneg (Int.natCast_nonneg v)] at hz
      omega
    · rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg v)] at hz
      omega
  have e1 : rr ^ z + rr ^ (-z) = rr ^ v + (rr ^ v)⁻¹ := by
    rcases hv with rfl | rfl
    · rw [zpow_neg, zpow_natCast]
    · rw [neg_neg, zpow_neg, zpow_natCast, add_comm]
  have e2 : (z : ℝ) ^ 2 = (v : ℝ) ^ 2 := by
    rcases hv with rfl | rfl <;> simp
  rw [e1, e2]
  have h5 : ∀ n : ℕ, (5000 : ℕ) ^ n ≤ 5119 ^ n := fun n => Nat.pow_le_pow_left (by norm_num) n
  have hc : (L : ℝ) ^ 2 * ((5119 : ℝ) ^ v - 5000 ^ v) ^ 2 * (5119 ^ L * 5000 ^ L) ≤
      (v : ℝ) ^ 2 * ((5119 : ℝ) ^ L - 5000 ^ L) ^ 2 * (5119 ^ v * 5000 ^ v) := by
    have := (Nat.cast_le (α := ℝ)).2 (hnat v hvL)
    push_cast [Nat.cast_sub (h5 v), Nat.cast_sub (h5 L)] at this
    exact this
  have hLr : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have key : (rr ^ v + (rr ^ v)⁻¹) / 2 - 1 ≤ kap L * (v : ℝ) ^ 2 := by
    unfold kap
    rw [cosh_sub_one, cosh_sub_one, div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
      (by positivity)]
    linarith
  linarith

theorem zpow_sum' {ι : Type*} (s : Finset ι) {a : ℝ} (ha : a ≠ 0) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, zpow_add₀ ha, ih]

theorem card_shell (d w : ℕ) : (#(shell d w) : ℝ) = d.choose w * 2 ^ w := by
  have h := sum_shell_prod w (fun (_ : Fin d) (_ : ℤ) => (1 : ℝ))
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  have h2 : ∀ S ∈ powersetCard w (univ : Finset (Fin d)),
      (∏ p : Fin d, if p ∈ S then (1 + 1 : ℝ) else 1) = 2 ^ w := fun S hS => by
    rw [prod_ite_mem, univ_inter, prod_const, (mem_powersetCard.1 hS).2]
    norm_num
  rw [sum_congr rfl h2, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem card_shell_128 : (#(shell 128 31) : ℝ) = cardShell := by
  rw [card_shell, ← choose_eq]
  push_cast
  ring

/-- The arithmetic-geometric mean inequality for seven nonnegative reals, from Maclaurin. -/
theorem prod_seven_le (a : Fin 7 → ℝ) (ha : ∀ r, 0 ≤ a r) : ∏ r, a r ≤ ((∑ r, a r) / 7) ^ 7 := by
  have h := esym_le ha (univ : Finset (Fin 7)) 7
  have hp : powersetCard 7 (univ : Finset (Fin 7)) = {univ} := by
    have := powersetCard_self (univ : Finset (Fin 7))
    simpa using this
  simpa [esym, hp] using h

/-- The moment generating function of one shell row (`fullrank/retries.md`: Maclaurin and the
chord of `cosh` through 32). -/
theorem shell_mgf (y : Fin 128 → ℤ) (hy : ∀ i, |y i| ≤ 32) :
    ∑ c ∈ shell 128 31, rr ^ dot c y ≤
      #(shell 128 31) * (1 + kap 32 * (∑ i, ((y i : ℤ) : ℝ) ^ 2) / 128) ^ 31 := by
  have h1 : ∀ c ∈ shell 128 31, rr ^ dot c y = ∏ p, rr ^ (c p * y p) := fun c _ => by
    unfold dot
    exact zpow_sum' _ rr_pos.ne' _
  rw [sum_congr rfl h1, sum_shell_prod 31 (fun p e => rr ^ (e * y p))]
  have h2 : ∀ S ∈ powersetCard 31 (univ : Finset (Fin 128)),
      (∏ p, if p ∈ S then rr ^ (1 * y p) + rr ^ (-1 * y p) else rr ^ (0 * y p)) =
        ∏ p ∈ S, (rr ^ y p + rr ^ (-y p)) := fun S _ => by
    rw [← univ_inter S, ← prod_ite_mem]
    refine prod_congr rfl fun p _ => ?_
    simp
  rw [sum_congr rfl h2]
  have hx : ∀ p, 0 ≤ rr ^ y p + rr ^ (-y p) := fun p =>
    add_nonneg (zpow_nonneg rr_pos.le _) (zpow_nonneg rr_pos.le _)
  have h3 := esym_le hx (univ : Finset (Fin 128)) 31
  unfold esym at h3
  refine h3.trans ?_
  rw [card_univ, Fintype.card_fin, card_shell]
  have h4 : ∑ p, (rr ^ y p + rr ^ (-y p)) ≤
      2 * (128 + kap 32 * ∑ i, ((y i : ℤ) : ℝ) ^ 2) := by
    have h5 : ∀ p ∈ (univ : Finset (Fin 128)),
        rr ^ y p + rr ^ (-y p) ≤ 2 * (1 + kap 32 * ((y p : ℤ) : ℝ) ^ 2) := fun p _ =>
      chord_real 32 (by norm_num) chord32 (y p) (by exact_mod_cast hy p)
    refine (sum_le_sum h5).trans_eq ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    simp
  have h6 : (∑ p, (rr ^ y p + rr ^ (-y p))) / ((128 : ℕ) : ℝ) ≤
      2 * (1 + kap 32 * (∑ i, ((y i : ℤ) : ℝ) ^ 2) / 128) := by
    rw [div_le_iff₀ (by norm_num)]
    push_cast
    linarith
  have h7 : 0 ≤ (∑ p, (rr ^ y p + rr ^ (-y p))) / ((128 : ℕ) : ℝ) :=
    div_nonneg (sum_nonneg fun p _ => hx p) (by positivity)
  calc ((128 : ℕ).choose 31 : ℝ) * ((∑ p, (rr ^ y p + rr ^ (-y p))) / ((128 : ℕ) : ℝ)) ^ 31
      ≤ ((128 : ℕ).choose 31 : ℝ) *
          (2 * (1 + kap 32 * (∑ i, ((y i : ℤ) : ℝ) ^ 2) / 128)) ^ 31 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h7 h6 31) (Nat.cast_nonneg _)
    _ = _ := by ring

end Enc

end AkitaOffset
