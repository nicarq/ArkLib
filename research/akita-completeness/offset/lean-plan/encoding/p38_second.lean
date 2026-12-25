namespace AkitaOffset

namespace Enc

theorem inv_pow_split (n m N : ℕ) (h : n + m = N) :
    (rr ^ n)⁻¹ = (5000 : ℝ) ^ n * 5119 ^ m / 5119 ^ N := by
  subst h
  unfold rr
  rw [div_pow, inv_div, pow_add]
  field_simp

/-- The sum of `r^(-n)` over the 128 thresholds. -/
theorem rsum_eq :
    ∑ v ∈ range 64, ((rr ^ (2048 - (v : ℤ)))⁻¹ + (rr ^ (2049 + (v : ℤ)))⁻¹) =
      (Rn : ℝ) / 5119 ^ 2112 := by
  unfold Rn
  rw [sumTo_eq, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun v hv => ?_
  have hv' := mem_range.1 hv
  have e1 : (2048 - (v : ℤ)) = ((2048 - v : ℕ) : ℤ) := by omega
  have e2 : (2049 + (v : ℤ)) = ((2049 + v : ℕ) : ℤ) := by omega
  rw [e1, e2, zpow_natCast, zpow_natCast, inv_pow_split (2048 - v) (64 + v) 2112 (by omega),
    inv_pow_split (2049 + v) (63 - v) 2112 (by omega)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [add_div]

/-- The exact slope is at most `Mc`. -/
theorem slope_le : kap 32 / (7 * 128) ≤ Mc := by
  unfold kap Mc
  rw [cosh_sub_one]
  simp only [Nat.cast_ofNat]
  have h : ((5119 : ℝ) ^ 32 - 5000 ^ 32) ^ 2 * 10 ^ 30 ≤
      323584740045928169205139 * (2 * ((5119 : ℝ) ^ 32 * 5000 ^ 32) * (1024 * 7 * 128)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sub (Nat.pow_le_pow_left (by norm_num : 5000 ≤ 5119) 32)] using
      (Nat.cast_le (α := ℝ)).2 M_nat
  have hA : (0 : ℝ) < 5119 ^ 32 := by positivity
  have hB : (0 : ℝ) < 5000 ^ 32 := by positivity
  generalize (5119 : ℝ) ^ 32 = A at *
  generalize (5000 : ℝ) ^ 32 = B at *
  rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem intercept_aux (A B a R : ℝ) (hA : 0 < A) (hB : 0 < B) (ha : 0 < a)
    (h : 128 * 25 ^ 7 * R * (8 * 3844 * (A * B) + 217 * (A - B) ^ 2) * 10 ^ 30 ≤
      74939069741553 * (12 ^ 7 * 64 * a * (8 * 3844 * (A * B)))) :
    (1 + 217 / 4 * ((A - B) ^ 2 / (2 * (A * B)) / (62 : ℝ) ^ 2)) * (R / a) *
      (128 * 25 ^ 7 * 10 ^ 30) ≤ 74939069741553 * (12 ^ 7 * 64) := by
  have e : (1 + 217 / 4 * ((A - B) ^ 2 / (2 * (A * B)) / (62 : ℝ) ^ 2)) * (R / a) *
      (128 * 25 ^ 7 * 10 ^ 30) =
      (128 * 25 ^ 7 * R * (8 * 3844 * (A * B) + 217 * (A - B) ^ 2) * 10 ^ 30) /
        (a * (8 * 3844 * (A * B))) := by
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  linarith

/-- The exact intercept, with the last-row factor and the sum over the thresholds, against `Cc`. -/
theorem intercept_le :
    (1 + 217 / 4 * kap 62) * ((Rn : ℝ) / 5119 ^ 2112) * (128 * 25 ^ 7 * 10 ^ 30) ≤
      74939069741553 * (12 ^ 7 * 64) := by
  unfold kap
  rw [cosh_sub_one]
  simp only [Nat.cast_ofNat]
  exact intercept_aux _ _ _ _ (by positivity) (by positivity) (by positivity) (by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
      Nat.cast_sub (Nat.pow_le_pow_left (by norm_num : 5000 ≤ 5119) 62)] using
      (Nat.cast_le (α := ℝ)).2 C_nat)

/-- **Second ceiling of one coordinate**: at most `Cc (1 + Mc e)^217 / 128`, `e` the energy of
the seven rows at the position. -/
theorem coord_second {I : Finset (Fin 128 → ℤ)} (hI : Facts I) (y : Fin 7 → Fin 128 → ℤ)
    (hy32 : ∀ r i, |y r i| ≤ 32) (x7 : Fin 128 → ℤ) (hx2 : ∀ i, |x7 i| ≤ 2)
    (hxs : ∑ i, x7 i ^ 2 ≤ 224) :
    (#(badSet I y x7) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 *
      (Cc * (1 + Mc * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 / 128) := by
  have hx2n : ∀ i, |(fun i => -x7 i) i| ≤ 2 := fun i => by
    rw [abs_neg]
    exact hx2 i
  have hxsn : ∑ i, (fun i => -x7 i) i ^ 2 ≤ 224 := by simpa using hxs
  have hy32n : ∀ r i, |(fun r i => -y r i) r i| ≤ 32 := fun r i => by
    rw [abs_neg]
    exact hy32 r i
  have en : ∑ r, ∑ i, (((fun r i => -y r i) r i : ℤ) : ℝ) ^ 2 =
      ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2 :=
    sum_congr rfl fun r _ => sum_congr rfl fun i _ => by push_cast; ring
  have he0 : 0 ≤ ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2 :=
    sum_nonneg fun r _ => sum_nonneg fun i _ => sq_nonneg _
  have hb : (#(badSet I y x7) : ℝ) ≤ ∑ v ∈ range 64, ((#(upSet I y x7 (2048 - (v : ℤ))) : ℝ) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) := by
    have h := (Nat.cast_le (α := ℝ)).2 (bad_le I y x7)
    rw [Nat.cast_sum] at h
    refine h.trans_eq (sum_congr rfl fun v _ => ?_)
    rw [Nat.cast_add]
  have hk32 := kap_nonneg 32
  have hk62 := kap_nonneg 62
  have hslope := slope_le
  have hM0 : 0 ≤ Mc := le_trans (by positivity) hslope
  have hP : (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 ≤
      (1 + Mc * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 :=
    pow_le_pow_left₀ (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right hslope he0]) 217
  have hP0 : 0 ≤ (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 := by
    positivity
  have hv : ∀ v ∈ range 64, ((#(upSet I y x7 (2048 - (v : ℤ))) : ℝ) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) ≤
      (#(shell 128 31) : ℝ) ^ 7 * #I * (1 + 217 / 4 * kap 62) *
        (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 *
        ((rr ^ (2048 - (v : ℤ)))⁻¹ + (rr ^ (2049 + (v : ℤ)))⁻¹) := fun v _ => by
    have h1 := second_tail hI y hy32 x7 hx2 hxs (2048 - (v : ℤ))
    have h2 := second_tail hI (fun r i => -y r i) hy32n (fun i => -x7 i) hx2n hxsn
      (2049 + (v : ℤ))
    rw [en] at h2
    rw [mul_comm] at h1 h2
    have g1 := (le_mul_inv_iff₀ (zpow_pos rr_pos (2048 - (v : ℤ)))).2 h1
    have g2 := (le_mul_inv_iff₀ (zpow_pos rr_pos (2049 + (v : ℤ)))).2 h2
    rw [mul_add]
    exact add_le_add g1 g2
  have hs := hb.trans (sum_le_sum hv)
  rw [← mul_sum, rsum_eq, card_shell_128] at hs
  have hW := intercept_le
  have hm := mass_pow hI
  have hi : (0 : ℝ) ≤ #I := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ cardShell := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ (Rn : ℝ) / 5119 ^ 2112 := by positivity
  have hK0 : (0 : ℝ) ≤ 1 + 217 / 4 * kap 62 := by positivity
  have hP'0 := hP0.trans hP
  unfold Cc
  generalize (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 = P at *
  generalize (1 + Mc * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 = P' at *
  generalize (1 + 217 / 4 * kap 62) = K at *
  generalize (Rn : ℝ) / 5119 ^ 2112 = R at *
  generalize (cardShell : ℝ) = s at *
  generalize (#I : ℝ) = i at *
  generalize (#(badSet I y x7) : ℝ) = A at *
  have t1 := mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ 128 * 25 ^ 7 * 10 ^ 30)
  have t2 := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ s ^ 7 * i * P)
  have t3 := mul_le_mul_of_nonneg_right hP
    (by positivity : (0 : ℝ) ≤ s ^ 7 * i * (74939069741553 * (12 ^ 7 * 64)))
  have t4 := mul_le_mul_of_nonneg_left hm
    (by positivity : (0 : ℝ) ≤ i * P' * 74939069741553 * 64)
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 128 * 25 ^ 7 * 10 ^ 30)
  linarith

theorem cut_aux (X Y T : ℝ) (hT : 0 < T) (hY : 0 < Y)
    (h : 74939069741553 * X ≤ 2310314239391115540403908 * Y) :
    74939069741553 / T * (X / Y) ≤ 2310314239391115540403908 / T := by
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hT]
  have := mul_le_mul_of_nonneg_right h hT.le
  linarith

/-- The chord: the smaller of the two ceilings of a position is at most affine in the energy. -/
theorem chord_min (e : ℝ) (he : 0 ≤ e) :
    min Hc (Cc * (1 + Mc * e) ^ 217) ≤ Cc + (Hc - Cc) * e / 361267 ∧ Cc ≤ Hc := by
  have hM0 : 0 ≤ Mc := le_trans (by have := kap_nonneg 32; positivity) slope_le
  have hC0 : 0 ≤ Cc := by unfold Cc; positivity
  have hcut : Cc * (1 + Mc * 361267) ^ 217 ≤ Hc := by
    have e1 : 1 + Mc * 361267 =
        ((10 : ℝ) ^ 30 + 323584740045928169205139 * 361267) / 10 ^ 30 := by
      unfold Mc
      rw [add_div, div_self (by positivity), div_mul_eq_mul_div]
    rw [e1, div_pow]
    unfold Cc Hc
    exact cut_aux _ _ _ (by positivity) (by positivity) (by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] using
        (Nat.cast_le (α := ℝ)).2 cut_nat)
  have hHC : Cc ≤ Hc := by
    refine le_trans ?_ hcut
    have : (1 : ℝ) ≤ (1 + Mc * 361267) ^ 217 :=
      one_le_pow₀ (by linarith [mul_nonneg hM0 (by norm_num : (0 : ℝ) ≤ 361267)])
    have := mul_le_mul_of_nonneg_left this hC0
    linarith
  refine ⟨?_, hHC⟩
  by_cases h : e ≤ 361267
  · refine (min_le_right _ _).trans ?_
    have ht0 : 0 ≤ e / 361267 := by positivity
    have ht1 : e / 361267 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      exact h
    have hc := (convexOn_pow 217).2 (x := (1 : ℝ)) (y := 1 + Mc * 361267)
      (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 (by positivity))
      (sub_nonneg.2 ht1) ht0 (by ring)
    have e2 : (1 - e / 361267) • (1 : ℝ) + (e / 361267) • (1 + Mc * 361267) = 1 + Mc * e := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [e2] at hc
    simp only [smul_eq_mul, one_pow, mul_one] at hc
    have h3 := mul_le_mul_of_nonneg_left hc hC0
    have h4 := mul_le_mul_of_nonneg_left hcut ht0
    generalize (1 + Mc * 361267) ^ 217 = Q at *
    generalize (1 + Mc * e) ^ 217 = P at *
    have e3 : Cc + (Hc - Cc) * e / 361267 = Cc * (1 - e / 361267) + e / 361267 * Hc := by ring
    rw [e3]
    linarith
  · refine (min_le_left _ _).trans ?_
    have h1 : 1 ≤ e / 361267 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hHC)
    have e3 : Cc + (Hc - Cc) * e / 361267 = Cc + (Hc - Cc) * (e / 361267) := by ring
    rw [e3]
    linarith

end Enc

end AkitaOffset
