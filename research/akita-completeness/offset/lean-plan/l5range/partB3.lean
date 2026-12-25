
/-! ## hr.md Lemma 4.2 with the numbers -/

section Odd

open Real

/-- The digit laws of the three field rows of an odd position: digits 1, 3 and 5 (digit 3 has
the law of digit 2). -/
def cntsO : Fin 3 → ℕ → ℕ := ![cntF1, cntF2, cntF5]

def b1O : Fin 3 → ℕ := ![bF, bF, bF]

def bO : ℕ := 2 ^ 12920

theorem prod_odd (f : ℕ → (ℕ → ℕ) → ℕ) :
    ∏ r, f (b1O r) (cntsO r) = f bF cntF1 * f bF cntF2 * f bF cntF5 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, b1O, cntsO, Matrix.cons_val_zero,
    Matrix.cons_val_succ, mul_one]
  ring

theorem rowMass_odd : ∀ r, rowMass 64 32 48 (cntsO r) < b1O r := by
  decide +kernel

theorem mass_odd : (∏ r, rowMass 64 32 48 (cntsO r)) * 64 * 2 ^ 14 < bO := by
  decide +kernel

theorem two_le_bO : 2 ≤ bO := by
  decide +kernel

theorem odd_check :
    strictN (rowRep 64 32 48 bO 14 bF cntF1 * rowRep 64 32 48 bO 14 bF cntF2 *
      rowRep 64 32 48 bO 14 bF cntF5 * gsum bO 64)
      (hazCheck bO 14 73 72 3904 8000 4140588357988 1712690073340 (10 ^ 24)) = true := by
  decide +kernel

/-- **The hazard constants of the odd positions** at `e^h = 73/72` (`h ≈ 0.013793`): for the
three field rows and the offset under the shell, and every shift `|y| ≤ 7936`,
`Pr[X + U + y > 2015] ≤ 4.140588357988·10⁻¹² (73/72)^y` and
`Pr[X + U + y < −2080] ≤ 1.712690073340·10⁻¹² (72/73)^y`. -/
theorem odd_hazard (y : ℤ) (hy : |y| ≤ (7936 : ℕ)) :
    (upW 64 32 48 cntsO 2015 y : ℝ) ≤
        (4140588357988 : ℕ) / (10 ^ 24 : ℕ) * (((73 : ℕ) : ℝ) / (72 : ℕ)) ^ y *
          goodW 64 32 48 cntsO ∧
      (dnW 64 32 48 cntsO (-2080) y : ℝ) ≤
        (1712690073340 : ℕ) / (10 ^ 24 : ℕ) * ((((73 : ℕ) : ℝ) / (72 : ℕ)) ^ y)⁻¹ *
          goodW 64 32 48 cntsO :=
  hazard (by norm_num) bO 14 14 b1O cntsO 73 72 3904 8000 _ _ _ (-2080) 2015 7936 (by norm_num)
    rowMass_odd (by norm_num) two_le_bO mass_odd (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [lawN, prod_odd (rowRep 64 32 48 bO 14)]; exact odd_check) y hy

/-- `K = C⁺ + C⁻` of the odd positions at `e^h = 73/72`. -/
noncomputable def Kodd : ℝ := 5853278431328 / 10 ^ 24

/-- `(31/128) κ(h)` at `e^h = 73/72`. -/
noncomputable def codd : ℝ := 31 / 128 * kap (log (73 / 72))

/-- **hr.md Lemma 4.2, one coefficient.** Three field rows with the exact digit laws, a uniform
offset in `[-32, 31]` and four top rows with cells `|s| ≤ 64` of energy `E`, all seven masks in
the signed shell: the coefficient leaves `[-2080, 2015]` with probability at most
`K exp (c E)`. -/
theorem odd_coefficient (s : Fin 4 → Fin 128 → ℤ) (hs : ∀ r i, |s r i| ≤ 64) :
    ∑ c ∈ shellTs 128 31 4, (outWy 64 32 48 cntsO (-2080) 2015 (topSum s c) : ℝ) ≤
      Kodd * exp (codd * ∑ r, ∑ i, (s r i : ℝ) ^ 2) * goodW 64 32 48 cntsO *
        (shellN 128 31 : ℝ) ^ 4 := by
  have h := outside_le (N := 128) (k := 31) (nT := 4) (by norm_num) cntsO (-2080) 2015
    (ρ := ((73 : ℕ) : ℝ) / (72 : ℕ)) (by norm_num) (by positivity) (by positivity)
    (fun y hy => odd_hazard y (by simpa using hy)) s hs
  have e1 : ((4140588357988 : ℕ) : ℝ) / (10 ^ 24 : ℕ) + (1712690073340 : ℕ) / (10 ^ 24 : ℕ) =
      Kodd := by
    unfold Kodd
    norm_num
  have e2 : ((31 : ℕ) : ℝ) / (128 : ℕ) * kap (log (((73 : ℕ) : ℝ) / (72 : ℕ))) = codd := by
    unfold codd
    norm_num
  rw [e1, e2] at h
  exact h

theorem codd_nonneg : 0 ≤ codd := mul_nonneg (by norm_num) (kap_nonneg _)

theorem codd_le : codd ≤ 24574343233 / 10 ^ 15 := by
  have h64 : exp (64 * log (73 / 72)) = (73 / 72 : ℝ) ^ 64 := by
    rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log (by norm_num)]
  rw [codd, kap, cosh_eq, exp_neg, h64]
  norm_num

theorem exp_le_of_pow {x : ℝ} (p en ed : ℕ) (hx : x ≤ p / 128) (hed : 0 < ed)
    (hpe : 27182818286 ^ p * ed ^ 128 ≤ en ^ 128 * (10 ^ 10) ^ p) : exp x ≤ (en : ℝ) / ed := by
  have hedr : (0 : ℝ) < ed := by exact_mod_cast hed
  refine (exp_le_exp.2 hx).trans ?_
  refine (pow_le_pow_iff_left₀ (exp_pos _).le (by positivity) (by norm_num : (128 : ℕ) ≠ 0)).1 ?_
  have h1 : exp ((p : ℝ) / 128) ^ 128 = exp 1 ^ p := by
    rw [← exp_nat_mul, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : (27182818286 : ℝ) ^ p * (ed : ℝ) ^ 128 ≤ (en : ℝ) ^ 128 * (10 ^ 10) ^ p := by
    exact_mod_cast hpe
  have h3 : exp 1 ^ p ≤ (27182818286 / 10 ^ 10 : ℝ) ^ p :=
    pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_d9.le.trans (by norm_num)) p
  rw [h1]
  refine h3.trans ?_
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact h2

/-- One grid point of the cap argument: for `Z ≤ zᵢ` and top energy `E ≤ φ(Z)`,
`exp (c E) ≤ en/ed`, checked with `√(2 zᵢ) ≤ a`, `c φ ≤ p/128` and `e^{p/128} ≤ en/ed`. -/
theorem grid_point {z E : ℝ} (hE : E ≤ (√(2 * z) / 64 + √896) ^ 2) {zi a : ℝ} (hzi : z ≤ zi)
    (ha : 0 ≤ a) (ha2 : 2 * zi ≤ a ^ 2) (p en ed : ℕ) (hed : 0 < ed)
    (hp : 24574343233 / 10 ^ 15 * (a / 64 + 299333 / 10000) ^ 2 ≤ (p : ℝ) / 128)
    (hpe : 27182818286 ^ p * ed ^ 128 ≤ en ^ 128 * (10 ^ 10) ^ p) :
    exp (codd * E) ≤ (en : ℝ) / ed := by
  have h1 : √(2 * z) ≤ a := sqrt_le_iff.2 ⟨ha, by linarith⟩
  have h2 : √896 ≤ 299333 / 10000 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h3 : (√(2 * z) / 64 + √896) ^ 2 ≤ (a / 64 + 299333 / 10000) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (div_nonneg (sqrt_nonneg _) (by norm_num)) (sqrt_nonneg _))
      (add_le_add (div_le_div_of_nonneg_right h1 (by norm_num)) h2) 2
  have h4 : codd * E ≤ 24574343233 / 10 ^ 15 * (a / 64 + 299333 / 10000) ^ 2 :=
    (mul_le_mul_of_nonneg_left (hE.trans h3) codd_nonneg).trans
      (mul_le_mul_of_nonneg_right codd_le (sq_nonneg _))
  exact exp_le_of_pow p en ed (h4.trans hp) hed hpe

/-- **hr.md Lemma 4.2 (odd positions) ≤ 0.003845529.** `Z p` is the energy of the four `z_4`
elements under odd position `p`, with `Σ Z ≤ cap_L4 = 776,026,197`; `E p ≤ φ(Z p)` is its top
energy; `pr p`, the failure probability of position `p`, is at most the union over 128 coefficients of the one-coefficient bound with the
density factor `(25/12)^7`. The worst case over the split is bounded on the grid
`0, 30200, 4890000, 382000000, 725000000, cap`. -/
theorem odd_positions (Z E pr : Fin 64 → ℝ) (hZ : ∀ p, 0 ≤ Z p) (hcap : ∑ p, Z p ≤ 776026197)
    (hE : ∀ p, E p ≤ (√(2 * Z p) / 64 + √896) ^ 2)
    (hpr : ∀ p, pr p ≤ 128 * (25 / 12) ^ 7 * Kodd * exp (codd * E p)) :
    ∑ p, pr p ≤ 3845529 / 10 ^ 9 := by
  have hpre : (0 : ℝ) ≤ 128 * (25 / 12) ^ 7 * Kodd := by unfold Kodd; positivity
  have key : ∀ p, pr p ≤ 128 * (25 / 12) ^ 7 * Kodd * (1032053 / 10 ^ 6) +
      3836529 / 10 ^ 9 / 776026197 * Z p := by
    intro p
    have hz := hZ p
    have hzc : Z p ≤ 776026197 :=
      (single_le_sum (fun q _ => hZ q) (mem_univ p)).trans hcap
    have step : ∀ e : ℝ, exp (codd * E p) ≤ e → pr p ≤ 128 * (25 / 12) ^ 7 * Kodd * e :=
      fun e h => (hpr p).trans (mul_le_mul_of_nonneg_left h hpre)
    rcases le_or_gt (Z p) 30200 with h1 | h1
    · have := step _ (grid_point (hE p) h1 (a := 24577 / 100) (by norm_num) (by norm_num) 4
        1032053 1000000 (by norm_num) (by norm_num) (by decide +kernel))
      push_cast at this
      unfold Kodd at this ⊢
      linarith
    rcases le_or_gt (Z p) 4890000 with h2 | h2
    · have := step _ (grid_point (hE p) h2 (a := 31273 / 10) (by norm_num) (by norm_num) 20
        116947 100000 (by norm_num) (by norm_num) (by decide +kernel))
      push_cast at this
      unfold Kodd at this ⊢
      linarith
    rcases le_or_gt (Z p) 382000000 with h3 | h3
    · have := step _ (grid_point (hE p) h3 (a := 552811 / 20) (by norm_num) (by norm_num) 671
        37827999 200000 (by norm_num) (by norm_num) (by decide +kernel))
      push_cast at this
      unfold Kodd at this ⊢
      linarith
    rcases le_or_gt (Z p) 725000000 with h4 | h4
    · have := step _ (grid_point (hE p) h4 (a := 3807887 / 100) (by norm_num) (by norm_num) 1229
        14792305931 1000000 (by norm_num) (by norm_num) (by decide +kernel))
      push_cast at this
      unfold Kodd at this ⊢
      linarith
    · have := step _ (grid_point (hE p) hzc (a := 393961 / 10) (by norm_num) (by norm_num) 1311
        28070864167 1000000 (by norm_num) (by norm_num) (by decide +kernel))
      push_cast at this
      unfold Kodd at this ⊢
      linarith
  refine (sum_le_sum fun p _ => key p).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← mul_sum, nsmul_eq_mul]
  unfold Kodd
  have : 3836529 / 10 ^ 9 / 776026197 * ∑ p, Z p ≤ 3836529 / 10 ^ 9 / 776026197 * 776026197 :=
    mul_le_mul_of_nonneg_left hcap (by norm_num)
  norm_num at this ⊢
  linarith

end Odd
