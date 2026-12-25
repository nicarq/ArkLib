
/-! ## hr.md Lemma 4.1: one coefficient of an even position

At an even position of `S_5` the four response rows hold low digits of `y_4`, uniform on
`[-32, 31]`, and the three field rows hold the digits 0, 2 and 4 of uniform `Z_q` elements
(`q = 2^32 - 99`), whose exact laws are `cntF0` and `cntF2` (digits 2 and 4 have the same law).
The counts are those of `budget.field_stats(64, 6)`, printed by `l5range/laws.py`. -/

section Even

/-- Uniform digits. -/
def cntU : ℕ → ℕ := fun _ => 1

/-- Digit 0 of a uniform `Z_q` element: count of the digit value `d - 32`. -/
def cntF0 : ℕ → ℕ := fun d => if 18 ≤ d ∧ d < 47 then 67108863 else 67108862

/-- Digits 2, 3 and 4. -/
def cntF2 : ℕ → ℕ := fun d => if d = 32 then 67108765 else 67108864

/-- Digit 1. -/
def cntF1 : ℕ → ℕ := fun d =>
  if d = 31 then 67108847 else if d = 32 then 67108800 else if d = 33 then 67108846 else 67108864

/-- Digit 5, the top digit. -/
def cntF5 : ℕ → ℕ := fun d =>
  if d = 30 then 528349102 else if d = 34 then 545392623
  else if 31 ≤ d ∧ d ≤ 33 then 1073741824 else 0

theorem cnt_totals : uW 64 cntU = 64 ∧ uW 64 cntF0 = 4294967197 ∧ uW 64 cntF1 = 4294967197 ∧
    uW 64 cntF2 = 4294967197 ∧ uW 64 cntF5 = 4294967197 := by decide +kernel

def bU : ℕ := 2 ^ 971

def bF : ℕ := 2 ^ 4299

def bE : ℕ := 2 ^ 16787

/-- The digit laws of the seven rows of an even position. -/
def cntsE : Fin 7 → ℕ → ℕ := ![cntU, cntU, cntU, cntU, cntF0, cntF2, cntF2]

def b1E : Fin 7 → ℕ := ![bU, bU, bU, bU, bF, bF, bF]

theorem prod_even (f : ℕ → (ℕ → ℕ) → ℕ) :
    ∏ r, f (b1E r) (cntsE r) = f bU cntU ^ 4 * f bF cntF0 * f bF cntF2 ^ 2 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, b1E, cntsE, Matrix.cons_val_zero,
    Matrix.cons_val_succ, mul_one]
  ring

theorem rowMass_even : ∀ r, rowMass 64 32 48 (cntsE r) < b1E r := by
  decide +kernel

theorem mass_even : (∏ r, rowMass 64 32 48 (cntsE r)) * 64 + 1 < bE := by
  decide +kernel

theorem even_check :
    strictN (rowRep 64 32 48 bE 12 bU cntU ^ 4 * rowRep 64 32 48 bE 12 bF cntF0 *
      rowRep 64 32 48 bE 12 bF cntF2 ^ 2 * gsum bE 64)
      (outCheck bE 11840 15936 1283716364298 (10 ^ 20)) = true := by
  decide +kernel

/-- **hr.md Lemma 4.1, one coefficient.** Under the signed shell for the seven masks, uniform low
digits in rows 0 to 3, the exact field-digit laws in rows 4 to 6 and a uniform offset in
`[-32, 31]`, the coefficient leaves `[-2080, 2015]` with probability at most
`1.283716364298 · 10^-8`. -/
theorem even_coefficient :
    outW 64 32 48 cntsE (-2080) 2015 * 10 ^ 20 ≤ 1283716364298 * goodW 64 32 48 cntsE :=
  outW_le_of_check (by norm_num) bE 12 b1E cntsE (-2080) 2015 11840 15936 _ _ (by norm_num)
    rowMass_even mass_even (by norm_num) (by norm_num)
    (by rw [lawN, prod_even (rowRep 64 32 48 bE 12)]; exact even_check)

/-- `EVEN` of `hr/l5.log` (`0x1.257ceb5ae3fbfp-6`), the value `finish.py` and `v2.py` use. -/
def evenLog : ℚ := 5163094903766975 / 288230376151711744

/-- The union over the `64 · 128` coefficients of the even positions, with the density factor
`(25/12)^7` of the inner set in the shell, is at most `EVEN ≤ 0.017913084`. -/
theorem even_le : (64 * 128 : ℚ) * (25 / 12) ^ 7 * (1283716364298 / 10 ^ 20) ≤ evenLog ∧
    evenLog ≤ 17913084 / 10 ^ 9 := by
  unfold evenLog
  constructor <;> norm_num

end Even
