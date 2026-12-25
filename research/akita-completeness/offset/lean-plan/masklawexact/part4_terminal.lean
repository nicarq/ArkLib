namespace AkitaOffset

namespace C1

/-! ## 4. The terminal exhaustion row for the exact filter -/

/-- One terminal attempt on a legal `S_T` with `E(S_T) ≤ x` is admitted with probability at
least `g (1 − 31 x / cap_T)`, for one filter `F` with the sampling law `PoolLaw F I 5 151 g` on a
nonempty isotropic set `I`. The statement of `admT_prob` of `Terminal.lean` with the law of one
filter in place of `MaskLaw`; the proof below the first line is `terminal/part4_exhaust.lean`
lines 463 to 540, copied by `masklawexact/build.sh`. -/
theorem admT_prob_of {g : ℝ} (F : Filter) {I : Finset (Fin 128 → ℤ)} (hne : I.Nonempty)
    (hI : Isotropic I) (hlaw : PoolLaw F I 5 151 g) (hg : 0 ≤ g) (s : St 6)
    (hs : Legal6 s) {x : ℝ} (hE : ET s ≤ x) :
    g * (1 - 31 * x / 1135350370) ≤ uPr (At 6) (admT F s) := by
  have hlaw' := hlaw (fun m => normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
@@ADMT@@

/-- Row `T_Tex` of `Model.lean` for the one filter of the edited protocol: for every legal `S_T`
with `E(S_T) ≤ x_T`, all 4,096 terminal attempts are rejected with probability at most `τ`.
This is `RowTex` with `F = outerFilter` in place of "every `F : Filter`". -/
def RowTexExact (xT τ : ℝ) : Prop :=
  ∀ s : St 6, Legal6 s → ET s ≤ xT →
    uPr (Fin 4096 → At 6) (fun a => ∀ k, ¬ admT outerFilter s (a k)) ≤ τ

/-- **Row `T_Tex` for the exact filter** (completeness-v2.md Section 7.7, completeness.md Lemmas
7.8 and 7.10) with `g_5 = 1 − 2^-79`: for every legal `S_T` with `E(S_T) ≤ x_T ≤ 36,098,785`,
all 4,096 terminal attempts are rejected with probability at most
`(1 − g_5 (1 − 31 x_T/cap_T))^4096 ≤ 2·10⁻²⁶`. No hypothesis. -/
theorem rowTexExact {xT : ℝ} (hx : xT ≤ 36098785) : RowTexExact xT (2 / 10 ^ 26) := by
  intro s hs hE
  obtain ⟨I, -, hne, hI, hlaw⟩ := maskLawExact_T
  have hg : (0.999999 : ℝ) ≤ 1 - 1 / 2 ^ 79 := by norm_num
  have hp := admT_prob_of outerFilter hne hI hlaw (le_trans (by norm_num) hg) s hs (hE.trans hx)
  have hp1 := uPr_le_one (admT outerFilter s)
  have hlow : (0.014346 : ℝ) ≤ uPr (At 6) (admT outerFilter s) := by
    refine le_trans ?_ hp
    have h1 : (0.999999 : ℝ) * (1 - 31 * 36098785 / 1135350370)
        ≤ (1 - 1 / 2 ^ 79) * (1 - 31 * 36098785 / 1135350370) :=
      mul_le_mul_of_nonneg_right hg (by norm_num)
    refine le_trans ?_ h1
    norm_num
  rw [uPr_exhaust]
  refine (pow_le_pow_left₀ (by linarith)
    (by linarith : 1 - uPr (At 6) (admT outerFilter s) ≤ 1 - 0.014346) 4096).trans ?_
  have h1 : ((1 : ℝ) - 0.014346) ^ 16 ≤ 0.79359 := by norm_num
  have h2 : (0.79359 : ℝ) ^ 16 ≤ 0.02475 := by norm_num
  have h3 : (0.02475 : ℝ) ^ 16 ≤ 2 / 10 ^ 26 := by norm_num
  have h0 : (0 : ℝ) ≤ (1 - 0.014346) ^ 16 := pow_nonneg (by norm_num) 16
  calc ((1 : ℝ) - 0.014346) ^ 4096 = ((((1 : ℝ) - 0.014346) ^ 16) ^ 16) ^ 16 := by
        rw [← pow_mul, ← pow_mul]
    _ ≤ ((0.79359 : ℝ) ^ 16) ^ 16 :=
        pow_le_pow_left₀ (pow_nonneg h0 16) (pow_le_pow_left₀ h0 h1 16) 16
    _ ≤ (0.02475 : ℝ) ^ 16 := pow_le_pow_left₀ (pow_nonneg (by norm_num) 16) h2 16
    _ ≤ 2 / 10 ^ 26 := h3

/-- Row `T_Tex` for the exact filter at the table value `10⁻¹²` and the threshold
`x_T = 36,098,785`. -/
theorem rowTexExact_table : RowTexExact 36098785 0.000000000001 := fun s h1 h2 =>
  (rowTexExact le_rfl s h1 h2).trans (by norm_num)

end C1

end AkitaOffset
