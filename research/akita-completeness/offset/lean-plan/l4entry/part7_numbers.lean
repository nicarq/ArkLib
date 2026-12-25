/-! ## The constants of Lemma 5.4 at C1 and the value of `T_4in`

Parameters (completeness-v2.md Section 8): `δ_F = 192,871`, `δ_t = 37,656`, `s = 254,883`,
`q = 567,090`. Inputs, each rounded up from the exact rational of `completeness-v2/v2.py`
(`l4entry/numbers.py` prints them):
* `E_Q ≤ 39,879,985.9776081`,
* `E ‖G‖_F² = Σ_e (m_e · E‖K_r‖_F² + m_e (m_e − 1) · Σ_k d_k²) ≤ 60,945,032,805.4761`,
* `V_LF ≤ 2,838,639,495.5124`, `M_LF ≤ 2,050.99998066`. -/

namespace AkitaOffset

namespace L4

open Chain Chain.FinProb

/-- `Bernstein.exp_neg_le` with the lower bound for `e` as a parameter. -/
theorem exp_neg_le2 (k n : ℕ) {e0 f x c : ℝ} (he0 : 0 ≤ e0) (he : e0 ≤ Real.exp 1)
    (hf : 0 ≤ f) (hx : k + f ≤ x) (hc : 0 ≤ c)
    (h : 1 ≤ c * (e0 ^ k * ∑ i ∈ range n, f ^ i / (i.factorial : ℝ))) :
    Real.exp (-x) ≤ c := by
  have h1 : e0 ^ k ≤ Real.exp k := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ he0 he k
  have h2 := Real.sum_le_exp_of_nonneg hf n
  have h3 : Real.exp k * Real.exp f ≤ Real.exp x := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 hx
  have h4 : e0 ^ k * ∑ i ∈ range n, f ^ i / (i.factorial : ℝ) ≤ Real.exp k * Real.exp f :=
    mul_le_mul h1 h2 (sum_nonneg fun i _ => by positivity) (Real.exp_pos _).le
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  exact h.trans (mul_le_mul_of_nonneg_left (h4.trans h3) hc)

theorem e0_le : (2.718281828459 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 18
  refine le_trans ?_ h
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `tail_LF(δ_F)` to 15 digits. `Bernstein.tail_LF_le` gives `0.001908489`, which is too coarse
for the 12-digit table value of `T_4in`. -/
theorem tail_F_le :
    Real.exp (-((192871 : ℝ) ^ 2) / (2 * (2838639495.5124 + 2050.99998066 * 192871 / 3)))
      ≤ 0.001908488989709 := by
  rw [neg_div]
  refine exp_neg_le2 6 14 (e0 := 2.718281828459) (f := 0.261443454877) (by norm_num) e0_le
    (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem frac_mono {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c) :
    a / (a + c) ≤ b / (b + c) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem sqrt_le_of_sq {v r : ℝ} (hr : 0 ≤ r) (h : v ≤ r ^ 2) : Real.sqrt v ≤ r :=
  Real.sqrt_le_iff.2 ⟨hr, h⟩

/-- `(W · E‖z_3‖²_w)^{1/2}` of Step 3. -/
theorem r1_bound :
    Real.sqrt (114688 * (1210582240 + 39879985.9776081)) ≤ 11975517.181855652 :=
  sqrt_le_of_sq (by norm_num) (by norm_num)

/-- `sd(Ξ)` of Step 5b. -/
theorem r2_bound :
    Real.sqrt (2 * (85 / 4 : ℝ) ^ 2 * 60945032805.4761) ≤ 7418961.029176903 :=
  sqrt_le_of_sq (by norm_num) (by norm_num)

/-- `2 sd(ΣT)` of Step 5c. -/
theorem r3_bound :
    Real.sqrt (4 * (((5 : ℕ) : ℝ) * (85 / 4 * (38440 * 39879985.9776081))))
      ≤ 25524876.707169098 :=
  sqrt_le_of_sq (by norm_num) (by norm_num)

/-- The four terms of Lemma 5.4 after the coupling, and the coupling cost
`TV = 42,240 · 99 / 2^32`, sum to at most the table value of `T_4in`. -/
theorem parts_sum :
    (0.001908488989709 : ℝ)
      + 2 * ((1210582240 + 39879985.9776081) / 1024 + 11975517.181855652 / 32 + 114688 / 4)
        / (2 * ((1210582240 + 39879985.9776081) / 1024 + 11975517.181855652 / 32 + 114688 / 4)
          + 37656 ^ 2)
      + (7418961.029176903 + 25524876.707169098) ^ 2
        / ((7418961.029176903 + 25524876.707169098) ^ 2 + (1024 * 254883) ^ 2)
      + 39879985.9776081 / (1024 * 567090)
      ≤ 0.089525291961 - 42240 * 99 / 2 ^ 32 := by
  norm_num

/-- `E_Q ≤ W* · (262,528 + 229,376 (E z_2²/65,536 + 1/4) + 43,008)` at the sharp inputs. -/
theorem EQ0_of_inputs {Wstar ez2 : ℝ} (hW : Wstar ≤ 54.407602653973)
    (hz0 : 0 ≤ ez2) (hz : ez2 ≤ 105744.4398224) :
    Wstar * (262528 + 229376 * (ez2 / 65536 + 1 / 4) + 43008) ≤ 39879985.9776081 := by
  have h1 : 262528 + 229376 * (ez2 / 65536 + 1 / 4) + 43008
      ≤ 262528 + 229376 * (105744.4398224 / 65536 + 1 / 4) + 43008 := by linarith
  have h2 : (0 : ℝ) ≤ 262528 + 229376 * (ez2 / 65536 + 1 / 4) + 43008 := by positivity
  calc Wstar * (262528 + 229376 * (ez2 / 65536 + 1 / 4) + 43008)
      ≤ 54.407602653973 * (262528 + 229376 * (105744.4398224 / 65536 + 1 / 4) + 43008) :=
        mul_le_mul hW h1 h2 (by norm_num)
    _ ≤ 39879985.9776081 := by norm_num

/-- `E‖G‖_F² ≤ Σ_e (m_e · E‖K_r‖_F² + m_e (m_e − 1) Σ_k d_k²)` at the sharp inputs, with
`Σ_e m_e = 4,688`, `Σ_e m_e (m_e − 1) = 38,304` and
`E‖K_r‖_F² ≤ 62 · 22,568 + 4 · 416 · 960 = 2,996,656`. -/
theorem kappa0_of_inputs {Sd2 : ℝ} (h : Sd2 ≤ 1224329.299224) :
    4688 * (62 * 22568 + 4 * 416 * 960) + 38304 * Sd2 ≤ (60945032805.4761 : ℝ) := by
  linarith

end L4

end AkitaOffset

