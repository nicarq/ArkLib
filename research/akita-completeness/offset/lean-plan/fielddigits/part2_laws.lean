
/-! ### The three layouts of C1 -/

theorem layout16 : Layout 16 8 2004318071 2290649224 99 4294967296 where
  hb := by norm_num
  hmin := by decide +kernel
  hs := by decide +kernel
  hT := by norm_num [q]
  hA := by norm_num [q]
  hE := by norm_num
  hlt := by norm_num

theorem layout32 : Layout 32 7 2147483598 17734058512 15586574914 19881542111 where
  hb := by norm_num
  hmin := by decide +kernel
  hs := by decide +kernel
  hT := by norm_num [q]
  hA := by norm_num [q]
  hE := by norm_num
  hlt := by norm_num

theorem layout64 : Layout 64 6 2147483598 34905131040 32757647442 37052614639 where
  hb := by norm_num
  hmin := by decide +kernel
  hs := by decide +kernel
  hT := by norm_num [q]
  hA := by norm_num [q]
  hE := by norm_num
  hlt := by norm_num

/-! ### Marginal laws and the two moments of the digit energy -/

/-- The weight that reads the square of digit `i`. -/
def U1 (i : ℕ) : ℕ → ℤ → ℤ := fun k x => if k = i then x ^ 2 else 1

/-- The weight that reads the product of the squares of digits `i` and `j`. -/
def U2 (i j : ℕ) : ℕ → ℤ → ℤ := fun k x => U1 i k x * U1 j k x

/-- The weight that reads the event "digit `i` is `d`". -/
def Um (i : ℕ) (d : ℤ) : ℕ → ℤ → ℤ := fun k x => if k = i then (if x = d then 1 else 0) else 1

/-- The sum over `Z_q` of the product of the digit functions `u`, as a closed recursion. -/
def dp (b δ A E : ℕ) (u : ℕ → ℤ → ℤ) : ℤ :=
  pre b (fun i e => u i ((e : ℤ) - half b)) δ E - pre b (fun i e => u i ((e : ℤ) - half b)) δ A

/-- The digit energy of one field element: the sum of its squared digits (`f_b` of
completeness-v2.md, the unit of `budget.digit_moments`). -/
def fZ (b δ : ℕ) (v : Zq) : ℤ := ∑ i ∈ range δ, digit b δ (fieldRep b δ v) i ^ 2

section Law

variable {b δ T s A E : ℕ} (g : Layout b δ T s A E)
include g

/-- The marginal law of digit `i`. -/
theorem Layout.card_digit {i : ℕ} (hi : i < δ) (d : ℤ) :
    (#(univ.filter fun v : Zq => digit b δ (fieldRep b δ v) i = d) : ℤ)
      = dp b δ A E (Um i d) := by
  rw [dp, ← g.sum_prod (Um i d), card_filter, Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  simp [Um, prod_ite_eq', hi]

theorem Layout.sum_f : ∑ v : Zq, fZ b δ v = psum (fun i => dp b δ A E (U1 i)) δ := by
  rw [psum_eq]
  unfold fZ
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [dp, ← g.sum_prod (U1 i)]
  refine sum_congr rfl fun v _ => ?_
  simp [U1, prod_ite_eq', mem_range.1 hi]

theorem Layout.sum_f_sq :
    ∑ v : Zq, fZ b δ v ^ 2 = psum (fun i => psum (fun j => dp b δ A E (U2 i j)) δ) δ := by
  simp only [psum_eq]
  unfold fZ
  rw [sum_congr rfl fun v _ => (pow_two _).trans (sum_mul_sum _ _ _ _), sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [dp, ← g.sum_prod (U2 i j)]
  refine sum_congr rfl fun v _ => ?_
  simp only [U2]
  rw [prod_mul_distrib]
  simp only [U1, prod_ite_eq', hi, hj, ↓reduceIte]

/-- The range of the digit energy: `k` balanced digits and a top digit in `[lo − h, hi − h]`. -/
theorem Layout.fZ_le (h lo hi k : ℕ) (c : ℤ) (hδ : δ = k + 1) (hh : half b = h) (hb2 : b = 2 * h)
    (hlo : lo * b ^ (δ - 1) ≤ A) (hhi : E ≤ (hi + 1) * b ^ (δ - 1)) (hhb : hi < b)
    (hc : ∀ x : ℤ, (lo : ℤ) - h ≤ x → x ≤ (hi : ℤ) - h → x ^ 2 ≤ c) (v : Zq) :
    fZ b δ v ≤ k * (h : ℤ) ^ 2 + c := by
  have htop := g.top_mem lo hi (by omega) hlo hhi hhb v
  have hlow : ∀ i ∈ range k, digit b δ (fieldRep b δ v) i ^ 2 ≤ (h : ℤ) ^ 2 := by
    intro i hi
    have hd := g.digit_mem v (i := i) (by have := mem_range.1 hi; omega)
    have hb2' : (b : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hb2
    rw [hh, hb2'] at hd
    exact sq_le_sq' hd.1 (by linarith [hd.2])
  subst hδ
  unfold fZ
  rw [sum_range_succ]
  refine add_le_add ((sum_le_sum hlow).trans (by simp)) ?_
  rw [Nat.add_sub_cancel, hh] at htop
  exact hc _ htop.1 htop.2

end Law

theorem S1_16 : psum (fun i => dp 16 8 99 4294967296 (U1 i)) 8 = 738734331487 := by
  decide +kernel

theorem S2_16 :
    psum (fun i => psum (fun j => dp 16 8 99 4294967296 (U2 i j)) 8) 8 = 140058864403591 := by
  decide +kernel

theorem S1_32 : psum (fun i => dp 32 7 15586574914 19881542111 (U1 i)) 7 = 2209760664406 := by
  decide +kernel

theorem S2_32 :
    psum (fun i => psum (fun j => dp 32 7 15586574914 19881542111 (U2 i j)) 7) 7
      = 1288515957080302 := by
  decide +kernel

theorem S1_64 : psum (fun i => dp 64 6 32757647442 37052614639 (U1 i)) 6 = 7340099066751 := by
  decide +kernel

theorem S2_64 :
    psum (fun i => psum (fun j => dp 64 6 32757647442 37052614639 (U2 i j)) 6) 6
      = 14550724254099567 := by
  decide +kernel

/-- **Exact first and second integer moments** of the digit energy (`budget.digit_moments`). -/
theorem sum_fZ_16 : ∑ v : Zq, fZ 16 8 v = 738734331487 := layout16.sum_f.trans S1_16
theorem sum_fZ_sq_16 : ∑ v : Zq, fZ 16 8 v ^ 2 = 140058864403591 := layout16.sum_f_sq.trans S2_16
theorem sum_fZ_32 : ∑ v : Zq, fZ 32 7 v = 2209760664406 := layout32.sum_f.trans S1_32
theorem sum_fZ_sq_32 : ∑ v : Zq, fZ 32 7 v ^ 2 = 1288515957080302 :=
  layout32.sum_f_sq.trans S2_32
theorem sum_fZ_64 : ∑ v : Zq, fZ 64 6 v = 7340099066751 := layout64.sum_f.trans S1_64
theorem sum_fZ_sq_64 : ∑ v : Zq, fZ 64 6 v ^ 2 = 14550724254099567 :=
  layout64.sum_f_sq.trans S2_64

/-- **The marginal digit laws** (`budget.digit_marginals`): digit `i` equals `e − h` for exactly
`law[i][e]` elements of `Z_q`. -/
theorem marginal16 (i : Fin 8) (e : Fin 16) :
    (#(univ.filter fun v : Zq => digit 16 8 (fieldRep 16 8 v) i = ((e : ℕ) : ℤ) - 8) : ℤ)
      = (law16.getD i []).getD e 0 := by
  rw [layout16.card_digit i.2]
  revert i e
  decide +kernel

theorem marginal32 (i : Fin 7) (e : Fin 32) :
    (#(univ.filter fun v : Zq => digit 32 7 (fieldRep 32 7 v) i = ((e : ℕ) : ℤ) - 16) : ℤ)
      = (law32.getD i []).getD e 0 := by
  rw [layout32.card_digit i.2]
  revert i e
  decide +kernel

theorem marginal64 (i : Fin 6) (e : Fin 64) :
    (#(univ.filter fun v : Zq => digit 64 6 (fieldRep 64 6 v) i = ((e : ℕ) : ℤ) - 32) : ℤ)
      = (law64.getD i []).getD e 0 := by
  rw [layout64.card_digit i.2]
  revert i e
  decide +kernel

/-- **Ranges.** Every base-16 digit lies in `[−8, 7]`, the top digit included. -/
theorem digit16_mem (v : Zq) (i : Fin 8) :
    -8 ≤ digit 16 8 (fieldRep 16 8 v) i ∧ digit 16 8 (fieldRep 16 8 v) i ≤ 7 := by
  have h := layout16.digit_mem v i.2
  have e : half 16 = 8 := by norm_num [half]
  rw [e] at h
  exact ⟨h.1, by have := h.2; push_cast at this; linarith⟩

/-- The top base-32 digit lies in `[−2, 2]`. -/
theorem top32_mem (v : Zq) :
    -2 ≤ digit 32 7 (fieldRep 32 7 v) 6 ∧ digit 32 7 (fieldRep 32 7 v) 6 ≤ 2 := by
  have h := layout32.top_mem 14 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) v
  norm_num [half] at h
  exact h

/-- The top base-64 digit lies in `[−2, 2]`. -/
theorem top64_mem (v : Zq) :
    -2 ≤ digit 64 6 (fieldRep 64 6 v) 5 ∧ digit 64 6 (fieldRep 64 6 v) 5 ≤ 2 := by
  have h := layout64.top_mem 30 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) v
  norm_num [half] at h
  exact h

theorem fZ_le_32 (v : Zq) : fZ 32 7 v ≤ 1540 := by
  have h := layout32.fZ_le 16 14 18 6 4 rfl (by norm_num [half]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x h1 h2 => by norm_num at h1 h2; nlinarith) v
  norm_num at h
  exact h

theorem fZ_le_64 (v : Zq) : fZ 64 6 v ≤ 5124 := by
  have h := layout64.fZ_le 32 30 34 5 4 rfl (by norm_num [half]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x h1 h2 => by norm_num at h1 h2; nlinarith) v
  norm_num at h
  exact h

/-! ### Means and variances under the uniform law -/

/-- The digit energy as a real random variable on `Z_q`. -/
def fE (b δ : ℕ) (v : Zq) : ℝ := ∑ i ∈ range δ, (digit b δ (fieldRep b δ v) i : ℝ) ^ 2

theorem fE_eq (b δ : ℕ) (v : Zq) : fE b δ v = (fZ b δ v : ℝ) := by simp [fE, fZ]

section FinProbLemmas

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

theorem E_const_mul (c : ℝ) (X : Ω → ℝ) : P.E (fun ω => c * X ω) = c * P.E X := by
  simp only [FinProb.E, mul_sum]
  exact sum_congr rfl fun ω _ => by ring

theorem Var_const_mul (c : ℝ) (X : Ω → ℝ) : P.Var (fun ω => c * X ω) = c ^ 2 * P.Var X := by
  unfold FinProb.Var
  rw [E_const_mul, ← E_const_mul P (c ^ 2)]
  congr 1
  funext ω
  ring

theorem Var_eq (X : Ω → ℝ) : P.Var X = P.E (fun ω => X ω ^ 2) - P.E X ^ 2 := by
  have h : ∀ ω, P.w ω * (X ω - P.E X) ^ 2
      = P.w ω * X ω ^ 2 - 2 * P.E X * (P.w ω * X ω) + P.E X ^ 2 * P.w ω := fun ω => by ring
  have hm : ∑ ω, P.w ω * X ω = P.E X := rfl
  unfold FinProb.Var
  rw [FinProb.E, sum_congr rfl fun ω _ => h ω, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, P.sum_one, hm]
  simp only [FinProb.E]
  ring

end FinProbLemmas

theorem unif_E (X : Zq → ℝ) : (FinProb.uniform Zq).E X = (∑ v, X v) / q := by
  show ∑ v, 1 / (Fintype.card Zq : ℝ) * X v = _
  rw [← mul_sum, ZMod.card]
  ring

section Law

variable {b δ T s A E : ℕ} (g : Layout b δ T s A E)
include g

theorem Layout.mean (S1 : ℤ) (h1 : psum (fun i => dp b δ A E (U1 i)) δ = S1) :
    (FinProb.uniform Zq).E (fE b δ) = S1 / q := by
  rw [unif_E, ← h1, ← g.sum_f]
  simp [fE_eq]

theorem Layout.second (S2 : ℤ)
    (h2 : psum (fun i => psum (fun j => dp b δ A E (U2 i j)) δ) δ = S2) :
    (FinProb.uniform Zq).E (fun v => fE b δ v ^ 2) = S2 / q := by
  rw [unif_E, ← h2, ← g.sum_f_sq]
  simp [fE_eq]

end Law

/-- `E f_16`, `E f_32`, `E f_64` of `budget.field_stats`, as exact rationals. -/
def mf16 : ℝ := 738734331487 / 4294967197
def mf32 : ℝ := 2209760664406 / 4294967197
def mf64 : ℝ := 7340099066751 / 4294967197

/-- `Var f_16`, `Var f_32`, `Var f_64` of `budget.field_stats`, as exact rationals. -/
def vf16 : ℝ := 140058864403591 / 4294967197 - mf16 ^ 2
def vf32 : ℝ := 1288515957080302 / 4294967197 - mf32 ^ 2
def vf64 : ℝ := 14550724254099567 / 4294967197 - mf64 ^ 2

/-- **Exact means.** -/
theorem mean16 : (FinProb.uniform Zq).E (fE 16 8) = mf16 := by
  rw [layout16.mean _ S1_16, mf16]; norm_num [q]

theorem mean32 : (FinProb.uniform Zq).E (fE 32 7) = mf32 := by
  rw [layout32.mean _ S1_32, mf32]; norm_num [q]

theorem mean64 : (FinProb.uniform Zq).E (fE 64 6) = mf64 := by
  rw [layout64.mean _ S1_64, mf64]; norm_num [q]

/-- **Exact variances.** -/
theorem var16 : (FinProb.uniform Zq).Var (fE 16 8) = vf16 := by
  rw [Var_eq, layout16.second _ S2_16, mean16, vf16]; norm_num [q]

theorem var32 : (FinProb.uniform Zq).Var (fE 32 7) = vf32 := by
  rw [Var_eq, layout32.second _ S2_32, mean32, vf32]; norm_num [q]

theorem var64 : (FinProb.uniform Zq).Var (fE 64 6) = vf64 := by
  rw [Var_eq, layout64.second _ S2_64, mean64, vf64]; norm_num [q]

/-- **Ranges** (`fmax` of `bernstein/inputs.py`). -/
theorem fE_le_32 (v : Zq) : fE 32 7 v ≤ 1540 := by
  rw [fE_eq]; exact_mod_cast fZ_le_32 v

theorem fE_le_64 (v : Zq) : fE 64 6 v ≤ 5124 := by
  rw [fE_eq]; exact_mod_cast fZ_le_64 v

/-! ### The field block of the three Bernstein tails

A field unit is `c · f(v)` for one coefficient `v` uniform on `Z_q` and its logical weight
`c ∈ {1, 2}`. These lemmas are the field parts of `hmean` and `hV` and the whole of `hM₂` in
`Chain.FinProb.tail_LF_row`, `tail_5_row` and `tail_T_row` of `Bernstein.lean`, with
`Q₂ j = FinProb.uniform Zq` and `X₂ j v = c j * fE b δ v`. -/

section Units

variable {J : Type*} [Fintype J] (c : J → ℝ)

theorem units_mean (X : Zq → ℝ) :
    ∑ j, (FinProb.uniform Zq).E (fun v => c j * X v) = (∑ j, c j) * (FinProb.uniform Zq).E X := by
  simp only [E_const_mul, sum_mul]

theorem units_var (X : Zq → ℝ) :
    ∑ j, (FinProb.uniform Zq).Var (fun v => c j * X v)
      = (∑ j, c j ^ 2) * (FinProb.uniform Zq).Var X := by
  simp only [Var_const_mul, sum_mul]

theorem field32_mean :
    ∑ j, (FinProb.uniform Zq).E (fun v => c j * fE 32 7 v) = (∑ j, c j) * mf32 := by
  rw [units_mean, mean32]

theorem field64_mean :
    ∑ j, (FinProb.uniform Zq).E (fun v => c j * fE 64 6 v) = (∑ j, c j) * mf64 := by
  rw [units_mean, mean64]

theorem field32_var :
    ∑ j, (FinProb.uniform Zq).Var (fun v => c j * fE 32 7 v) = (∑ j, c j ^ 2) * vf32 := by
  rw [units_var, var32]

theorem field64_var :
    ∑ j, (FinProb.uniform Zq).Var (fun v => c j * fE 64 6 v) = (∑ j, c j ^ 2) * vf64 := by
  rw [units_var, var64]

end Units

theorem unit_centered_le (X : Zq → ℝ) {c F : ℝ} (h0 : 0 ≤ c) (h2 : c ≤ 2) (hX : ∀ v, X v ≤ F)
    (hF : (FinProb.uniform Zq).E X ≤ F) (v : Zq) :
    c * X v - (FinProb.uniform Zq).E (fun v => c * X v)
      ≤ 2 * (F - (FinProb.uniform Zq).E X) := by
  rw [E_const_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hX v) h0,
    mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hF)]

/-- `hM₂` of `tail_LF_row`: `M_LF = 2 (1540 − E f_32) ≤ 2,051`. -/
theorem field32_hM {c : ℝ} (h0 : 0 ≤ c) (h2 : c ≤ 2) (v : Zq) :
    c * fE 32 7 v - (FinProb.uniform Zq).E (fun v => c * fE 32 7 v) ≤ 2051 := by
  have h := unit_centered_le (fE 32 7) h0 h2 fE_le_32 (by rw [mean32, mf32]; norm_num) v
  rw [mean32, mf32] at h
  exact h.trans (by norm_num)

/-- `hM₂` of `tail_5_row` and `tail_T_row`: `M_5 = M_T = 2 (5124 − E f_64) ≤ 6,830`. -/
theorem field64_hM {c : ℝ} (h0 : 0 ≤ c) (h2 : c ≤ 2) (v : Zq) :
    c * fE 64 6 v - (FinProb.uniform Zq).E (fun v => c * fE 64 6 v) ≤ 6830 := by
  have h := unit_centered_le (fE 64 6) h0 h2 fE_le_64 (by rw [mean64, mf64]; norm_num) v
  rw [mean64, mf64] at h
  exact h.trans (by norm_num)

/-! ### Uniform balanced digits (completeness-v2.md Step 4 and `budget.uniform_digit`) -/

theorem sum_fin_range {n : ℕ} (f : ℕ → ℝ) :
    (FinProb.uniform (Fin (n + 1))).E (fun d => f d) = (∑ k ∈ range (n + 1), f k) / (n + 1) := by
  show ∑ d : Fin (n + 1), 1 / (Fintype.card (Fin (n + 1)) : ℝ) * f d = _
  rw [← mul_sum, Fin.sum_univ_eq_sum_range, Fintype.card_fin]
  push_cast
  ring

/-- A centered uniform base-16 digit has variance `σ² = 85/4`. -/
theorem uniform16_var :
    (FinProb.uniform (Fin 16)).E (fun d => (((d : ℕ) : ℝ) - 8 + 1 / 2) ^ 2) = 85 / 4 := by
  rw [sum_fin_range (fun k => ((k : ℝ) - 8 + 1 / 2) ^ 2)]
  simp only [sum_range_succ, sum_range_zero]
  norm_num

/-- Its fourth moment is `12937/16`, at most `3σ⁴`. -/
theorem uniform16_fourth :
    (FinProb.uniform (Fin 16)).E (fun d => (((d : ℕ) : ℝ) - 8 + 1 / 2) ^ 4) = 12937 / 16
      ∧ (12937 / 16 : ℝ) ≤ 3 * (85 / 4) ^ 2 := by
  rw [sum_fin_range (fun k => ((k : ℝ) - 8 + 1 / 2) ^ 4)]
  simp only [sum_range_succ, sum_range_zero]
  norm_num

/-- `budget.uniform_digit(32)`: `E l² = 171/2` and `Var l² = 23529/4`. -/
theorem uniform32_sq :
    (FinProb.uniform (Fin 32)).E (fun d => (((d : ℕ) : ℝ) - 16) ^ 2) = 171 / 2
      ∧ (FinProb.uniform (Fin 32)).Var (fun d => (((d : ℕ) : ℝ) - 16) ^ 2) = 23529 / 4 := by
  have h1 : (FinProb.uniform (Fin 32)).E (fun d => (((d : ℕ) : ℝ) - 16) ^ 2) = 171 / 2 := by
    rw [sum_fin_range (fun k => ((k : ℝ) - 16) ^ 2)]
    simp only [sum_range_succ, sum_range_zero]
    norm_num
  refine ⟨h1, ?_⟩
  rw [Var_eq, h1, sum_fin_range (fun k => (((k : ℝ) - 16) ^ 2) ^ 2)]
  simp only [sum_range_succ, sum_range_zero]
  norm_num

/-- `budget.uniform_digit(64)`: `E l² = 683/2` and `Var l² = 373737/4`. -/
theorem uniform64_sq :
    (FinProb.uniform (Fin 64)).E (fun d => (((d : ℕ) : ℝ) - 32) ^ 2) = 683 / 2
      ∧ (FinProb.uniform (Fin 64)).Var (fun d => (((d : ℕ) : ℝ) - 32) ^ 2) = 373737 / 4 := by
  have h1 : (FinProb.uniform (Fin 64)).E (fun d => (((d : ℕ) : ℝ) - 32) ^ 2) = 683 / 2 := by
    rw [sum_fin_range (fun k => ((k : ℝ) - 32) ^ 2)]
    simp only [sum_range_succ, sum_range_zero]
    norm_num
  refine ⟨h1, ?_⟩
  rw [Var_eq, h1, sum_fin_range (fun k => (((k : ℝ) - 32) ^ 2) ^ 2)]
  simp only [sum_range_succ, sum_range_zero]
  norm_num

/-! ### The numeric inputs of the three tails, in exact arithmetic -/

/-- `μ_F = 108 · 224 · E f_32` of Lemma 5.4 Step 2. -/
theorem muF_le : 108 * 224 * mf32 ≤ 12446784.235 := by
  rw [mf32]; norm_num

/-- `hV` of `tail_LF_row`: `V_LF = 512 · 416 · Var l² + 108 · 416 · Var f_32 ≤ 2,838,639,496`. -/
theorem VLF_le : 512 * 416 * (23529 / 4 : ℝ) + 108 * 416 * vf32 ≤ 2838639496 := by
  rw [vf32, mf32]; norm_num

theorem sqrt_le_of {x s : ℝ} (hs : 0 ≤ s) (h : x ≤ s ^ 2) : √x ≤ s :=
  Real.sqrt_le_iff.2 ⟨hs, h⟩

/-- `μ_5` of Section 7.4, at most `44,476,455.5`. -/
theorem mu5_le :
    256 * 224 * (683 / 2 : ℝ) + 256 * 224 / 4 + 64 * 224 * mf64 + 2 * 776026197 / 4096
      ≤ 44476455.5 := by
  rw [mf64]; norm_num

/-- `hV` of `tail_5_row`: `V_5 ≤ 22,595,696,813`, with real square roots. -/
theorem V5_le :
    (√(256 * 416) * (√(373737 / 4) + 1 / 2) + 2 * √776026197 / 64) ^ 2 + 64 * 416 * vf64
      ≤ 22595696813 := by
  have h1 : √(256 * 416 : ℝ) ≤ 326337248869939 / 10 ^ 12 :=
    sqrt_le_of (by norm_num) (by norm_num)
  have h2 : √(373737 / 4 : ℝ) ≤ 305670165374379 / 10 ^ 12 :=
    sqrt_le_of (by norm_num) (by norm_num)
  have h3 : √(776026197 : ℝ) ≤ 6964311689786723 / 250000000000 :=
    sqrt_le_of (by norm_num) (by norm_num)
  have hsd : √(256 * 416 : ℝ) * (√(373737 / 4) + 1 / 2) + 2 * √776026197 / 64
      ≤ 326337248869939 / 10 ^ 12 * (305670165374379 / 10 ^ 12 + 1 / 2)
        + 2 * (6964311689786723 / 250000000000) / 64 := by gcongr
  have h0 : (0 : ℝ) ≤ √(256 * 416 : ℝ) * (√(373737 / 4) + 1 / 2) + 2 * √776026197 / 64 := by
    positivity
  refine (add_le_add (pow_le_pow_left₀ h0 hsd 2) le_rfl).trans ?_
  rw [vf64, mf64]; norm_num

/-- `hmean` of `tail_T_row`: `m* ≤ 34,698,785`. -/
theorem mT_le :
    128 * 224 * (683 / 2 : ℝ) + 128 * 224 / 4 + 63 * 224 * mf64 + 2 * 1603011704 / 4096
      ≤ 34698785 := by
  rw [mf64]; norm_num

/-- `hV` of `tail_T_row`: `V_T ≤ 17,413,516,453`, with real square roots. The margin over the
value with the square roots rounded up at `10^-12` is `0.0037`. -/
theorem VT_le :
    (√(128 * 416) * (√(373737 / 4) + 1 / 2) + 2 * √1603011704 / 64) ^ 2 + 63 * 416 * vf64
      ≤ 17413516453 := by
  have h1 : √(128 * 416 : ℝ) ≤ 450693909433 / 1953125000 :=
    sqrt_le_of (by norm_num) (by norm_num)
  have h2 : √(373737 / 4 : ℝ) ≤ 305670165374379 / 10 ^ 12 :=
    sqrt_le_of (by norm_num) (by norm_num)
  have h3 : √(1603011704 : ℝ) ≤ 40037628601104737 / 10 ^ 12 :=
    sqrt_le_of (by norm_num) (by norm_num)
  have hsd : √(128 * 416 : ℝ) * (√(373737 / 4) + 1 / 2) + 2 * √1603011704 / 64
      ≤ 450693909433 / 1953125000 * (305670165374379 / 10 ^ 12 + 1 / 2)
        + 2 * (40037628601104737 / 10 ^ 12) / 64 := by gcongr
  have h0 : (0 : ℝ) ≤ √(128 * 416 : ℝ) * (√(373737 / 4) + 1 / 2) + 2 * √1603011704 / 64 := by
    positivity
  refine (add_le_add (pow_le_pow_left₀ h0 hsd 2) le_rfl).trans ?_
  rw [vf64, mf64]; norm_num

/-! ### The coupling of completeness-v2.md Lemma 5.4 Step 4 -/

theorem coupling_scalar {x y P M : ℝ} (hP : 0 < P) (hPM : P ≤ M) (hx0 : 0 ≤ x) (hxP : x ≤ P)
    (hxy : x ≤ y) (hy : y ≤ x + (M - P)) : |x / P - y / M| ≤ 1 - P / M := by
  have hM : 0 < M := lt_of_lt_of_le hP hPM
  have hxM : x / M = x / P * (P / M) := by field_simp
  have h1 : x / M ≤ y / M := div_le_div_of_nonneg_right hxy hM.le
  have h2 : y / M ≤ x / M + (1 - P / M) := by
    have h := div_le_div_of_nonneg_right hy hM.le
    rwa [add_div, sub_div, div_self hM.ne'] at h
  have hp0 : 0 ≤ x / P := div_nonneg hx0 hP.le
  have hp1 : x / P ≤ 1 := (div_le_one hP).2 hxP
  have hr1 : P / M ≤ 1 := (div_le_one hM).2 hPM
  rw [abs_le]
  constructor <;>
    nlinarith [mul_nonneg hp0 (sub_nonneg.2 hr1),
      mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hr1)]

/-- **Coupling.** If `φ` embeds `α` in `β`, an event on `ι`-indexed families changes probability
by at most `|ι| (1 − |α|/|β|)` when the uniform law on `α`, pushed along `φ`, is replaced by the
uniform law on `β`. -/
theorem coupling_general {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] [Nonempty α]
    (φ : α → β) (hφ : Function.Injective φ) (A : (ι → β) → Prop) :
    |uPr (ι → α) (fun x => A fun k => φ (x k)) - uPr (ι → β) A|
      ≤ Fintype.card ι * (1 - (Fintype.card α : ℝ) / Fintype.card β) := by
  have hΦ : Function.Injective fun (x : ι → α) k => φ (x k) :=
    fun x y h => funext fun k => hφ (congrFun h k)
  have hST : #(univ.filter fun x : ι → α => A fun k => φ (x k)) ≤ #(univ.filter A) := by
    rw [← card_image_of_injective _ hΦ]
    refine card_le_card fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
  have hsub : univ.filter A ⊆ (univ.filter fun x : ι → α => A fun k => φ (x k)).image
      (fun x k => φ (x k)) ∪ (univ.image fun (x : ι → α) k => φ (x k))ᶜ := by
    intro y hy
    by_cases h : y ∈ univ.image fun (x : ι → α) k => φ (x k)
    · obtain ⟨x, _, rfl⟩ := mem_image.1 h
      exact mem_union_left _
        (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩, rfl⟩)
    · exact mem_union_right _ (mem_compl.2 h)
  have hPM : Fintype.card (ι → α) ≤ Fintype.card (ι → β) := Fintype.card_le_of_injective _ hΦ
  have hTS : #(univ.filter A) ≤ #(univ.filter fun x : ι → α => A fun k => φ (x k))
      + (Fintype.card (ι → β) - Fintype.card (ι → α)) := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [card_image_of_injective _ hΦ, card_compl, card_image_of_injective _ hΦ, card_univ]
  have hP : (0 : ℝ) < Fintype.card (ι → α) := by exact_mod_cast Fintype.card_pos
  have hTS' : (#(univ.filter A) : ℝ) ≤ #(univ.filter fun x : ι → α => A fun k => φ (x k))
      + ((Fintype.card (ι → β) : ℝ) - Fintype.card (ι → α)) := by
    rw [← Nat.cast_sub hPM]
    exact_mod_cast hTS
  have key := coupling_scalar hP (by exact_mod_cast hPM) (Nat.cast_nonneg _)
    (by exact_mod_cast card_le_univ _) (by exact_mod_cast hST) hTS'
  refine (le_of_eq_of_le ?_ key).trans ?_
  · unfold uPr uniformPr
    congr!
  · have ha : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    have hab : (Fintype.card α : ℝ) ≤ Fintype.card β := by
      exact_mod_cast Fintype.card_le_of_injective φ hφ
    have hr0 : 0 ≤ (Fintype.card α : ℝ) / Fintype.card β := div_nonneg ha.le (ha.le.trans hab)
    have hb := one_add_mul_le_pow (a := (Fintype.card α : ℝ) / Fintype.card β - 1)
      (by linarith) (Fintype.card ι)
    rw [Fintype.card_fun, Fintype.card_fun]
    push_cast
    rw [← div_pow]
    rw [add_sub_cancel] at hb
    linarith

/-- The shifted representative `x + 8 (1 + 16 + ⋯ + 16^7)` of the base-16 layout. -/
def nat16 (v : Zq) : ℕ := (fieldRep 16 8 v + ((2290649224 : ℕ) : ℤ)).toNat

/-- The base-16 digit vector of a field element as a point of the cube `[−8, 7]^8`. -/
def enc16 (v : Zq) : Fin 8 → Fin 16 :=
  fun i => ⟨nat16 v / 16 ^ (i : ℕ) % 16, Nat.mod_lt _ (by norm_num)⟩

theorem nat16_spec (v : Zq) :
    nat16 v < 4294967296 ∧ fieldRep 16 8 v = (nat16 v : ℤ) - ((2290649224 : ℕ) : ℤ) := by
  obtain ⟨n, _, hn, e⟩ := layout16.rep_mem v
  have h : nat16 v = n := by
    unfold nat16
    rw [e, sub_add_cancel, Int.toNat_natCast]
  rw [h]
  exact ⟨hn, e⟩

theorem digit_enc16 (v : Zq) (i : Fin 8) :
    ((enc16 v i : ℕ) : ℤ) - 8 = digit 16 8 (fieldRep 16 8 v) i := by
  obtain ⟨hlt, e⟩ := nat16_spec v
  rw [e, layout16.digit_of_mem hlt i.2]
  norm_num [enc16, half]

/-- The digit map is injective: `Z_q` embeds in the cube, which has `2^32` points. -/
theorem enc16_injective : Function.Injective enc16 := by
  intro v v' h
  have hn : nat16 v = nat16 v' :=
    eq_of_digits_eq (b := 16) (by norm_num) 8 _ _ (nat16_spec v).1 (nat16_spec v').1
      fun i hi => by
        have := congrArg (fun f : Fin 8 → Fin 16 => (f ⟨i, hi⟩ : ℕ)) h
        simpa [enc16] using this
  rw [← fieldRep_cast 16 8 v, ← fieldRep_cast 16 8 v', (nat16_spec v).2, (nat16_spec v').2, hn]

/-- **Step 4.** Replacing the base-16 digit vectors of `|ι|` uniform field coefficients by
independent uniform vectors of `[−8, 7]^8` changes the probability of every event by at most
`|ι| · 99 / 2^32`. -/
theorem coupling16 {ι : Type} [Fintype ι] (A : (ι → Fin 8 → ℤ) → Prop) :
    |uPr (ι → Zq) (fun v => A fun k i => digit 16 8 (fieldRep 16 8 (v k)) i)
        - uPr (ι → Fin 8 → Fin 16) (fun u => A fun k i => ((u k i : ℕ) : ℤ) - 8)|
      ≤ Fintype.card ι * (99 / 2 ^ 32) := by
  have h := coupling_general (ι := ι) enc16 enc16_injective
    (fun u => A fun k i => ((u k i : ℕ) : ℤ) - 8)
  simp only [digit_enc16] at h
  refine h.trans (le_of_eq ?_)
  rw [ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num [q]

/-- The coupling cost of the `330 · 128 = 42,240` field coefficients of `S_3`:
`TV = 42,240 · 99 / 2^32 ≤ 9.736419 · 10^-4`. -/
theorem coupling_S3 {ι : Type} [Fintype ι] (hι : Fintype.card ι = 42240)
    (A : (ι → Fin 8 → ℤ) → Prop) :
    |uPr (ι → Zq) (fun v => A fun k i => digit 16 8 (fieldRep 16 8 (v k)) i)
        - uPr (ι → Fin 8 → Fin 16) (fun u => A fun k i => ((u k i : ℕ) : ℤ) - 8)|
      ≤ 9736419 / 10 ^ 10 := by
  refine (coupling16 A).trans ?_
  rw [hι]
  norm_num

end FieldDigits

end

#print axioms FieldDigits.pre_eq
#print axioms FieldDigits.digit_nat
#print axioms FieldDigits.Layout.law
#print axioms FieldDigits.Layout.sum_prod
#print axioms FieldDigits.layout16
#print axioms FieldDigits.layout32
#print axioms FieldDigits.layout64
#print axioms FieldDigits.marginal16
#print axioms FieldDigits.marginal32
#print axioms FieldDigits.marginal64
#print axioms FieldDigits.digit16_mem
#print axioms FieldDigits.top32_mem
#print axioms FieldDigits.top64_mem
#print axioms FieldDigits.sum_fZ_16
#print axioms FieldDigits.sum_fZ_sq_16
#print axioms FieldDigits.sum_fZ_32
#print axioms FieldDigits.sum_fZ_sq_32
#print axioms FieldDigits.sum_fZ_64
#print axioms FieldDigits.sum_fZ_sq_64
#print axioms FieldDigits.mean16
#print axioms FieldDigits.mean32
#print axioms FieldDigits.mean64
#print axioms FieldDigits.var16
#print axioms FieldDigits.var32
#print axioms FieldDigits.var64
#print axioms FieldDigits.fE_le_32
#print axioms FieldDigits.fE_le_64
#print axioms FieldDigits.field32_mean
#print axioms FieldDigits.field64_mean
#print axioms FieldDigits.field32_var
#print axioms FieldDigits.field64_var
#print axioms FieldDigits.field32_hM
#print axioms FieldDigits.field64_hM
#print axioms FieldDigits.uniform16_var
#print axioms FieldDigits.uniform16_fourth
#print axioms FieldDigits.uniform32_sq
#print axioms FieldDigits.uniform64_sq
#print axioms FieldDigits.muF_le
#print axioms FieldDigits.VLF_le
#print axioms FieldDigits.mu5_le
#print axioms FieldDigits.V5_le
#print axioms FieldDigits.mT_le
#print axioms FieldDigits.VT_le
#print axioms FieldDigits.coupling_general
#print axioms FieldDigits.enc16_injective
#print axioms FieldDigits.coupling16
#print axioms FieldDigits.coupling_S3
