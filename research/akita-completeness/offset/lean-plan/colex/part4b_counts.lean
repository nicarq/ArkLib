theorem inclTab_eq : (List.range 128).map inclCount = inclTab := by decide +kernel

theorem inclCount_tab (x : ℕ) (hx : x < 128) : inclCount x = inclTab.getD x 0 := by
  rw [← inclTab_eq]
  simp [hx]

theorem inclCount_shift (i j : Fin 128) :
    inclCount ((j.val + 128 - i.val) % 128) = inclTab.getD ((j.val + 128 - i.val) % 128) 0 :=
  inclCount_tab _ (Nat.mod_lt _ (by norm_num))

/-- `Σ_k π_k = 31`. -/
theorem sum_incl : ∑ k : Fin 128, inclCount k.val = 31 * 2 ^ 98 := by
  have h : ∑ k : Fin 128, inclTab.getD k.val 0 = 31 * 2 ^ 98 := by decide +kernel
  rw [← h]
  exact sum_congr rfl fun k _ => inclCount_tab k.val k.2

/-- `π_k` in the form of `budget.PI`: the cylinder weights `C(a, kk) / 2^98` times 1 on a fixed
position and `kk / a` on a free one. -/
theorem incl_eq_budget (k : ℕ) :
    (inclCount k : ℚ) / 2 ^ 98 =
      (cyls.map fun c => (c.a.choose c.kk : ℚ) / 2 ^ 98 *
        ((if k ∈ c.fx then 1 else 0) + (if k < c.a then (c.kk : ℚ) / c.a else 0))).sum := by
  have hdiv : ∀ (l : List Cyl) (f : Cyl → ℚ) (d : ℚ),
      (l.map f).sum / d = (l.map fun x => f x / d).sum := by
    intro l f d
    induction l with
    | nil => simp
    | cons x l ih => simp [add_div, ih]
  unfold inclCount
  rw [Nat.cast_list_sum, List.map_map, hdiv]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  obtain ⟨-, h2, -⟩ := cyls_valid c hc
  have h1 := cyls_kk_pos c hc
  have hch : ((c.a - 1).choose (c.kk - 1) : ℚ) = (c.a.choose c.kk : ℚ) * c.kk / c.a := by
    have h := Nat.add_one_mul_choose_eq (c.a - 1) (c.kk - 1)
    rw [Nat.sub_add_cancel h2, Nat.sub_add_cancel h1] at h
    have ha : (c.a : ℚ) ≠ 0 := by exact_mod_cast h2.ne'
    rw [eq_div_iff ha]
    exact_mod_cast (by rw [mul_comm]; exact h)
  simp only [Function.comp_apply, chooseD_eq]
  push_cast
  rw [hch]
  split_ifs <;> ring

/-- `W* = max_i Σ_j w_j π_{j−i} ≤ 54.407603` (`budget.WSTAR`), with the logical weights `wLog`. -/
theorem wstar_le (i : Fin 128) :
    (∑ j : Fin 128, wLog j.val * (inclCount ((j.val + 128 - i.val) % 128) : ℤ)) * 10 ^ 6 ≤
      54407603 * 2 ^ 98 := by
  have h : ∀ i : Fin 128,
      (∑ j : Fin 128, wLog j.val * (inclTab.getD ((j.val + 128 - i.val) % 128) 0 : ℤ)) * 10 ^ 6 ≤
        54407603 * 2 ^ 98 := by
    decide +kernel
  simp only [inclCount_shift]
  exact h i

/-- The maximum is attained at shift 1: `W* = 17242457540321941940625981548854 / 2^98`. -/
theorem wstar_attained :
    ∑ j : Fin 128, wLog j.val * (inclCount ((j.val + 128 - (1 : Fin 128).val) % 128) : ℤ) =
      17242457540321941940625981548854 ∧
    ∀ i : Fin 128, ∑ j : Fin 128, wLog j.val * (inclCount ((j.val + 128 - i.val) % 128) : ℤ) ≤
      17242457540321941940625981548854 := by
  have h : ∑ j : Fin 128,
        wLog j.val * (inclTab.getD ((j.val + 128 - (1 : Fin 128).val) % 128) 0 : ℤ) =
        17242457540321941940625981548854 ∧
      ∀ i : Fin 128,
        ∑ j : Fin 128, wLog j.val * (inclTab.getD ((j.val + 128 - i.val) % 128) 0 : ℤ) ≤
          17242457540321941940625981548854 := by
    decide +kernel
  simp only [inclCount_shift]
  exact h

theorem scaled_sum_le (w : Fin 128 → ℤ) (g : Fin 128 → ℕ)
    (h : (∑ j : Fin 128, w j * (g j : ℤ)) * 10 ^ 6 ≤ 54407603 * 2 ^ 98) :
    ∑ j : Fin 128, (w j : ℝ) * ((g j : ℝ) / 2 ^ 98) ≤ 54.407603 := by
  have hR : ((∑ j : Fin 128, w j * (g j : ℤ) : ℤ) : ℝ) * 10 ^ 6 ≤ 54407603 * 2 ^ 98 := by
    exact_mod_cast h
  have e : ∑ j : Fin 128, (w j : ℝ) * ((g j : ℝ) / 2 ^ 98) =
      ((∑ j : Fin 128, w j * (g j : ℤ) : ℤ) : ℝ) / 2 ^ 98 := by
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  rw [e, div_le_iff₀ (by positivity)]
  norm_num at hR ⊢
  linarith

/-- `W* ≤ 54.407603` over the reals, with `π_k = inclCount k / 2^98`. -/
theorem wstar_real (i : Fin 128) :
    ∑ j : Fin 128, (wLog j.val : ℝ) * ((inclCount ((j.val + 128 - i.val) % 128) : ℝ) / 2 ^ 98) ≤
      54.407603 :=
  scaled_sum_le (fun j => wLog j.val) (fun j => inclCount ((j.val + 128 - i.val) % 128))
    (wstar_le i)

/-- The 56 largest `π_k`: with the 56th largest count as threshold, `56 τ + Σ_k (count_k − τ)⁺`
is their sum, and `30 · 256` times it is at most `105,744.44 · 2^98`. -/
theorem top56_nat :
    30 * 256 * (56 * 77919807135636092105045571036 +
      ∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036)) * 100 ≤
      10574444 * 2 ^ 98 := by
  have h : 30 * 256 * (56 * 77919807135636092105045571036 +
      ∑ k : Fin 128, (inclTab.getD k.val 0 - 77919807135636092105045571036)) * 100 ≤
      10574444 * 2 ^ 98 := by decide +kernel
  have e : ∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) =
      ∑ k : Fin 128, (inclTab.getD k.val 0 - 77919807135636092105045571036) :=
    sum_congr rfl fun k _ => by rw [inclCount_tab k.val k.2]
  rw [e]
  exact h

/-- **The second moment of a top coefficient** (`completeness.md` Lemma 7.3, step 2). For squared
cell entries `x_k ∈ [0, 256]` of total at most `56 · 256`, thirty rows give
`30 · Σ_k π_k x_k ≤ 105,744.44`. -/
theorem top_energy_le (x : Fin 128 → ℝ) (h0 : ∀ k, 0 ≤ x k) (h1 : ∀ k, x k ≤ 256)
    (hs : ∑ k, x k ≤ 56 * 256) :
    30 * ∑ k : Fin 128, (inclCount k.val : ℝ) / 2 ^ 98 * x k ≤ 105744.44 := by
  have hk : ∀ k : Fin 128, (inclCount k.val : ℝ) * x k ≤
      (77919807135636092105045571036 : ℝ) * x k +
        ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) * 256 := by
    intro k
    have h2 : (inclCount k.val : ℝ) ≤ (77919807135636092105045571036 : ℝ) +
        ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) := by
      exact_mod_cast (le_add_tsub : inclCount k.val ≤ 77919807135636092105045571036 +
        (inclCount k.val - 77919807135636092105045571036))
    calc (inclCount k.val : ℝ) * x k
        ≤ ((77919807135636092105045571036 : ℝ) +
            ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ)) * x k :=
          mul_le_mul_of_nonneg_right h2 (h0 k)
      _ = (77919807135636092105045571036 : ℝ) * x k +
            ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) * x k := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (h1 k)
            (Nat.cast_nonneg (α := ℝ) (inclCount k.val - 77919807135636092105045571036))
          linarith
  have hsum : ∑ k : Fin 128, (inclCount k.val : ℝ) * x k ≤
      (77919807135636092105045571036 : ℝ) * (56 * 256) + 256 *
        ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ) := by
    calc ∑ k : Fin 128, (inclCount k.val : ℝ) * x k
        ≤ ∑ k : Fin 128, ((77919807135636092105045571036 : ℝ) * x k +
            ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) * 256) :=
          sum_le_sum fun k _ => hk k
      _ = (77919807135636092105045571036 : ℝ) * ∑ k, x k + 256 *
            ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ) := by
          rw [sum_add_distrib, ← mul_sum, ← sum_mul, Nat.cast_sum]
          ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hs
            (by positivity : (0 : ℝ) ≤ 77919807135636092105045571036)
          linarith
  have hR : (30 * 256 * (56 * 77919807135636092105045571036 +
      ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ)) * 100 : ℝ) ≤
      10574444 * 2 ^ 98 := by exact_mod_cast top56_nat
  have e : ∑ k : Fin 128, (inclCount k.val : ℝ) / 2 ^ 98 * x k =
      (∑ k : Fin 128, (inclCount k.val : ℝ) * x k) / 2 ^ 98 := by
    rw [sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [e, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  revert hsum hR
  generalize ∑ k : Fin 128, (inclCount k.val : ℝ) * x k = S
  generalize ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ) = E
  intro hsum hR
  norm_num at hR ⊢
  linarith

/-- The second moment of a mask coefficient is its inclusion probability. -/
theorem maskE_sq (k : Fin 128) :
    maskE (fun c => ((c k : ℤ) : ℝ) ^ 2) = (inclCount k.val : ℝ) / 2 ^ 98 := by
  rw [← suppE_mem]
  unfold maskE
  refine congrArg suppE (funext fun A => ?_)
  by_cases hk : k ∈ A
  · have h : ∀ e : Fin 128 → Bool, ((maskOf A e k : ℤ) : ℝ) ^ 2 = 1 := by
      intro e
      cases he : e k <;> simp [maskOf, hk, he]
    rw [sum_congr rfl fun e _ => h e]
    simp only [hk, ↓reduceIte, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (by positivity)
  · have h : ∀ e : Fin 128 → Bool, ((maskOf A e k : ℤ) : ℝ) ^ 2 = 0 := by
      intro e
      simp [maskOf, hk]
    rw [sum_congr rfl fun e _ => h e]
    simp [hk]

/-- Fair signs: distinct mask coefficients are uncorrelated. -/
theorem maskE_cross (k l : Fin 128) (hkl : k ≠ l) :
    maskE (fun c => ((c k : ℤ) : ℝ) * ((c l : ℤ) : ℝ)) = 0 := by
  have hflip : Function.Involutive fun e : Fin 128 → Bool => Function.update e k (!e k) := by
    intro e
    funext i
    by_cases hi : i = k
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  have hzero : ∀ A : Finset (Fin 128),
      ∑ e : Fin 128 → Bool, ((maskOf A e k : ℤ) : ℝ) * ((maskOf A e l : ℤ) : ℝ) = 0 := by
    intro A
    have h1 := hflip.bijective.sum_comp fun e : Fin 128 → Bool =>
      ((maskOf A e k : ℤ) : ℝ) * ((maskOf A e l : ℤ) : ℝ)
    have h2 : ∀ e : Fin 128 → Bool,
        ((maskOf A (Function.update e k (!e k)) k : ℤ) : ℝ) *
            ((maskOf A (Function.update e k (!e k)) l : ℤ) : ℝ) =
          -(((maskOf A e k : ℤ) : ℝ) * ((maskOf A e l : ℤ) : ℝ)) := by
      intro e
      have hl : maskOf A (Function.update e k (!e k)) l = maskOf A e l := by
        simp [maskOf, Function.update_of_ne hkl.symm]
      have hk : maskOf A (Function.update e k (!e k)) k = -maskOf A e k := by
        by_cases hA : k ∈ A
        · cases he : e k <;> simp [maskOf, hA, he]
        · simp [maskOf, hA]
      rw [hl, hk]
      push_cast
      ring
    rw [sum_congr rfl fun e _ => h2 e, sum_neg_distrib] at h1
    linarith
  unfold maskE suppE
  simp [hzero]

end Counts

end ColexLaw
