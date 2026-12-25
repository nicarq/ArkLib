/-! ### From the packed chain to the cylinder polynomial -/

/-- The coefficient of `z^m` has value degree at most `32 m`. -/
def Bd (G : ℕ[X][X]) : Prop := ∀ m, (G.coeff m).natDegree ≤ 32 * m

theorem Bd.mul {G H : ℕ[X][X]} (hG : Bd G) (hH : Bd H) : Bd (G * H) := by
  intro m
  rw [coeff_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
  have hp' := mem_antidiagonal.mp hp
  have h1 := hG p.1
  have h2 := hH p.2
  exact natDegree_mul_le.trans (by omega)

theorem Bd.one : Bd 1 := by
  intro m
  rw [coeff_one]
  split_ifs <;> simp

theorem natDegree_ksum_le (f : ℕ → ℕ[X]) (n d : ℕ) (h : ∀ i < n, (f i).natDegree ≤ d) :
    (ksum f n).natDegree ≤ d := by
  induction n with
  | zero => simp [ksum]
  | succ n ih =>
    rw [ksum]
    exact natDegree_add_le_of_degree_le (ih fun i hi => h i (by omega)) (h n (by omega))

theorem deg_term (c a b d : ℕ) (ha : a ≤ d) (hb : b ≤ d) :
    ((c : ℕ[X]) * (X ^ a + X ^ b)).natDegree ≤ d := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_natCast, zero_add]
  exact natDegree_add_le_of_degree_le ((natDegree_X_pow_le a).trans ha)
    ((natDegree_X_pow_le b).trans hb)

theorem deg_term4 (c a b e f d : ℕ) (ha : a ≤ d) (hb : b ≤ d) (he : e ≤ d) (hf : f ≤ d) :
    ((c : ℕ[X]) * (X ^ a + X ^ b + X ^ e + X ^ f)).natDegree ≤ d := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_natCast, zero_add]
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le ((natDegree_X_pow_le a).trans ha)
      ((natDegree_X_pow_le b).trans hb)) ((natDegree_X_pow_le e).trans he))
    ((natDegree_X_pow_le f).trans hf)

theorem deg_kS (cnt : ℕ → ℕ) : (kS cnt (X : ℕ[X])).natDegree ≤ 32 :=
  natDegree_ksum_le _ _ _ fun j hj => deg_term _ _ _ _ (by omega) (by omega)

theorem deg_kA (cnt : ℕ → ℕ) : (kA cnt (X : ℕ[X])).natDegree ≤ 32 :=
  natDegree_ksum_le _ _ _ fun j hj => natDegree_ksum_le _ _ _ fun i hi =>
    deg_term _ _ _ _ (by omega) (by omega)

theorem deg_kB (cnt : ℕ → ℕ) : (kB cnt (X : ℕ[X])).natDegree ≤ 32 :=
  natDegree_ksum_le _ _ _ fun j hj => natDegree_ksum_le _ _ _ fun i hi =>
    deg_term _ _ _ _ (by omega) (by omega)

theorem deg_kT (cnt : ℕ → ℕ) : (kT cnt (X : ℕ[X])).natDegree ≤ 64 :=
  natDegree_ksum_le _ _ _ fun j hj => natDegree_ksum_le _ _ _ fun i hi =>
    deg_term4 _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem deg_ite (p : Prop) [Decidable p] (q : ℕ[X]) (d : ℕ) (h : q.natDegree ≤ d) :
    (if p then 0 else q).natDegree ≤ d := by
  split_ifs <;> simp [h]

theorem deg_two_mul (q : ℕ[X]) (d : ℕ) (h : q.natDegree ≤ d) : (2 * q).natDegree ≤ d := by
  have h2 : (2 : ℕ[X]).natDegree = 0 := by simp
  have := natDegree_mul_le (p := (2 : ℕ[X])) (q := q)
  omega

theorem coeff_ufacY (cnt : ℕ → ℕ) (tot u s1 s2 m : ℕ) : (ufacY cnt tot u s1 s2).coeff m =
    if m = 0 then (fac cnt tot (X : ℕ[X]) u s1 s2).1
    else if m = 1 then (fac cnt tot (X : ℕ[X]) u s1 s2).2.1
    else if m = 2 then (fac cnt tot (X : ℕ[X]) u s1 s2).2.2 else 0 := by
  unfold ufacY
  rcases m with _ | _ | _ | m <;> simp [coeff_X, coeff_X_pow]

theorem deg_fac (cnt : ℕ → ℕ) (tot u s1 s2 : ℕ) :
    (fac cnt tot (X : ℕ[X]) u s1 s2).1.natDegree ≤ 0 ∧
      (fac cnt tot (X : ℕ[X]) u s1 s2).2.1.natDegree ≤ 32 ∧
      (fac cnt tot (X : ℕ[X]) u s1 s2).2.2.natDegree ≤ 64 := by
  unfold fac
  by_cases hu : u < 32
  · simp only [hu, ↓reduceIte]
    exact ⟨deg_ite _ _ _ (natDegree_natCast _).le, deg_ite _ _ _ (deg_kS _), by simp⟩
  · simp only [hu, ↓reduceIte]
    exact ⟨deg_ite _ _ _ (natDegree_natCast _).le, natDegree_add_le_of_degree_le
      (deg_ite _ _ _ (deg_two_mul _ _ (deg_kA _))) (deg_ite _ _ _ (deg_two_mul _ _ (deg_kB _))),
      deg_ite _ _ _ (deg_kT _)⟩

theorem bd_ufacY (cnt : ℕ → ℕ) (tot u s1 s2 : ℕ) : Bd (ufacY cnt tot u s1 s2) := by
  intro m
  obtain ⟨h1, h2, h3⟩ := deg_fac cnt tot u s1 s2
  rw [coeff_ufacY]
  split_ifs with a b c
  · omega
  · omega
  · omega
  · simp

theorem bd_cylY (cnt : ℕ → ℕ) (tot c k n : ℕ) : Bd (cylY cnt tot c k n) :=
  prod_induction _ Bd (fun _ _ => Bd.mul) Bd.one fun _ _ => bd_ufacY _ _ _ _ _

/-- Level 31 of the packed polynomial is the coefficient of `z^31`. -/
theorem coeff_pk (G : ℕ[X][X]) (hG : Bd G) (i : ℕ) (hi : i < L) :
    (pk G).coeff (L * 31 + i) = (G.coeff 31).coeff i := by
  unfold pk
  unfold L at hi ⊢
  have hmax := le_max_right G.natDegree 31
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left G.natDegree 31)), finsetSum_coeff,
    sum_eq_single 31]
  · rw [← pow_mul, coeff_mul_X_pow']
    simp
  · intro m _ hm
    rw [← pow_mul, coeff_mul_X_pow']
    split_ifs with h
    · refine coeff_eq_zero_of_natDegree_lt ?_
      have := hG m
      omega
    · rfl
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

theorem kS_one : kS cntU (1 : ℕ) = 32 := by decide +kernel
theorem kA_one : kA cntU (1 : ℕ) = 512 := by decide +kernel
theorem kB_one : kB cntU (1 : ℕ) = 512 := by decide +kernel
theorem kT_one : kT cntU (1 : ℕ) = 1024 := by decide +kernel

theorem mass_ufacY (u s1 s2 : ℕ) :
    (pk (ufacY cntU 16 u s1 s2)).eval 1 ≤ if u < 32 then 64 else 4096 := by
  have h := map_fac cntU 16 (X : ℕ[X]) (evalRingHom 1) u s1 s2
  simp only [coe_evalRingHom, eval_X] at h
  have e : (pk (ufacY cntU 16 u s1 s2)).eval 1 = (fac cntU 16 (1 : ℕ) u s1 s2).1 +
      (fac cntU 16 (1 : ℕ) u s1 s2).2.1 + (fac cntU 16 (1 : ℕ) u s1 s2).2.2 := by
    rw [h]
    simp [pk, ufacY]
  rw [e]
  unfold fac
  simp only [kS_one, kA_one, kB_one, kT_one, Nat.cast_id]
  split_ifs <;> simp

theorem mass_cylY (c k : ℕ) : (pk (cylY cntU 16 c k 80)).eval 1 ≤ 2 ^ 768 := by
  have h : (pk (cylY cntU 16 c k 80)).eval 1 ≤ ∏ u ∈ range 80, (if u < 32 then 64 else 4096 : ℕ) := by
    simp only [cylY, pk, eval_prod]
    exact prod_le_prod fun u _ => mass_ufacY u _ _
  exact h.trans (by decide +kernel)

theorem coeff_le_eval_one (q : ℕ[X]) (j : ℕ) : q.coeff j ≤ q.eval 1 := by
  by_cases hj : j ≤ q.natDegree
  · rw [← sum_coeff_eq_eval_one q (q.natDegree + 1) (Nat.lt_succ_self _)]
    exact single_le_sum (f := q.coeff) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Nat.zero_le _

/-- **The kernel's slice is the packed cylinder law.** -/
theorem slice_eq (c k : ℕ) :
    slice c k = pack (2 ^ W) (range L) (cylGF cntU 16 c k).coeff id := by
  have hdeg : (pk (cylY cntU 16 c k 80)).natDegree <
      max ((pk (cylY cntU 16 c k 80)).natDegree + 1) (L * NL) := by
    have := le_max_left ((pk (cylY cntU 16 c k 80)).natDegree + 1) (L * NL)
    omega
  have hbig : L * 31 + L ≤ max ((pk (cylY cntU 16 c k 80)).natDegree + 1) (L * NL) := by
    have := le_max_right ((pk (cylY cntU 16 c k 80)).natDegree + 1) (L * NL)
    unfold L NL at this ⊢
    omega
  have hmass : ∑ i ∈ range (max ((pk (cylY cntU 16 c k 80)).natDegree + 1) (L * NL)),
      (pk (cylY cntU 16 c k 80)).coeff i < 2 ^ W := by
    rw [sum_coeff_eq_eval_one _ _ hdeg]
    exact (mass_cylY c k).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold W; decide))
  unfold slice
  rw [chain_eq, eval_eq_pack _ (2 ^ W) _ hdeg,
    pack_window _ _ (L * NL) (L * 31) L hbig (by unfold L NL; omega) hmass]
  exact sum_congr rfl fun i hi => by
    dsimp only
    rw [coeff_pk _ (bd_cylY _ _ _ _ _) i (mem_range.mp hi)]
    rfl

/-- The rounded-up digit of the row law: `⌈rowGF_i / 2^678⌉`, so the scale is `2^60`. -/
noncomputable def rowDig (k i : ℕ) : ℕ := ((rowGF cntU 16 k).coeff i + (2 ^ RS - 1)) / 2 ^ RS

theorem rowGF_coeff_lt (k i : ℕ) (hi : i < L) : (rowGF cntU 16 k).coeff i < 2 ^ W := by
  have h : (rowGF cntU 16 k).coeff i ≤ ∑ _c ∈ range 8, 2 ^ 768 := by
    unfold rowGF
    rw [finsetSum_coeff]
    refine sum_le_sum fun c _ => ?_
    unfold cylGF
    rw [← coeff_pk _ (bd_cylY _ _ _ _ _) i hi]
    exact (coeff_le_eval_one _ _).trans (mass_cylY c k)
  refine h.trans_lt ?_
  unfold W
  decide +kernel

/-- **The kernel's row is the packed row law, rounded up.** -/
theorem rowR_eq (k : ℕ) : rowR k = pack (2 ^ W2) (range L) (rowDig k) id := by
  have h : ksum (fun c => slice c k) 8 = pack (2 ^ W) (range L) (rowGF cntU 16 k).coeff id := by
    rw [ksum_eq_sum]
    simp only [slice_eq, pack, rowGF, finsetSum_coeff]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [sum_mul]
  unfold rowR
  rw [h, repackUp_pack _ _ _ _ fun i hi => rowGF_coeff_lt k i hi]
  rfl

