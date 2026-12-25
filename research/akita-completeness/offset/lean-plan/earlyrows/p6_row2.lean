namespace EarlyRows

open AkitaOffset AkitaOffset.C1

/-! ### ρ_2: the chord row bound on the colex cylinders, the response offset and Chernoff's
bound (`carry/argument.md` lines 39 to 45, completeness.md Lemma 7.2) -/

section Packing

/-- The coefficient of logical digit `4 x.1 + x.2` in committed coordinate `p`. -/
def pc (x : Fin 32 × Fin 4) (p : Fin 128) : ℤ := packCoef x.1.val x.2.val p.val

/-- The logical digit `4 x.1 + x.2` of a cell. -/
def lg (l : Fin 128 → ℤ) (x : Fin 32 × Fin 4) : ℤ :=
  l ⟨4 * x.1.val + x.2.val, by have h1 := x.1.isLt; have h2 := x.2.isLt; omega⟩

theorem pack_eq (l : Fin 128 → ℤ) (p : Fin 128) : pack l p = ∑ x : Fin 32 × Fin 4, pc x p * lg l x := by
  unfold pack
  rw [Fintype.sum_prod_type]
  rfl

/-- The committed coordinates that read logical digit `4 t + j`, with their coefficients. -/
def cols (t j : ℕ) : List (ℕ × ℤ) :=
  if t < 16 then
    if j = 0 then [(t, 1)] else [(t + 16 * j, 1), (t + 128 - 16 * j, -1)]
  else
    if j = 0 then [(t + 48, 1)] else [(t + 48 + 16 * j, 1), (t + 48 - 16 * j, 1)]

theorem packCoef_cols (t j p : ℕ) :
    packCoef t j p = ((cols t j).map fun e => if p = e.1 then e.2 else 0).sum := by
  by_cases h1 : t < 16 <;> by_cases h2 : j = 0 <;>
    simp only [packCoef, cols, h1, h2, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
  split_ifs <;> norm_num

theorem sum_cols (L : List (ℕ × ℤ)) (hL : ∀ e ∈ L, e.1 < 128) (f : ℕ → ℤ) :
    ∑ p : Fin 128, (L.map fun e => if p.val = e.1 then e.2 else 0).sum * f p.val =
      (L.map fun e => e.2 * f e.1).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have he : e.1 < 128 := hL e List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    rw [ih fun e' he' => hL e' (List.mem_cons_of_mem _ he')]
    congr 1
    rw [sum_eq_single ⟨e.1, he⟩]
    · simp
    · intro p _ hp
      have : ¬ p.val = e.1 := fun h => hp (Fin.ext h)
      simp [this]
    · simp

/-- The sparse form of `PᵀP = diag(w)`, which the kernel checks. -/
theorem cols_gram : ∀ x y : Fin 32 × Fin 4,
    (∀ e ∈ cols x.1.val x.2.val, e.1 < 128) ∧
      ((cols x.1.val x.2.val).map fun e => e.2 * packCoef y.1.val y.2.val e.1).sum =
        if x = y then (if x.2.val = 0 then 1 else 2) else 0 := by
  decide +kernel

/-- `PᵀP = diag(w)` with `w = 1, 2, 2, 2` on each group of four logical digits. -/
theorem pc_gram (x y : Fin 32 × Fin 4) :
    ∑ p : Fin 128, pc x p * pc y p = if x = y then (if x.2.val = 0 then 1 else 2) else 0 := by
  obtain ⟨h1, h2⟩ := cols_gram x y
  rw [← h2, ← sum_cols _ h1]
  refine sum_congr rfl fun p _ => ?_
  unfold pc
  rw [packCoef_cols]

/-- Every committed coordinate reads at most two logical digits, with coefficients `±1`. -/
theorem pc_abs : ∀ p : Fin 128, ∑ x : Fin 32 × Fin 4, |pc x p| ≤ 2 := by decide +kernel

theorem pc_weight : ∑ x : Fin 32 × Fin 4, (if x.2.val = 0 then (1 : ℤ) else 2) = 224 := by
  decide +kernel

theorem pack_sq_le {l : Fin 128 → ℤ} (hl : ∀ j, -8 ≤ l j ∧ l j ≤ 7) (p : Fin 128) :
    pack l p ^ 2 ≤ 256 := by
  have habs : |pack l p| ≤ 16 := by
    rw [pack_eq]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ x ∈ (univ : Finset (Fin 32 × Fin 4)), |pc x p * lg l x| ≤ |pc x p| * 8 := by
      intro x _
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := hl ⟨4 * x.1.val + x.2.val, by have h1 := x.1.isLt; have h2 := x.2.isLt; omega⟩
      exact abs_le.mpr ⟨by unfold lg; omega, by unfold lg; omega⟩
    refine (sum_le_sum h1).trans ?_
    rw [← sum_mul]
    have := pc_abs p
    omega
  have h2 := abs_le.mp habs
  nlinarith

theorem pack_energy_le {l : Fin 128 → ℤ} (hl : ∀ j, -8 ≤ l j ∧ l j ≤ 7) :
    ∑ p, pack l p ^ 2 ≤ 14336 := by
  have h1 : ∑ p, pack l p ^ 2 =
      ∑ x : Fin 32 × Fin 4, (if x.2.val = 0 then (1 : ℤ) else 2) * lg l x ^ 2 := by
    calc ∑ p, pack l p ^ 2
        = ∑ p : Fin 128, ∑ x : Fin 32 × Fin 4, ∑ y : Fin 32 × Fin 4,
            pc x p * pc y p * (lg l x * lg l y) := by
          refine sum_congr rfl fun p _ => ?_
          rw [pack_eq, sq, sum_mul_sum]
          exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
      _ = ∑ x : Fin 32 × Fin 4, ∑ y : Fin 32 × Fin 4,
            (∑ p : Fin 128, pc x p * pc y p) * (lg l x * lg l y) := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun y _ => by rw [sum_mul]
      _ = _ := by
          refine sum_congr rfl fun x _ => ?_
          simp_rw [pc_gram, ite_mul, zero_mul]
          rw [sum_ite_eq]
          simp only [mem_univ, ↓reduceIte]
          rw [sq]
  rw [h1]
  have h2 : ∀ x ∈ (univ : Finset (Fin 32 × Fin 4)),
      (if x.2.val = 0 then (1 : ℤ) else 2) * lg l x ^ 2 ≤ (if x.2.val = 0 then (1 : ℤ) else 2) * 64 := by
    intro x _
    have := hl ⟨4 * x.1.val + x.2.val, by have h1 := x.1.isLt; have h2 := x.2.isLt; omega⟩
    have hsq : lg l x ^ 2 ≤ 64 := by unfold lg; nlinarith
    split_ifs <;> omega
  refine (sum_le_sum h2).trans ?_
  rw [← sum_mul, pc_weight]
  norm_num

end Packing

section Chord

/-- The chord of `x ↦ cosh (θ √x)` between `0` and `256`. -/
theorem cosh_chord (θ : ℝ) {v : ℝ} (hv : v ^ 2 ≤ 256) :
    Real.cosh (θ * v) ≤ 1 + v ^ 2 / 256 * (Real.cosh (16 * θ) - 1) := by
  set lam : ℝ := v ^ 2 / 256 with hlam
  have hl0 : 0 ≤ lam := by positivity
  have hl1 : lam ≤ 1 := by rw [hlam, div_le_one (by norm_num)]; exact hv
  have h1 := Real.hasSum_cosh (θ * v)
  have h2 := ((Real.hasSum_cosh (16 * θ)).mul_left lam).add
    ((Real.hasSum_cosh 0).mul_left (1 - lam))
  have hle := hasSum_le (fun n => ?_) h1 h2
  · rw [Real.cosh_zero] at hle
    linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h0 : (0 : ℝ) ^ (2 * n) = 0 := zero_pow (by omega)
      rw [h0, zero_div, mul_zero, add_zero, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have e : (θ * v) ^ (2 * n) = (16 * θ) ^ (2 * n) * lam ^ n := by
        rw [hlam, pow_mul, pow_mul, ← mul_pow]
        congr 1
        ring
      rw [e, mul_comm]
      refine mul_le_mul_of_nonneg_right (pow_le_of_le_one hl0 hl1 (by omega)) ?_
      rw [pow_mul]
      positivity

end Chord

section Cylinder

/-- The chord row bound on one cylinder (`carry/argument.md` lines 41 to 43): the signs are
integrated, Maclaurin's inequality averages over the free positions, and the chord bounds each
entry. -/
theorem cyl_le (θ : ℝ) (v : Fin 128 → ℝ) (hv : ∀ i, v i ^ 2 ≤ 256) (hV : ∑ i, v i ^ 2 ≤ 14336)
    {fix U : Finset (Fin 128)} (hd : Disjoint fix U) (k : ℕ) :
    ∑ B ∈ U.powersetCard k, ∏ i ∈ fix ∪ B, Real.cosh (θ * v i) ≤
      ((#U).choose k : ℝ) * Real.cosh (16 * θ) ^ #fix *
        (1 + min 1 (56 / (#U : ℝ)) * (Real.cosh (16 * θ) - 1)) ^ k := by
  set c := Real.cosh (16 * θ) with hc
  have hc1 : 1 ≤ c := Real.one_le_cosh _
  have hx0 : ∀ i, 0 ≤ Real.cosh (θ * v i) := fun i => (Real.cosh_pos _).le
  have hxc : ∀ i, Real.cosh (θ * v i) ≤ c := by
    intro i
    rw [hc, Real.cosh_le_cosh, abs_mul, abs_mul, mul_comm |(16 : ℝ)|]
    have h16 : |v i| ≤ 16 := abs_le_of_sq_le_sq (by norm_num; exact hv i) (by norm_num)
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
    exact mul_le_mul_of_nonneg_left h16 (abs_nonneg _)
  refine (TopRows.cyl_sum_le hx0 hd k).trans ?_
  have hfix : ∏ i ∈ fix, Real.cosh (θ * v i) ≤ c ^ #fix := by
    calc ∏ i ∈ fix, Real.cosh (θ * v i) ≤ ∏ _i ∈ fix, c :=
          Finset.prod_le_prod₀ (fun i _ => hx0 i) fun i _ => hxc i
      _ = c ^ #fix := prod_const _
  have hmean0 : 0 ≤ (∑ i ∈ U, Real.cosh (θ * v i)) / #U :=
    div_nonneg (sum_nonneg fun i _ => hx0 i) (Nat.cast_nonneg _)
  have hmean : (∑ i ∈ U, Real.cosh (θ * v i)) / #U ≤ 1 + min 1 (56 / (#U : ℝ)) * (c - 1) := by
    rcases Nat.eq_zero_or_pos #U with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, div_zero]
      rw [min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      norm_num
    · have hn : (0 : ℝ) < #U := by exact_mod_cast hpos
      set S : ℝ := ∑ i ∈ U, v i ^ 2 / 256 with hS
      have hS1 : S ≤ #U := by
        have : S ≤ ∑ _i ∈ U, (1 : ℝ) :=
          sum_le_sum fun i _ => by rw [div_le_one (by norm_num)]; exact hv i
        simpa using this
      have hS2 : S ≤ 56 := by
        rw [hS, ← sum_div, div_le_iff₀ (by norm_num)]
        refine le_trans ?_ (hV.trans (by norm_num))
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
      have hsum : ∑ i ∈ U, Real.cosh (θ * v i) ≤ #U + S * (c - 1) := by
        have : ∑ i ∈ U, Real.cosh (θ * v i) ≤ ∑ i ∈ U, (1 + v i ^ 2 / 256 * (c - 1)) :=
          sum_le_sum fun i _ => cosh_chord θ (hv i)
        refine this.trans (le_of_eq ?_)
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_mul]
      have hmin : S / #U ≤ min 1 (56 / (#U : ℝ)) :=
        le_min ((div_le_one hn).mpr hS1) (div_le_div_of_nonneg_right hS2 hn.le)
      calc (∑ i ∈ U, Real.cosh (θ * v i)) / #U ≤ (#U + S * (c - 1)) / #U :=
            div_le_div_of_nonneg_right hsum hn.le
        _ = 1 + S / #U * (c - 1) := by field_simp
        _ ≤ 1 + min 1 (56 / (#U : ℝ)) * (c - 1) := by
            have := mul_le_mul_of_nonneg_right hmin (by linarith : 0 ≤ c - 1)
            linarith
  calc (∏ i ∈ fix, Real.cosh (θ * v i)) *
        (((#U).choose k : ℝ) * ((∑ i ∈ U, Real.cosh (θ * v i)) / #U) ^ k)
      ≤ c ^ #fix * (((#U).choose k : ℝ) * (1 + min 1 (56 / (#U : ℝ)) * (c - 1)) ^ k) :=
        mul_le_mul hfix
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmean0 hmean k) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hmean0 k)) (by positivity)
    _ = _ := by ring

end Cylinder

section MaskRow

/-- The L2 row bound as a function of `c = cosh (16 θ)`: the mixture over the colex cylinders
of `c^(31-k) (1 + min(1, 56/n)(c - 1))^k`. -/
def rowM (c : ℝ) : ℝ :=
  (astarL.map fun m => (chooseN m.val (kkL m) : ℝ) * c ^ (31 - kkL m) *
    (1 + ((pfree m.val : ℚ) : ℝ) * (c - 1)) ^ kkL m).sum / 2 ^ 98

theorem rowM_cast (c : ℚ) : rowM (c : ℝ) = ((rowQ c : ℚ) : ℝ) := by
  unfold rowM rowQ
  rw [Rat.cast_div, Rat.cast_list_sum, List.map_map]
  refine congrArg₂ (· / ·) (congrArg List.sum (List.map_congr_left fun m _ => ?_)) (by norm_num)
  simp only [Function.comp_apply]
  push_cast
  rfl

theorem min_nonneg' (m : Fin 128) : (0 : ℝ) ≤ ((pfree m.val : ℚ) : ℝ) := by
  exact_mod_cast pfree_nonneg m.val

theorem min_le_pfree (a : ℕ) : min 1 (56 / (a : ℝ)) ≤ ((pfree a : ℚ) : ℝ) := by
  unfold pfree
  split_ifs
  · exact (min_le_left _ _).trans (by norm_num)
  · refine (min_le_right _ _).trans (le_of_eq ?_)
    push_cast
    rfl

theorem rowM_nonneg {c : ℝ} (h : 1 ≤ c) : 0 ≤ rowM c := by
  unfold rowM
  refine div_nonneg (List.sum_nonneg fun x hx => ?_) (by positivity)
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
  have h1 := min_nonneg' m
  have h2 : 0 ≤ c - 1 := by linarith
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
    (pow_nonneg (add_nonneg zero_le_one (mul_nonneg h1 h2)) _)

theorem rowM_mono {c c' : ℝ} (h1 : 1 ≤ c) (h : c ≤ c') : rowM c ≤ rowM c' := by
  unfold rowM
  refine div_le_div_of_nonneg_right (List.sum_le_sum fun m _ => ?_) (by positivity)
  have hp := min_nonneg' m
  have h2 : 0 ≤ c - 1 := by linarith
  have h3 : 1 + ((pfree m.val : ℚ) : ℝ) * (c - 1) ≤ 1 + ((pfree m.val : ℚ) : ℝ) * (c' - 1) := by
    have := mul_le_mul_of_nonneg_left (by linarith : c - 1 ≤ c' - 1) hp
    linarith
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h _) (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hp h2)) h3 _)
    (pow_nonneg (add_nonneg zero_le_one (mul_nonneg hp h2)) _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))

/-- `astarL` as a set. -/
def astar : Finset (Fin 128) := astarL.toFinset

theorem astar_card : #astar = 31 := by
  rw [astar, List.toFinset_card_of_nodup astarL_nodup, astarL_length]

theorem astar_kk (m : Fin 128) : #(astar.filter (· ≤ m)) = kkL m := by
  unfold kkL astar
  rw [← List.toFinset_card_of_nodup (astarL_nodup.filter _)]
  congr 1
  ext x
  simp

theorem sum_astar {M : Type*} [AddCommMonoid M] (F : Fin 128 → M) :
    ∑ m ∈ astar, F m = (astarL.map F).sum :=
  List.sum_toFinset F astarL_nodup

/-- The first `2^98` colex ranks are the supports below `astar`. -/
theorem astar_below : #(below 31 astar) = 2 ^ 98 := by
  rw [card_below astar_card, sum_astar, ← astarL_count]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  rw [chooseN_eq, astar_kk]

/-- **The L2 row bound** (`carry/argument.md` line 39 to 45; cited in completeness.md Lemma 7.2):
one mask of the colex law of the first `2^98` ranks with fair signs, against a packed cell with
entries of square at most 256 and energy at most 14336. -/
theorem mask31_row (N : ℕ) (hN : N = 2 ^ 98 * 2 ^ 31) (t : Fin 128 → ℝ) (ht : ∀ i, t i ^ 2 ≤ 256)
    (hT : ∑ i, t i ^ 2 ≤ 14336) (θ : ℝ) :
    uE (Fin N) (fun c => Real.exp (θ * ∑ i, ((mask31 c.val i : ℤ) : ℝ) * t i)) ≤
      rowM (Real.cosh (16 * θ)) := by
  have hE := uE_cand_eq N 98 31 hN
    (fun c : Fin N => Real.exp (θ * ∑ i, ((mask31 c.val i : ℤ) : ℝ) * t i))
    (fun ρ σ => Real.exp (∑ i, ((signedMask (colexSet 128 31 ρ) σ i : ℤ) : ℝ) * (θ * t i)))
    (fun c => by
      rw [mul_sum]
      refine congrArg Real.exp (sum_congr rfl fun i _ => ?_)
      rw [mask31]
      ring)
  rw [hE]
  have h2 : ∀ ρ ∈ range (2 ^ 98),
      (∑ σ ∈ range (2 ^ 31),
        Real.exp (∑ i, ((signedMask (colexSet 128 31 ρ) σ i : ℤ) : ℝ) * (θ * t i))) / 2 ^ 31 =
      ∏ i ∈ colexSet 128 31 ρ, Real.cosh (θ * t i) :=
    fun ρ _ => sign_avg _ 31 (card_colexSet_le _ _ _) _
  rw [sum_congr rfl h2, ← astar_below,
    sum_colexSet astar_card fun A : Finset (Fin 128) => ∏ i ∈ A, Real.cosh (θ * t i),
    sum_below astar_card, sum_astar]
  unfold rowM
  refine div_le_div_of_nonneg_right (List.sum_le_sum fun m _ => ?_) (by positivity)
  have hdis : Disjoint (astar.filter (m < ·)) (freeOf m) := by
    rw [disjoint_left]
    intro x hx hx'
    have h3 : m < x := (mem_filter.mp hx).2
    have h4 : x.val < m.val := (mem_filter.mp hx').2
    exact lt_asymm h3 h4
  have h := cyl_le θ t ht hT hdis #(astar.filter (· ≤ m))
  have hfix : #(astar.filter (m < ·)) = 31 - kkL m := by
    have := card_fix_add astar_card m
    rw [astar_kk] at this
    omega
  rw [card_freeOf, astar_kk, hfix] at h
  rw [chooseN_eq]
  have hc1 : 0 ≤ Real.cosh (16 * θ) - 1 := by linarith [Real.one_le_cosh (16 * θ)]
  have hmin : (0 : ℝ) ≤ min 1 (56 / (m.val : ℝ)) :=
    le_min zero_le_one (div_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hstep : 1 + min 1 (56 / (m.val : ℝ)) * (Real.cosh (16 * θ) - 1) ≤
      1 + ((pfree m.val : ℚ) : ℝ) * (Real.cosh (16 * θ) - 1) := by
    have := mul_le_mul_of_nonneg_right (min_le_pfree m.val) hc1
    linarith
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hmin hc1)) hstep _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.cosh_pos _).le _)))

end MaskRow

section Fold2

theorem cells2_range (s : S2) (n : ℕ) (j : Fin 128) : -8 ≤ cells2 s n j ∧ cells2 s n j ≤ 7 := by
  unfold cells2
  split_ifs with h
  · have := (s ⟨n / 1024, Nat.div_lt_of_lt_mul (Nat.mul_comm 30 1024 ▸ h)⟩
      ⟨n % 1024, Nat.mod_lt _ (by norm_num)⟩ j).isLt
    omega
  · norm_num

/-- The packed cell that block `r` contributes to position `p`, as the mask sees it at
coefficient `k`. -/
def t2 (s : S2) (p : Fin 1024) (k : Fin 128) (r : Fin 30) (i : Fin 128) : ℝ :=
  ((tw (pack (cells2 s (r.val * 1024 + p.val))) k i : ℤ) : ℝ)

/-- The contribution of block `r` to coordinate `(p, k)` of the L2 response. -/
def X2 (s : S2) (p : Fin 1024) (k : Fin 128) (r : Fin 30) (c : Fin (2 ^ 129)) : ℝ :=
  ∑ i, ((mask31 c.val i : ℤ) : ℝ) * t2 s p k r i

/-- Coordinate `(p, k)` of the L2 response `z_2` as a function of the masks. -/
def zm (s : S2) (p : Fin 1024) (k : Fin 128) (m : Fin 30 → Fin (2 ^ 129)) : ℝ :=
  ((foldZ (fun r => mask31 (m r).val) (cells2 s) p k : ℤ) : ℝ)

theorem zm_eq (s : S2) (m : Fin 30 → Fin (2 ^ 129)) (p : Fin 1024) (k : Fin 128) :
    zm s p k m = ∑ r, X2 s p k r (m r) := by
  unfold zm foldZ X2 t2
  push_cast
  refine sum_congr rfl fun r _ => ?_
  rw [negMul_eq]
  push_cast
  rfl

theorem X2_mgf (s : S2) (p : Fin 1024) (k : Fin 128) (r : Fin 30) (θ : ℝ) :
    uE (Fin (2 ^ 129)) (fun c => Real.exp (θ * X2 s p k r c)) ≤ rowM (Real.cosh (16 * θ)) := by
  refine mask31_row (2 ^ 129) (by norm_num) (t2 s p k r) (fun i => ?_) ?_ θ
  · unfold t2
    exact_mod_cast tw_sq_le _ k i (pack_sq_le (cells2_range s _))
  · unfold t2
    rw [sum_tw _ k (fun x => (x : ℝ) ^ 2) fun x => by push_cast; ring]
    exact_mod_cast pack_energy_le (cells2_range s (r.val * 1024 + p.val))

theorem zm_mgf (s : S2) (p : Fin 1024) (k : Fin 128) (θ : ℝ) :
    uE (Fin 30 → Fin (2 ^ 129)) (fun m => Real.exp (θ * zm s p k m)) ≤
      rowM (Real.cosh (16 * θ)) ^ 30 := by
  have h1 : (fun m : Fin 30 → Fin (2 ^ 129) => Real.exp (θ * zm s p k m)) =
      fun m => ∏ r, Real.exp (θ * X2 s p k r (m r)) := by
    funext m
    rw [zm_eq, mul_sum, Real.exp_sum]
  rw [h1, uE_pi fun r c => Real.exp (θ * X2 s p k r c)]
  refine (Finset.prod_le_prod₀ (fun r _ => uE_nonneg fun c => (Real.exp_pos _).le)
    fun r _ => X2_mgf s p k r θ).trans (le_of_eq ?_)
  rw [prod_const, card_univ, Fintype.card_fin]

theorem off_mean (p : Fin 1024) (k : Fin 128) (g : ℕ → ℝ) :
    uE (Fin 1024 → Fin 128 → Fin 256) (fun o => g (o p k).val) = (∑ x ∈ range 256, g x) / 256 := by
  rw [uE_eval p fun row : Fin 128 → Fin 256 => g (row k).val,
    uE_eval k fun u : Fin 256 => g u.val, uE_fin 256 g]
  norm_num

/-- The mean over one L2 attempt of a function of the response coordinate `(p, k)` times a
function of its offset byte factors: the masks and the offset are independent. -/
theorem coord_mean (s : S2) (p : Fin 1024) (k : Fin 128) (θ : ℝ) (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    uE (At 2) (fun a => Real.exp (θ * zm s p k a.1) * g (a.2 p k).val) ≤
      rowM (Real.cosh (16 * θ)) ^ 30 * ((∑ x ∈ range 256, g x) / 256) := by
  have hprod := uE_prod (α := Fin 30 → Fin (2 ^ 129)) (β := Fin 1024 → Fin 128 → Fin 256)
    (fun m => Real.exp (θ * zm s p k m)) (fun o => g (o p k).val)
  refine (le_of_eq hprod).trans ?_
  rw [off_mean]
  exact mul_le_mul_of_nonneg_right (zm_mgf s p k θ)
    (div_nonneg (sum_nonneg fun x _ => hg x) (by norm_num))

/-- `(1/256) Σ_{j<256} exp (-θ (n0 + j))`: the offset average times the Chernoff threshold
factor. -/
def tailR (θ : ℝ) (n0 : ℕ) : ℝ := (∑ j ∈ range 256, Real.exp (-(θ * ((n0 + j : ℕ) : ℝ)))) / 256

theorem y2_cast (s : S2) (a : At 2) (p : Fin 1024) (k : Fin 128) :
    ((y2 s a p k : ℤ) : ℝ) = zm s p k a.1 + ((a.2 p k).val : ℝ) - 136 := by
  unfold y2 zm
  push_cast
  ring

/-- The offset factor of the upper tail at offset byte `x`. -/
def gU (θ : ℝ) (x : ℕ) : ℝ := Real.exp (-(θ * ((1793 + (256 - 1 - x) : ℕ) : ℝ)))

/-- The offset factor of the lower tail at offset byte `x`. -/
def gD (θ : ℝ) (x : ℕ) : ℝ := Real.exp (-(θ * ((2049 + x : ℕ) : ℝ)))

/-- The upper tail of one coordinate of `y_2`. -/
theorem coord_upper (s : S2) (p : Fin 1024) (k : Fin 128) {θ : ℝ} (hθ : 0 ≤ θ) :
    uPr (At 2) (fun a => 1912 ≤ y2 s a p k) ≤ rowM (Real.cosh (16 * θ)) ^ 30 * tailR θ 1793 := by
  have hmk : ∀ a : At 2, 1912 ≤ y2 s a p k →
      1 ≤ Real.exp (θ * zm s p k a.1) * gU θ (a.2 p k).val := by
    intro a ha
    have hy : (1912 : ℝ) ≤ ((y2 s a p k : ℤ) : ℝ) := by exact_mod_cast ha
    rw [y2_cast] at hy
    have hlt := (a.2 p k).isLt
    have hsub : ((1793 + (256 - 1 - (a.2 p k).val) : ℕ) : ℝ) = 2048 - ((a.2 p k).val : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast
      ring
    unfold gU
    rw [hsub, ← Real.exp_add]
    apply Real.one_le_exp
    nlinarith
  have h1 := uPr_le_uE (α := At 2) (A := fun a => 1912 ≤ y2 s a p k)
    (f := fun a => Real.exp (θ * zm s p k a.1) * gU θ (a.2 p k).val)
    (fun a => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hmk
  have h2 := coord_mean s p k θ (gU θ) fun x => (Real.exp_pos _).le
  have h3 : (∑ x ∈ range 256, gU θ x) / 256 = tailR θ 1793 :=
    congrArg (· / (256 : ℝ))
      (sum_range_reflect (fun j => Real.exp (-(θ * ((1793 + j : ℕ) : ℝ)))) 256)
  rw [h3] at h2
  exact h1.trans h2

/-- The lower tail of one coordinate of `y_2`. -/
theorem coord_lower (s : S2) (p : Fin 1024) (k : Fin 128) {θ : ℝ} (hθ : 0 ≤ θ) :
    uPr (At 2) (fun a => y2 s a p k ≤ -2185) ≤ rowM (Real.cosh (16 * θ)) ^ 30 * tailR θ 2049 := by
  have hmk : ∀ a : At 2, y2 s a p k ≤ -2185 →
      1 ≤ Real.exp (-θ * zm s p k a.1) * gD θ (a.2 p k).val := by
    intro a ha
    have hy : ((y2 s a p k : ℤ) : ℝ) ≤ -2185 := by exact_mod_cast ha
    rw [y2_cast] at hy
    unfold gD
    rw [← Real.exp_add]
    apply Real.one_le_exp
    push_cast
    nlinarith
  have h1 := uPr_le_uE (α := At 2) (A := fun a => y2 s a p k ≤ -2185)
    (f := fun a => Real.exp (-θ * zm s p k a.1) * gD θ (a.2 p k).val)
    (fun a => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hmk
  have h2 := coord_mean s p k (-θ) (gD θ) fun x => (Real.exp_pos _).le
  rw [mul_neg, Real.cosh_neg] at h2
  exact h1.trans h2

/-- **ρ_2 before the numerics**, for any Chernoff parameters. -/
theorem row2_exp (s : S2) {θu θd : ℝ} (hu : 0 ≤ θu) (hd : 0 ≤ θd) :
    uPr (At 2) (fun a => ¬ ok2 s a) ≤
      131072 * (rowM (Real.cosh (16 * θu)) ^ 30 * tailR θu 1793 +
        rowM (Real.cosh (16 * θd)) ^ 30 * tailR θd 2049) := by
  have hcov : ∀ a : At 2, ¬ ok2 s a → ∃ pk : Fin 1024 × Fin 128,
      1912 ≤ y2 s a pk.1 pk.2 ∨ y2 s a pk.1 pk.2 ≤ -2185 := by
    intro a ha
    simp only [ok2, InRange, not_forall] at ha
    obtain ⟨p, k, h⟩ := ha
    refine ⟨(p, k), ?_⟩
    show 1912 ≤ y2 s a p k ∨ y2 s a p k ≤ -2185
    by_cases h1 : -2184 ≤ y2 s a p k
    · left
      have h2 : ¬ y2 s a p k ≤ 1911 := fun h' => h ⟨h1, h'⟩
      omega
    · right
      omega
  refine (uPr_mono hcov).trans ((uPr_exists_le _).trans ?_)
  have hterm : ∀ pk : Fin 1024 × Fin 128,
      uPr (At 2) (fun a => 1912 ≤ y2 s a pk.1 pk.2 ∨ y2 s a pk.1 pk.2 ≤ -2185) ≤
        rowM (Real.cosh (16 * θu)) ^ 30 * tailR θu 1793 +
          rowM (Real.cosh (16 * θd)) ^ 30 * tailR θd 2049 := fun pk =>
    (uPr_or_le _ _).trans (add_le_add (coord_upper s pk.1 pk.2 hu) (coord_lower s pk.1 pk.2 hd))
  refine (sum_le_sum fun pk _ => hterm pk).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  have hcard : ((1024 * 128 : ℕ) : ℝ) = 131072 := by norm_num
  rw [hcard]

theorem tailR_nonneg (θ : ℝ) (n0 : ℕ) : 0 ≤ tailR θ n0 :=
  div_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) (by norm_num)

theorem tailR_le {θ : ℚ} (n0 : ℕ) (hθ : 0 < θ) (h64 : 256 * θ ≤ 64) (hX : 1 < expLo θ) :
    tailR (θ : ℝ) n0 ≤ ((tailQ θ n0 : ℚ) : ℝ) := by
  have hθ' : (0 : ℝ) < θ := by exact_mod_cast hθ
  set x := Real.exp (-(θ : ℝ)) with hx
  have hx1 : x < 1 := by
    rw [hx, Real.exp_lt_one_iff]
    linarith
  have hsum : ∑ j ∈ range 256, Real.exp (-((θ : ℝ) * ((n0 + j : ℕ) : ℝ))) =
      Real.exp (-((θ * n0 : ℚ) : ℝ)) * ((1 - x ^ 256) / (1 - x)) := by
    have h1 : ∀ j ∈ range 256, Real.exp (-((θ : ℝ) * ((n0 + j : ℕ) : ℝ))) =
        Real.exp (-((θ * n0 : ℚ) : ℝ)) * x ^ j := by
      intro j _
      rw [hx, ← Real.exp_nat_mul, ← Real.exp_add]
      refine congrArg Real.exp ?_
      push_cast
      ring
    rw [sum_congr rfl h1, ← mul_sum, geom_sum_eq hx1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hA := exp_neg_le (x := θ * n0) (mul_nonneg hθ.le (Nat.cast_nonneg _))
  have hL := le_exp_neg (x := 256 * θ) (by positivity) h64
  have hXq := exp_neg_le (x := θ) hθ.le
  have hx256 : x ^ 256 = Real.exp (-((256 * θ : ℚ) : ℝ)) := by
    rw [hx, ← Real.exp_nat_mul]
    refine congrArg Real.exp ?_
    push_cast
    ring
  have hXlt : ((1 / expLo θ : ℚ) : ℝ) < 1 := by
    have h1 : (1 : ℝ) < (expLo θ : ℝ) := by exact_mod_cast hX
    push_cast
    rw [div_lt_one (by linarith)]
    exact h1
  rw [← hx256] at hL
  rw [← hx] at hXq
  have hcast : ((tailQ θ n0 : ℚ) : ℝ) = ((1 / expLo (θ * n0) : ℚ) : ℝ) *
      ((1 - ((1 / expHi (256 * θ) : ℚ) : ℝ)) / (1 - ((1 / expLo θ : ℚ) : ℝ))) / 256 := by
    unfold tailQ
    push_cast
    ring
  have hx256le : x ^ 256 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hx1.le
  unfold tailR
  rw [hsum, hcast]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine mul_le_mul hA ?_ ?_ ((Real.exp_pos _).le.trans hA)
  · exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  · exact div_nonneg (by linarith) (by linarith)

theorem rowM_le {θ : ℚ} (h0 : 0 ≤ θ) (h1 : 16 * θ ≤ 64) :
    rowM (Real.cosh (16 * (θ : ℝ))) ≤ ((rowQ (coshU (16 * θ)) : ℚ) : ℝ) := by
  have h := cosh_le_coshU (x := 16 * θ) (by positivity) h1
  push_cast at h
  rw [← rowM_cast]
  exact rowM_mono (Real.one_le_cosh _) h

/-- **Row ρ_2** (completeness.md Lemma 7.2). -/
theorem row2 : Row2 0.008561429385 := by
  intro s
  obtain ⟨hXu, hXd, hc⟩ := cert2
  refine (row2_exp s (θu := ((7 / 400 : ℚ) : ℝ)) (θd := ((39 / 2000 : ℚ) : ℝ))
    (by norm_num) (by norm_num)).trans ?_
  have hru := rowM_le (θ := 7 / 400) (by norm_num) (by norm_num)
  have hrd := rowM_le (θ := 39 / 2000) (by norm_num) (by norm_num)
  have htu := tailR_le (θ := 7 / 400) 1793 (by norm_num) (by norm_num) hXu
  have htd := tailR_le (θ := 39 / 2000) 2049 (by norm_num) (by norm_num) hXd
  have h0u := rowM_nonneg (Real.one_le_cosh (16 * ((7 / 400 : ℚ) : ℝ)))
  have h0d := rowM_nonneg (Real.one_le_cosh (16 * ((39 / 2000 : ℚ) : ℝ)))
  have e1 := mul_le_mul (pow_le_pow_left₀ h0u hru 30) htu (tailR_nonneg _ _)
    (pow_nonneg (h0u.trans hru) 30)
  have e2 := mul_le_mul (pow_le_pow_left₀ h0d hrd 30) htd (tailR_nonneg _ _)
    (pow_nonneg (h0d.trans hrd) 30)
  have hcR : ((131072 * (rowQ (coshU (16 * (7 / 400))) ^ 30 * tailQ (7 / 400) 1793 +
      rowQ (coshU (16 * (39 / 2000))) ^ 30 * tailQ (39 / 2000) 2049) : ℚ) : ℝ) ≤
      ((1712285877 / (2 * 10 ^ 11) : ℚ) : ℝ) := by exact_mod_cast hc
  push_cast at hcR
  norm_num at hcR ⊢
  linarith

end Fold2

end EarlyRows
