namespace AkitaOffset

namespace Enc

open TopRows

/-! ## One coordinate of the response: the two ceilings -/

/-- `pack (16, …, 16)` in units of 16. -/
def uZ (p : Fin 128) : ℤ := (uvec p : ℤ)

/-- Seven rows of committed cells are dominated by the vertex: for every convex `φ`, the sum of
`φ` over seven shell masks is at most its value at the cells `pack (±16, …, ±16)`. -/
def Dominated (y : Fin 7 → Fin 128 → ℤ) : Prop :=
  ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
    ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ ((∑ r, dot (M r) (y r) : ℤ)) ≤
      ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ ((16 * ∑ r, dot (M r) uZ : ℤ))

/-- What the proof reads of the inner set `I` (`orbit.md`, "Sampling law"): it lies in the
shell, it is symmetric, it has at least `12/25` of the shell, and its second-moment matrix is at
most `(31/128)·Id`. -/
structure Facts (I : Finset (Fin 128 → ℤ)) : Prop where
  sub : I ⊆ shell 128 31
  neg : ∀ c ∈ I, -c ∈ I
  mass : 12 * #(shell 128 31) ≤ 25 * #I
  second : ∀ x : Fin 128 → ℝ,
    ∑ c ∈ I, (∑ i, x i * (c i : ℝ)) ^ 2 ≤ #I * (31 / 128) * ∑ i, x i ^ 2

/-- The response coordinate: seven rows against `y` and the last row against `x7`. -/
def Zrow (y : Fin 7 → Fin 128 → ℤ) (x7 : Fin 128 → ℤ)
    (a : (Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) : ℤ :=
  ∑ r, dot (a.1 r) (y r) + dot a.2 x7

/-- The mask tuples in `I^7 × I` whose coordinate is at least `U`. -/
def upSet (I : Finset (Fin 128 → ℤ)) (y : Fin 7 → Fin 128 → ℤ) (x7 : Fin 128 → ℤ) (U : ℤ) :
    Finset ((Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) :=
  {a ∈ (Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I | U ≤ Zrow y x7 a}

theorem dot_neg_right {d : ℕ} (c x : Fin d → ℤ) : dot c (fun i => -x i) = -dot c x := by
  simp [dot]

theorem Zrow_neg (y : Fin 7 → Fin 128 → ℤ) (x7 : Fin 128 → ℤ)
    (a : (Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) :
    Zrow (fun r i => -y r i) (fun i => -x7 i) a = -Zrow y x7 a := by
  simp [Zrow, dot_neg_right, add_comm]

theorem abs_dot_le (c x : Fin 128 → ℤ) (hc : c ∈ shell 128 31) (hx : ∀ i, |x i| ≤ 2) :
    |dot c x| ≤ 62 := by
  have hs := mem_shell.1 hc
  have e : ∑ i, |c i| = ((hits c : ℕ) : ℤ) := by
    unfold hits
    push_cast
    rfl
  have hh := hits_eq c hs.1
  rw [hs.2] at hh
  unfold dot
  calc |∑ i, c i * x i| ≤ ∑ i, |c i * x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |c i| * 2 := sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
    _ = 62 := by
        rw [← sum_mul, e, hh]
        norm_num

section Tails

variable {I : Finset (Fin 128 → ℤ)} (hI : Facts I)

include hI

theorem last_sq (x7 : Fin 128 → ℤ) (hxs : ∑ i, x7 i ^ 2 ≤ 224) :
    ∑ c ∈ I, ((dot c x7 : ℤ) : ℝ) ^ 2 ≤ #I * (217 / 4) := by
  have h := hI.second (fun i => (x7 i : ℝ))
  have e : ∀ c : Fin 128 → ℤ, (∑ i, (x7 i : ℝ) * (c i : ℝ)) = ((dot c x7 : ℤ) : ℝ) := fun c => by
    unfold dot
    push_cast
    exact sum_congr rfl fun i _ => mul_comm _ _
  simp only [e] at h
  have hx : (∑ i, ((x7 i : ℤ) : ℝ) ^ 2) ≤ 224 := by exact_mod_cast hxs
  have h2 : (#I : ℝ) * (31 / 128) * ∑ i, ((x7 i : ℤ) : ℝ) ^ 2 ≤ #I * (31 / 128) * 224 :=
    mul_le_mul_of_nonneg_left hx (by positivity)
  linarith

/-- **The hinge ceiling for one tail** (`orbit.md`, "The encoding charge"). -/
theorem first_tail (y : Fin 7 → Fin 128 → ℤ) (hy : Dominated y) (x7 : Fin 128 → ℤ)
    (hx2 : ∀ i, |x7 i| ≤ 2) (hxs : ∑ i, x7 i ^ 2 ≤ 224) (U h : ℤ) :
    ((U - h : ℤ) : ℝ) * #(upSet I y x7 U) ≤
      #I * ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
        hinge (16 * ∑ r, dot (M r) uZ - h) := by
  set Φ : ℝ → ℝ := fun t => ∑ c ∈ I, max (t + ((dot c x7 - h : ℤ) : ℝ)) 0 with hΦ
  have hΦ0 : ∀ t, 0 ≤ Φ t := fun t => sum_nonneg fun c _ => le_max_right _ _
  have hΦc : ConvexOn ℝ Set.univ Φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    simp only [hΦ, smul_eq_mul, mul_sum]
    rw [← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    have e : a * s + b * t + ((dot c x7 - h : ℤ) : ℝ) =
        a * (s + ((dot c x7 - h : ℤ) : ℝ)) + b * (t + ((dot c x7 - h : ℤ) : ℝ)) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      ring
    rw [e]
    exact max_le
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have s1 : ((U - h : ℤ) : ℝ) * #(upSet I y x7 U) ≤
      ∑ a ∈ (Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I, max (((Zrow y x7 a - h : ℤ)) : ℝ) 0 := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun a ha => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => le_max_right _ _)
    have := (mem_filter.1 ha).2
    refine le_trans ?_ (le_max_left _ _)
    exact_mod_cast sub_le_sub_right this h
  have s2 : ∑ a ∈ (Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I,
      max (((Zrow y x7 a - h : ℤ)) : ℝ) 0 =
      ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => I, Φ ((∑ r, dot (M r) (y r) : ℤ)) := by
    rw [sum_product]
    refine sum_congr rfl fun M _ => sum_congr rfl fun c _ => ?_
    congr 1
    unfold Zrow
    push_cast
    ring
  have s3 : ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => I, Φ ((∑ r, dot (M r) (y r) : ℤ)) ≤
      ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, Φ ((∑ r, dot (M r) (y r) : ℤ)) :=
    sum_le_sum_of_subset_of_nonneg (Fintype.piFinset_subset _ _ fun _ => hI.sub)
      fun M _ _ => hΦ0 _
  have s4 := hy Φ hΦc
  have s5 : ∀ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
      Φ ((16 * ∑ r, dot (M r) uZ : ℤ)) ≤ #I * hinge (16 * ∑ r, dot (M r) uZ - h) := fun M _ => by
    have := hinge_sum I hI.neg x7 (fun c hc => abs_dot_le c x7 (hI.sub hc) hx2) (last_sq hI x7 hxs)
      (16 * ∑ r, dot (M r) uZ - h)
    refine le_trans (le_of_eq ?_) this
    refine sum_congr rfl fun c _ => ?_
    congr 1
    push_cast
    ring
  calc ((U - h : ℤ) : ℝ) * #(upSet I y x7 U)
      ≤ ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, Φ ((16 * ∑ r, dot (M r) uZ : ℤ)) :=
        s1.trans (s2.le.trans (s3.trans s4))
    _ ≤ ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
          #I * hinge (16 * ∑ r, dot (M r) uZ - h) := sum_le_sum s5
    _ = _ := by rw [mul_sum]

theorem last_mgf (x7 : Fin 128 → ℤ) (hx2 : ∀ i, |x7 i| ≤ 2) (hxs : ∑ i, x7 i ^ 2 ≤ 224) :
    ∑ c ∈ I, rr ^ dot c x7 ≤ #I * (1 + 217 / 4 * kap 62) := by
  have hsym : ∑ c ∈ I, rr ^ (-dot c x7) = ∑ c ∈ I, rr ^ dot c x7 := by
    refine sum_nbij' (fun c => -c) (fun c => -c) hI.neg hI.neg (by simp) (by simp) fun c _ => ?_
    have : dot (-c) x7 = -dot c x7 := by simp [dot]
    rw [this]
  have h1 : ∑ c ∈ I, (rr ^ dot c x7 + rr ^ (-dot c x7)) ≤
      ∑ c ∈ I, 2 * (1 + kap 62 * ((dot c x7 : ℤ) : ℝ) ^ 2) :=
    sum_le_sum fun c hc => chord_real 62 (by norm_num) chord62 _
      (by exact_mod_cast abs_dot_le c x7 (hI.sub hc) hx2)
  have h3 : ∑ c ∈ I, 2 * (1 + kap 62 * ((dot c x7 : ℤ) : ℝ) ^ 2) =
      2 * (#I + kap 62 * ∑ c ∈ I, ((dot c x7 : ℤ) : ℝ) ^ 2) := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_add_distrib, hsym, h3] at h1
  have h2 := mul_le_mul_of_nonneg_left (last_sq hI x7 hxs) (kap_nonneg 62)
  linarith

/-- **The Chernoff ceiling for one tail** (`fullrank/retries.md`, "A smaller encoding charge"). -/
theorem second_tail (y : Fin 7 → Fin 128 → ℤ) (hy32 : ∀ r i, |y r i| ≤ 32) (x7 : Fin 128 → ℤ)
    (hx2 : ∀ i, |x7 i| ≤ 2) (hxs : ∑ i, x7 i ^ 2 ≤ 224) (U : ℤ) :
    rr ^ U * #(upSet I y x7 U) ≤
      (#(shell 128 31) : ℝ) ^ 7 * #I * (1 + 217 / 4 * kap 62) *
        (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 := by
  have hk := kap_nonneg 32
  have s1 : rr ^ U * #(upSet I y x7 U) ≤
      ∑ a ∈ (Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I, rr ^ Zrow y x7 a := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun a ha => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => zpow_nonneg rr_pos.le _)
    exact zpow_le_zpow_right₀ one_le_rr (mem_filter.1 ha).2
  have s2 : ∑ a ∈ (Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I, rr ^ Zrow y x7 a =
      (∏ r, ∑ c ∈ I, rr ^ dot c (y r)) * ∑ c ∈ I, rr ^ dot c x7 := by
    rw [prod_univ_sum, sum_mul_sum, sum_product]
    refine sum_congr rfl fun M _ => sum_congr rfl fun c _ => ?_
    unfold Zrow
    rw [zpow_add₀ rr_pos.ne', zpow_sum' _ rr_pos.ne']
  have s3 : ∏ r, ∑ c ∈ I, rr ^ dot c (y r) ≤
      ∏ r : Fin 7, (#(shell 128 31) *
        (1 + kap 32 * (∑ i, ((y r i : ℤ) : ℝ) ^ 2) / 128) ^ 31) :=
    Finset.prod_le_prod₀ (fun r _ => sum_nonneg fun c _ => zpow_nonneg rr_pos.le _) fun r _ =>
      (sum_le_sum_of_subset_of_nonneg hI.sub fun c _ _ => zpow_nonneg rr_pos.le _).trans
        (shell_mgf (y r) (hy32 r))
  have ha : ∀ r : Fin 7, 0 ≤ 1 + kap 32 * (∑ i, ((y r i : ℤ) : ℝ) ^ 2) / 128 := fun r => by
    have : 0 ≤ ∑ i, ((y r i : ℤ) : ℝ) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    positivity
  have s4 : ∏ r : Fin 7, (#(shell 128 31) *
        (1 + kap 32 * (∑ i, ((y r i : ℤ) : ℝ) ^ 2) / 128) ^ 31) ≤
      (#(shell 128 31) : ℝ) ^ 7 *
        (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow]
    have h := prod_seven_le _ ha
    have h' : (∑ r : Fin 7, (1 + kap 32 * (∑ i, ((y r i : ℤ) : ℝ) ^ 2) / 128)) / 7 =
        1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2 := by
      rw [sum_add_distrib, ← sum_div, ← mul_sum]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      ring
    rw [h'] at h
    have h2 := pow_le_pow_left₀ (prod_nonneg fun r _ => ha r) h 31
    rw [show (217 : ℕ) = 7 * 31 by norm_num, pow_mul]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have s5 := last_mgf hI x7 hx2 hxs
  have hK : 0 ≤ (1 : ℝ) + 217 / 4 * kap 62 := by
    have := kap_nonneg 62
    positivity
  calc rr ^ U * #(upSet I y x7 U)
      ≤ (∏ r, ∑ c ∈ I, rr ^ dot c (y r)) * ∑ c ∈ I, rr ^ dot c x7 := s1.trans s2.le
    _ ≤ ((#(shell 128 31) : ℝ) ^ 7 *
          (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217) *
          (#I * (1 + 217 / 4 * kap 62)) :=
        mul_le_mul (s3.trans s4) s5 (sum_nonneg fun c _ => zpow_nonneg rr_pos.le _)
          (mul_nonneg (by positivity)
            (pow_nonneg (by
              have : 0 ≤ ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2 :=
                sum_nonneg fun r _ => sum_nonneg fun i _ => sq_nonneg _
              positivity) _))
    _ = _ := by
        generalize (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 = P
        ring

end Tails

end Enc

end AkitaOffset
