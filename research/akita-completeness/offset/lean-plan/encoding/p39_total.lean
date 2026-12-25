namespace AkitaOffset

namespace Enc

/-! ## All coordinates of one attempt -/

/-- `ε(E)` of `orbit.md`, "Encoding charge", with the constants rounded up at `10^-30`. -/
noncomputable def eps (E : ℝ) : ℝ := min (256 * Hc) (256 * Cc + (Hc - Cc) * E / 361267)

theorem Cc_le_Hc : Cc ≤ Hc := (chord_min 0 le_rfl).2

/-- **Monotonicity in the energy threshold.** -/
theorem eps_mono {E E' : ℝ} (h : E ≤ E') : eps E ≤ eps E' := by
  have hD : 0 ≤ Hc - Cc := sub_nonneg.2 Cc_le_Hc
  refine min_le_min le_rfl ?_
  have := mul_le_mul_of_nonneg_left h hD
  have h2 : (Hc - Cc) * E / 361267 ≤ (Hc - Cc) * E' / 361267 :=
    div_le_div_of_nonneg_right this (by norm_num)
  linarith

/-- **The number of `budget.encoding_bound`**: `ε(E*_4) ≤ 0.000157056` at
`E*_4 = 24,558,997.5`. -/
theorem eps_star : eps (49117995 / 2) ≤ 0.000157056 := by
  refine (min_le_right _ _).trans ?_
  unfold Hc Cc
  norm_num

theorem eps_le_cap (E : ℝ) : eps E ≤ 0.000591441 := by
  refine (min_le_left _ _).trans ?_
  unfold Hc
  norm_num

theorem dominated_neg {y : Fin 7 → Fin 128 → ℤ} (hy : Dominated y) :
    Dominated fun r i => -y r i := by
  intro φ hφ
  have h := sum_rows_congr 31 y (fun r i => -y r i) (fun _ => 1) (fun r p => by simp)
    (fun v => φ ((∑ r, v r : ℤ)))
  exact (le_of_eq h).trans (hy φ hφ)

/-- One coordinate: the chord of the two ceilings, and the first ceiling. -/
theorem coord_chord {I : Finset (Fin 128 → ℤ)} (hI : Facts I) (y : Fin 7 → Fin 128 → ℤ)
    (hy : Dominated y) (hy32 : ∀ r i, |y r i| ≤ 32) (x7 : Fin 128 → ℤ) (hx2 : ∀ i, |x7 i| ≤ 2)
    (hxs : ∑ i, x7 i ^ 2 ≤ 224) :
    (#(badSet I y x7) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 *
        ((Cc + (Hc - Cc) * (∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) / 361267) / 128) ∧
      (#(badSet I y x7) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 * (Hc / 128) := by
  have he0 : 0 ≤ ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2 :=
    sum_nonneg fun r _ => sum_nonneg fun i _ => sq_nonneg _
  have h1 := coord_first hI y hy (dominated_neg hy) x7 hx2 hxs
  have h2 := coord_second hI y hy32 x7 hx2 hxs
  have h3 := (chord_min _ he0).1
  refine ⟨?_, h1⟩
  have hK : (0 : ℝ) ≤ (#I : ℝ) ^ 8 * 64 := by positivity
  generalize (1 + Mc * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 = P at h2 h3
  rcases le_total Hc (Cc * P) with h | h
  · rw [min_eq_left h] at h3
    exact h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by norm_num)) hK)
  · rw [min_eq_right h] at h3
    exact h2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by norm_num)) hK)

/-- A test of one of the offsets: the count over all offsets and the count over that offset. -/
theorem card_slice {ι S : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq S] (T : Finset S)
    (c : ι) (Q : S → Fin 64 → Prop) [∀ s v, Decidable (Q s v)] :
    #{a ∈ T ×ˢ (univ : Finset (ι → Fin 64)) | Q a.1 (a.2 c)} * 64 =
      #{b ∈ T ×ˢ (univ : Finset (Fin 64)) | Q b.1 b.2} * 64 ^ Fintype.card ι := by
  have h : #({a ∈ T ×ˢ (univ : Finset (ι → Fin 64)) | Q a.1 (a.2 c)} ×ˢ
        (univ : Finset (Fin 64))) =
      #({b ∈ T ×ˢ (univ : Finset (Fin 64)) | Q b.1 b.2} ×ˢ (univ : Finset (ι → Fin 64))) := by
    refine card_nbij' (fun a => ((a.1.1, a.1.2 c), Function.update a.1.2 c a.2))
      (fun b => ((b.1.1, Function.update b.2 c b.1.2), b.2 c)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_coe, mem_product, mem_filter, mem_univ, and_true] at ha ⊢
      exact ha
    · intro b hb
      simp only [mem_coe, mem_product, mem_filter, mem_univ, and_true, Function.update_self] at hb ⊢
      exact hb
    · intro a _
      simp
    · intro b _
      simp
  rw [card_product, card_product, card_univ, card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin] at h
  exact h

/-- The mask tuples in `I^7 × I` and offsets of all coordinates for which some tested coordinate
leaves `[−2080, 2015]`. -/
def badAll {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset (Fin 128 → ℤ))
    (y : ι → Fin 7 → Fin 128 → ℤ) (x7 : ι → Fin 128 → ℤ) :
    Finset (((Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) × (ι → Fin 64)) :=
  {a ∈ ((Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I) ×ˢ (univ : Finset (ι → Fin 64)) |
    ∃ c, ¬ (-2080 ≤ Zrow (y c) (x7 c) a.1 + (((a.2 c).val : ℤ) - 32) ∧
      Zrow (y c) (x7 c) a.1 + (((a.2 c).val : ℤ) - 32) ≤ 2015)}

theorem mem_badAll_of {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Finset (Fin 128 → ℤ)}
    {y : ι → Fin 7 → Fin 128 → ℤ} {x7 : ι → Fin 128 → ℤ}
    {a : ((Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) × (ι → Fin 64)} (h1 : ∀ r, a.1.1 r ∈ I)
    (h2 : a.1.2 ∈ I) (c : ι) {z : ℤ} (hz : z = Zrow (y c) (x7 c) a.1)
    (hb : ¬ (-2080 ≤ z + (((a.2 c).val : ℤ) - 32) ∧ z + (((a.2 c).val : ℤ) - 32) ≤ 2015)) :
    a ∈ badAll I y x7 := by
  subst hz
  unfold badAll
  rw [mem_filter, mem_product, mem_product, Fintype.mem_piFinset]
  exact ⟨⟨⟨h1, h2⟩, mem_univ _⟩, c, hb⟩

theorem badAll_le {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset (Fin 128 → ℤ))
    (y : ι → Fin 7 → Fin 128 → ℤ) (x7 : ι → Fin 128 → ℤ) :
    #(badAll I y x7) * 64 ≤ 64 ^ Fintype.card ι * ∑ c, #(badSet I (y c) (x7 c)) := by
  have hsub : badAll I y x7 ⊆ (univ : Finset ι).biUnion fun c =>
      {a ∈ ((Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I) ×ˢ (univ : Finset (ι → Fin 64)) |
        ¬ (-2080 ≤ Zrow (y c) (x7 c) a.1 + (((a.2 c).val : ℤ) - 32) ∧
          Zrow (y c) (x7 c) a.1 + (((a.2 c).val : ℤ) - 32) ≤ 2015)} := by
    intro a ha
    unfold badAll at ha
    rw [mem_filter] at ha
    obtain ⟨c, hc⟩ := ha.2
    exact mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨ha.1, hc⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 := Nat.mul_le_mul_right 64 h1
  rw [sum_mul] at h2
  refine h2.trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_comm (64 ^ Fintype.card ι)]
  exact card_slice ((Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I) c
    (fun s v => ¬ (-2080 ≤ Zrow (y c) (x7 c) s + ((v.val : ℤ) - 32) ∧
      Zrow (y c) (x7 c) s + ((v.val : ℤ) - 32) ≤ 2015))

/-- **The encoding charge for masks uniform on `I^8` and uniform offsets**, over `256 · 128`
coordinates whose seven-row energies add up to at most `128 E`. -/
theorem charge_total {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Finset (Fin 128 → ℤ)}
    (hI : Facts I) (y : ι → Fin 7 → Fin 128 → ℤ) (x7 : ι → Fin 128 → ℤ)
    (hy : ∀ c, Dominated (y c)) (hy32 : ∀ c r i, |y c r i| ≤ 32) (hx2 : ∀ c i, |x7 c i| ≤ 2)
    (hxs : ∀ c, ∑ i, x7 c i ^ 2 ≤ 224) (hc : Fintype.card ι = 32768) {E : ℝ}
    (hE : ∑ c, ∑ r, ∑ i, ((y c r i : ℤ) : ℝ) ^ 2 ≤ 128 * E) :
    (#(badAll I y x7) : ℝ) ≤ (#I : ℝ) ^ 8 * (64 : ℝ) ^ Fintype.card ι * eps E := by
  have hn : (Fintype.card ι : ℝ) = 32768 := by rw [hc]; norm_num
  have hK : (0 : ℝ) ≤ (#I : ℝ) ^ 8 * 64 := by positivity
  have hD : 0 ≤ Hc - Cc := sub_nonneg.2 Cc_le_Hc
  have hb : (#(badAll I y x7) : ℝ) * 64 ≤
      (64 : ℝ) ^ Fintype.card ι * ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).2 (badAll_le I y x7)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow] at h
    exact h
  have hch := fun c => coord_chord hI (y c) (hy c) (hy32 c) (x7 c) (hx2 c) (hxs c)
  have h1 : ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 * (256 * Hc) := by
    refine (sum_le_sum fun c _ => (hch c).2).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, hn]
    ring
  have h2 : ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) ≤
      (#I : ℝ) ^ 8 * 64 * (256 * Cc + (Hc - Cc) * E / 361267) := by
    have h3 : ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) ≤
        ∑ c, ((#I : ℝ) ^ 8 * 64 * Cc / 128 + (#I : ℝ) ^ 8 * 64 * (Hc - Cc) / (361267 * 128) *
          ∑ r, ∑ i, ((y c r i : ℤ) : ℝ) ^ 2) :=
      sum_le_sum fun c _ => (hch c).1.trans_eq (by ring)
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hn, ← mul_sum] at h3
    have h4 := mul_le_mul_of_nonneg_left hE
      (by positivity : (0 : ℝ) ≤ (#I : ℝ) ^ 8 * 64 * (Hc - Cc) / (361267 * 128))
    refine (h3.trans (add_le_add (le_refl _) h4)).trans_eq ?_
    ring
  have h5 : ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 * eps E := by
    unfold eps
    rcases le_total (256 * Hc) (256 * Cc + (Hc - Cc) * E / 361267) with h | h
    · rw [min_eq_left h]
      exact h1
    · rw [min_eq_right h]
      exact h2
  have hN : (0 : ℝ) ≤ (64 : ℝ) ^ Fintype.card ι := by positivity
  have h6 := mul_le_mul_of_nonneg_left h5 hN
  generalize (64 : ℝ) ^ Fintype.card ι = N at *
  generalize ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) = S at *
  generalize (#I : ℝ) ^ 8 = J at *
  nlinarith

/-! ## Domination by the vertex for cells that are linear images of bounded digits -/

theorem dot_smul16 (c u : Fin 128 → ℤ) : dot c (fun i => 16 * u i) = 16 * dot c u := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- The coefficient of digit `c` in `Σ_r ⟨M r, A r · l r⟩`. -/
def rowK (A : Fin 7 → Fin 128 → Fin 128 → ℤ) (M : Fin 7 → Fin 128 → ℤ) (c : Fin 7 × Fin 128) :
    ℝ :=
  ∑ i, (M c.1 i : ℝ) * (A c.1 i c.2 : ℝ)

theorem rowK_sum (A : Fin 7 → Fin 128 → Fin 128 → ℤ) (M l : Fin 7 → Fin 128 → ℤ) :
    ∑ c, rowK A M c * ((l c.1 c.2 : ℤ) : ℝ) =
      ((∑ r, dot (M r) (fun i => ∑ n, A r i n * l r n) : ℤ) : ℝ) := by
  rw [Fintype.sum_prod_type]
  unfold dot rowK
  push_cast
  refine sum_congr rfl fun r _ => ?_
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun n _ => by ring

/-- `orbit.md`, "First ceiling", the convexity step: if the cells are `A r · l r` with digits
`|l| ≤ 16`, and at every vertex `l ∈ {±16}` the cell is `16 uZ` up to a signed permutation, then
the seven rows are dominated by the vertex. -/
theorem dominated_of_matrix (A : Fin 7 → Fin 128 → Fin 128 → ℤ)
    (hA : ∀ l : Fin 7 → Fin 128 → ℤ, (∀ r n, l r n = 16 ∨ l r n = -16) →
      ∀ r, ∃ π : Equiv.Perm (Fin 128), ∀ i, |∑ n, A r i n * l r n| = |16 * uZ (π i)|)
    (l : Fin 7 → Fin 128 → ℤ) (hl : ∀ r n, |l r n| ≤ 16) :
    Dominated fun r i => ∑ n, A r i n * l r n := by
  intro φ hφ
  have hg : ConvexOn ℝ Set.univ fun v : Fin 7 × Fin 128 → ℝ =>
      ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ (∑ c, rowK A M c * v c) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    show ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
        φ (∑ c, rowK A M c * (a • x + b • y) c) ≤
      a • ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ (∑ c, rowK A M c * x c) +
        b • ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ (∑ c, rowK A M c * y c)
    rw [smul_eq_mul, smul_eq_mul, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun M _ => ?_
    have e : ∑ c, rowK A M c * (a • x + b • y) c =
        a • (∑ c, rowK A M c * x c) + b • ∑ c, rowK A M c * y c := by
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, mul_sum]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun c _ => by ring
    rw [e]
    exact hφ.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hV : ∀ v : Fin 7 × Fin 128 → ℝ, (∀ c, v c = 16 ∨ v c = -16) →
      ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ (∑ c, rowK A M c * v c) ≤
        ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
          φ ((16 * ∑ r, dot (M r) uZ : ℤ)) := by
    intro v hv
    obtain ⟨l', hl', hv'⟩ : ∃ l' : Fin 7 → Fin 128 → ℤ, (∀ r n, l' r n = 16 ∨ l' r n = -16) ∧
        ∀ c : Fin 7 × Fin 128, v c = ((l' c.1 c.2 : ℤ) : ℝ) := by
      refine ⟨fun r n => if v (r, n) = 16 then 16 else -16, fun r n => ?_, fun c => ?_⟩
      · by_cases h : v (r, n) = 16 <;> simp [h]
      · rcases hv c with h | h
        · simp [h]
        · simp [h]
    choose π hπ using hA l' hl'
    have h := sum_rows_congr 31 (fun _ i => 16 * uZ i) (fun r i => ∑ n, A r i n * l' r n) π
      (fun r p => hπ r p) (fun w => φ ((∑ r, w r : ℤ)))
    have e1 : ∀ M : Fin 7 → Fin 128 → ℤ, ∑ c, rowK A M c * v c =
        ((∑ r, dot (M r) (fun i => ∑ n, A r i n * l' r n) : ℤ) : ℝ) := fun M => by
      rw [← rowK_sum]
      exact sum_congr rfl fun c _ => by rw [hv' c]
    refine (le_of_eq (sum_congr rfl fun M _ => by rw [e1 M])).trans ((le_of_eq h).trans ?_)
    refine le_of_eq (sum_congr rfl fun M _ => ?_)
    simp only [dot_smul16, mul_sum]
  have hbox := box_le_of_vertices hg (by norm_num : (0 : ℝ) < 16) hV
    (fun c => ((l c.1 c.2 : ℤ) : ℝ)) (fun c => by
      rw [← Int.cast_abs]
      exact_mod_cast hl c.1 c.2)
  refine le_trans (le_of_eq (sum_congr rfl fun M _ => ?_)) hbox
  rw [rowK_sum]

end Enc

end AkitaOffset
