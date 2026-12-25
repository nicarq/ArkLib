namespace AkitaOffset

namespace Enc

/-! ## One coordinate with its offset: the charge of both tails -/

/-- The ceiling of one position (128 coordinates): `encoding_bound(True)`'s `hcap`, rounded up at
`10^-30`. -/
noncomputable def Hc : ℝ := 2310314239391115540403908 / 10 ^ 30

/-- The intercept `c` of the Chernoff ceiling of one position, rounded up at `10^-30`. -/
noncomputable def Cc : ℝ := 74939069741553 / 10 ^ 30

/-- The slope `m = (cosh (32 log r) − 1) / (32² · 7 · 128)`, rounded up at `10^-30`. -/
noncomputable def Mc : ℝ := 323584740045928169205139 / 10 ^ 30

/-- The mask tuples in `I^7 × I` and offsets `v − 32 ∈ [−32, 31]` for which the tested
coordinate leaves `[−2080, 2015]`. -/
def badSet (I : Finset (Fin 128 → ℤ)) (y : Fin 7 → Fin 128 → ℤ) (x7 : Fin 128 → ℤ) :
    Finset (((Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) × Fin 64) :=
  {a ∈ ((Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I) ×ˢ (univ : Finset (Fin 64)) |
    ¬ (-2080 ≤ Zrow y x7 a.1 + ((a.2.val : ℤ) - 32) ∧
      Zrow y x7 a.1 + ((a.2.val : ℤ) - 32) ≤ 2015)}

theorem bad_le (I : Finset (Fin 128 → ℤ)) (y : Fin 7 → Fin 128 → ℤ) (x7 : Fin 128 → ℤ) :
    #(badSet I y x7) ≤ ∑ v ∈ range 64, (#(upSet I y x7 (2048 - (v : ℤ))) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) := by
  unfold badSet
  rw [card_filter, sum_product_right]
  refine (sum_le_sum fun v _ => ?_).trans_eq
    (Fin.sum_univ_eq_sum_range (fun v : ℕ => #(upSet I y x7 (2048 - (v : ℤ))) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) 64)
  rw [← card_filter]
  refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
  rw [mem_filter] at ha
  rw [mem_union]
  unfold upSet
  simp only [mem_filter, Zrow_neg]
  have h := ha.2
  dsimp only at h
  by_cases hc : 2048 - (v.val : ℤ) ≤ Zrow y x7 a
  · exact Or.inl ⟨ha.1, hc⟩
  · refine Or.inr ⟨ha.1, ?_⟩
    omega

theorem lcm61_pos : (0 : ℝ) < lcm61 := by
  unfold lcm61
  norm_num

/-- The seven-row hinge sum at a vertex as a real number. -/
theorem sum_vertex_real :
    ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
      (49 * ∑ v ∈ range 64, hinge (16 * ∑ r, dot (M r) uZ - (2000 - (v : ℤ))) +
        48 * ∑ v ∈ range 64, hinge (16 * ∑ r, dot (M r) uZ - (2000 + (v : ℤ)))) =
      FsumVal / (32 * lcm61) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) sum_vertex
  rw [Nat.cast_sum] at h
  rw [← h, sum_div]
  refine sum_congr rfl fun M hM => ?_
  have hg : ((∑ r, Vn uvec (M r) : ℕ) : ℤ) = ∑ r, dot (M r) uZ + 1792 := by
    rw [Nat.cast_sum]
    have e : ∀ r ∈ (univ : Finset (Fin 7)), ((Vn uvec (M r) : ℕ) : ℤ) = 256 + dot (M r) uZ :=
      fun r _ => by
        rw [Vn_cast uvec uvec_le (M r) (mem_shell.1 (Fintype.mem_piFinset.1 hM r)).1]
        rfl
    rw [sum_congr rfl e, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [Ftot_cast _ _ hg]
  have := lcm61_pos
  field_simp

theorem mass_pow {I : Finset (Fin 128 → ℤ)} (hI : Facts I) :
    (12 * (cardShell : ℝ)) ^ 7 ≤ (25 * (#I : ℝ)) ^ 7 := by
  have h : (12 * (#(shell 128 31) : ℝ)) ≤ 25 * #I := by exact_mod_cast hI.mass
  rw [card_shell_128] at h
  exact pow_le_pow_left₀ (by positivity) h 7

/-- **First ceiling of one coordinate**: at most `Hc / 128`. -/
theorem coord_first {I : Finset (Fin 128 → ℤ)} (hI : Facts I) (y : Fin 7 → Fin 128 → ℤ)
    (hy : Dominated y) (hyn : Dominated fun r i => -y r i) (x7 : Fin 128 → ℤ)
    (hx2 : ∀ i, |x7 i| ≤ 2) (hxs : ∑ i, x7 i ^ 2 ≤ 224) :
    (#(badSet I y x7) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 * (Hc / 128) := by
  have hx2n : ∀ i, |(fun i => -x7 i) i| ≤ 2 := fun i => by
    rw [abs_neg]
    exact hx2 i
  have hxsn : ∑ i, (fun i => -x7 i) i ^ 2 ≤ 224 := by simpa using hxs
  have hb : (#(badSet I y x7) : ℝ) ≤ ∑ v ∈ range 64, ((#(upSet I y x7 (2048 - (v : ℤ))) : ℝ) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) := by
    have h := (Nat.cast_le (α := ℝ)).2 (bad_le I y x7)
    rw [Nat.cast_sum] at h
    refine h.trans_eq (sum_congr rfl fun v _ => ?_)
    rw [Nat.cast_add]
  have hv : ∀ v ∈ range 64, 48 * 49 * ((#(upSet I y x7 (2048 - (v : ℤ))) : ℝ) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) ≤
      #I * ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
        (49 * hinge (16 * ∑ r, dot (M r) uZ - (2000 - (v : ℤ))) +
          48 * hinge (16 * ∑ r, dot (M r) uZ - (2000 + (v : ℤ)))) := fun v _ => by
    have h1 := first_tail hI y hy x7 hx2 hxs (2048 - (v : ℤ)) (2000 - (v : ℤ))
    have h2 := first_tail hI (fun r i => -y r i) hyn (fun i => -x7 i) hx2n hxsn
      (2049 + (v : ℤ)) (2000 + (v : ℤ))
    have e1 : (((2048 - (v : ℤ) - (2000 - (v : ℤ)) : ℤ)) : ℝ) = 48 := by
      push_cast
      ring
    have e2 : (((2049 + (v : ℤ) - (2000 + (v : ℤ)) : ℤ)) : ℝ) = 49 := by
      push_cast
      ring
    rw [e1] at h1
    rw [e2] at h2
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith
  have hs := (sum_le_sum hv)
  rw [← mul_sum, ← mul_sum, sum_comm] at hs
  have e3 : ∀ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
      ∑ v ∈ range 64, (49 * hinge (16 * ∑ r, dot (M r) uZ - (2000 - (v : ℤ))) +
          48 * hinge (16 * ∑ r, dot (M r) uZ - (2000 + (v : ℤ)))) =
        49 * ∑ v ∈ range 64, hinge (16 * ∑ r, dot (M r) uZ - (2000 - (v : ℤ))) +
          48 * ∑ v ∈ range 64, hinge (16 * ∑ r, dot (M r) uZ - (2000 + (v : ℤ))) := fun M _ => by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [sum_congr rfl e3, sum_vertex_real] at hs
  have hL := lcm61_pos
  have hi : (0 : ℝ) ≤ #I := Nat.cast_nonneg _
  have hH : (128 : ℝ) * 25 ^ 7 * FsumVal * 10 ^ 30 ≤
      2310314239391115540403908 * (12 ^ 7 * 64 * 48 * 49 * (32 * lcm61) * (cardShell : ℝ) ^ 7) := by
    exact_mod_cast H_nat
  have hm := mass_pow hI
  have h1 : 48 * 49 * (#(badSet I y x7) : ℝ) * (32 * lcm61) ≤ #I * FsumVal := by
    have h0 : 48 * 49 * (#(badSet I y x7) : ℝ) ≤ #I * (FsumVal / (32 * lcm61)) :=
      (mul_le_mul_of_nonneg_left hb (by norm_num)).trans hs
    have := mul_le_mul_of_nonneg_right h0 (by positivity : (0 : ℝ) ≤ 32 * lcm61)
    have e : (#I : ℝ) * (FsumVal / (32 * lcm61)) * (32 * lcm61) = #I * FsumVal := by
      field_simp
    linarith
  have h2 := mul_le_mul_of_nonneg_left hH hi
  have h3 := mul_le_mul_of_nonneg_left hm
    (by positivity : (0 : ℝ) ≤ 2310314239391115540403908 * 64 * 48 * 49 * (32 * lcm61) * #I)
  have h4 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 128 * 25 ^ 7 * 10 ^ 30)
  have hK : (0 : ℝ) < 48 * 49 * (32 * lcm61) * (128 * 25 ^ 7 * 10 ^ 30) := by positivity
  refine le_of_mul_le_mul_right ?_ hK
  unfold Hc
  generalize (#(badSet I y x7) : ℝ) = A at *
  generalize (FsumVal : ℝ) = F at *
  generalize (cardShell : ℝ) = s at *
  generalize (lcm61 : ℝ) = Λ at *
  generalize (#I : ℝ) = i at *
  linarith

end Enc

end AkitaOffset
