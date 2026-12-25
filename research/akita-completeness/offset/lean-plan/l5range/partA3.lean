
/-! ## One coefficient: `n` independent rows and the response offset -/

section Coefficient

variable {b nS nP n : ℕ}

/-- `n` rows and the offset index `u`, which stands for the offset `u - 32 ∈ [-32, 31]`. -/
abbrev Om (b nS nP n : ℕ) : Type := (Fin n → Row b nS nP) × Fin 64

/-- The weight of an outcome: the product of the digit weights of row `r` under `cnts r`. -/
def wOm (cnts : Fin n → ℕ → ℕ) (ω : Om b nS nP n) : ℕ := ∏ r, wRow (cnts r) (ω.1 r)

/-- Every mask is in the signed shell: exactly 31 coordinates hit. -/
def Good (ω : Om b nS nP n) : Prop := ∀ r, hRow (ω.1 r) = 31

instance : DecidablePred (Good (b := b) (nS := nS) (nP := nP) (n := n)) := fun ω =>
  inferInstanceAs (Decidable (∀ r, hRow (ω.1 r) = 31))

def shifted (ω : Om b nS nP n) : ℕ := ∑ r, gRow (ω.1 r) + ω.2.val

/-- The tested coefficient: the sum of the rows plus the offset. -/
def total (ω : Om b nS nP n) : ℤ := ∑ r, zRow (ω.1 r) + ((ω.2.val : ℤ) - 32)

/-- Weighted count of the shell outcomes whose shifted coefficient is at least `τ`. -/
def tailW (b nS nP : ℕ) (cnts : Fin n → ℕ → ℕ) (τ : ℕ) : ℕ :=
  ∑ ω ∈ univ.filter (fun ω : Om b nS nP n => Good ω ∧ τ ≤ shifted ω), wOm cnts ω

/-- Weighted count of the shell outcomes. -/
def goodW (b nS nP : ℕ) (cnts : Fin n → ℕ → ℕ) : ℕ := ∑ ω ∈ univ.filter (fun ω : Om b nS nP n => Good ω), wOm cnts ω

/-- Weighted count of the shell outcomes whose coefficient is outside `[lo, hi]`. -/
def outW (b nS nP : ℕ) (cnts : Fin n → ℕ → ℕ) (lo hi : ℤ) : ℕ :=
  ∑ ω ∈ univ.filter (fun ω : Om b nS nP n => Good ω ∧ ¬ (lo ≤ total ω ∧ total ω ≤ hi)), wOm cnts ω

theorem shifted_cast (hb : b ≤ 64) (ω : Om b nS nP n) (h : Good ω) : (shifted ω : ℤ) = total ω + (1984 * n + 32) := by
  simp only [shifted, total]
  push_cast
  have hh : ∀ r, hRow (ω.1 r) = 31 := h
  simp only [gRow_cast hb, hh, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

theorem tailW_zero (cnts : Fin n → ℕ → ℕ) : tailW b nS nP cnts 0 = goodW b nS nP cnts := by
  simp [tailW, goodW]

/-- The outside weight from three tail weights. -/
theorem outW_add_le (hb : b ≤ 64) (cnts : Fin n → ℕ → ℕ) (lo hi : ℤ) (τlo τhi : ℕ)
    (hlo : (τlo : ℤ) = lo + (1984 * n + 32)) (hhi : (τhi : ℤ) = hi + 1 + (1984 * n + 32)) :
    outW b nS nP cnts lo hi + tailW b nS nP cnts τlo ≤ tailW b nS nP cnts τhi + goodW b nS nP cnts := by
  simp only [outW, tailW, goodW, sum_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  by_cases hg : Good ω
  · have hs := shifted_cast hb ω hg
    simp only [hg, true_and, ite_true]
    split_ifs <;> omega
  · simp [hg]

/-- The packed law of the coefficient: each row slice is computed in its own base `b1 r`,
rewritten in base `β`, and the rows and the offset are multiplied. -/
def rowRep (b nS nP β L b1 : ℕ) (cnt : ℕ → ℕ) : ℕ := trepack b1 β L (rowSlice b nS nP b1 cnt)

def lawN (b nS nP β L : ℕ) (b1 : Fin n → ℕ) (cnts : Fin n → ℕ → ℕ) : ℕ :=
  (∏ r, rowRep b nS nP β L (b1 r) (cnts r)) * gsum β 64

theorem sum_slice_le (cnt : ℕ → ℕ) :
    ∑ ρ ∈ univ.filter (fun ρ : Row b nS nP => hRow ρ = 31), wRow cnt ρ ≤ rowMass b nS nP cnt := by
  rw [← sum_wRow]
  exact sum_le_sum_of_subset (filter_subset _ _)

theorem repack_rowSlice (hb : b ≤ 64) (β L b1 : ℕ) (cnt : ℕ → ℕ) (hL : 3968 < 2 ^ L)
    (h1 : rowMass b nS nP cnt < b1) :
    rowRep b nS nP β L b1 cnt =
      pack β (univ.filter fun ρ : Row b nS nP => hRow ρ = 31) (wRow cnt) gRow := by
  rw [rowRep, rowSlice_eq]
  refine trepack_pack β L _ _ gRow (fun ρ hρ => ?_) ((sum_slice_le cnt).trans_lt h1)
  have h := gRow_le hb ρ
  rw [(mem_filter.mp hρ).2] at h
  omega

/-- **The kernel computes the tail weights.** -/
theorem tail_eq (hb : b ≤ 64) (β L : ℕ) (b1 : Fin n → ℕ) (cnts : Fin n → ℕ → ℕ) (τ : ℕ) (hL : 3968 < 2 ^ L)
    (h1 : ∀ r, rowMass b nS nP (cnts r) < b1 r)
    (hβ : (∏ r, rowMass b nS nP (cnts r)) * 64 + 1 < β) :
    lawN b nS nP β L b1 cnts / β ^ τ % (β - 1) = tailW b nS nP cnts τ := by
  classical
  set FW : Finset (Row b nS nP) := univ.filter fun ρ : Row b nS nP => hRow ρ = 31 with hFW
  have hprod : ∏ r, rowRep b nS nP β L (b1 r) (cnts r) =
      pack β (Fintype.piFinset fun _ : Fin n => FW) (fun φ => ∏ r, wRow (cnts r) (φ r))
        (fun φ => ∑ r, gRow (φ r)) := by
    rw [← pack_pi]
    exact prod_congr rfl fun r _ => repack_rowSlice hb β L (b1 r) (cnts r) hL (h1 r)
  have hw : ∑ p ∈ (Fintype.piFinset fun _ : Fin n => FW) ×ˢ (univ : Finset (Fin 64)),
      (∏ r, wRow (cnts r) (p.1 r)) * 1 + 1 < β := by
    have hle : ∑ p ∈ (Fintype.piFinset fun _ : Fin n => FW) ×ˢ (univ : Finset (Fin 64)),
        (∏ r, wRow (cnts r) (p.1 r)) * 1 ≤ (∏ r, rowMass b nS nP (cnts r)) * 64 := by
      rw [sum_product]
      simp only [mul_one, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      rw [← mul_sum, mul_comm, ← prod_univ_sum]
      exact Nat.mul_le_mul_right _ (prod_le_prod fun r _ => sum_slice_le (cnts r))
    omega
  unfold lawN tailW
  rw [hprod, gsum_eq, pack_mul, tail_weight _ _ _ _ hw]
  refine sum_congr ?_ fun ω _ => by simp [wOm]
  ext ω
  rw [mem_filter, mem_filter]
  simp only [mem_product, Fintype.mem_piFinset, hFW, mem_filter, mem_univ, true_and, and_true]
  exact Iff.rfl

/-- The check the kernel runs on the packed law `N`: with `all`, `l`, `h` the weights of all
outcomes, of those at or above the lower threshold and of those at or above the upper one,
`(h + all - l) / all ≤ c / d`. -/
def outCheck (β τlo τhi c d N : ℕ) : Bool :=
  strictN (N % (β - 1)) fun all => strictN (N / β ^ τlo % (β - 1)) fun l =>
    strictN (N / β ^ τhi % (β - 1)) fun h => decide ((h + all) * d ≤ c * all + l * d)

theorem outW_le_of_check (hb : b ≤ 64) (β L : ℕ) (b1 : Fin n → ℕ) (cnts : Fin n → ℕ → ℕ) (lo hi : ℤ)
    (τlo τhi c d : ℕ) (hL : 3968 < 2 ^ L) (h1 : ∀ r, rowMass b nS nP (cnts r) < b1 r)
    (hβ : (∏ r, rowMass b nS nP (cnts r)) * 64 + 1 < β)
    (hlo : (τlo : ℤ) = lo + (1984 * n + 32)) (hhi : (τhi : ℤ) = hi + 1 + (1984 * n + 32))
    (hc : strictN (lawN b nS nP β L b1 cnts) (outCheck β τlo τhi c d) = true) :
    outW b nS nP cnts lo hi * d ≤ c * goodW b nS nP cnts := by
  have h0 := tail_eq hb β L b1 cnts 0 hL h1 hβ
  rw [pow_zero, Nat.div_one, tailW_zero] at h0
  simp only [strictN_eq, outCheck, decide_eq_true_eq] at hc
  rw [h0, tail_eq hb β L b1 cnts τlo hL h1 hβ, tail_eq hb β L b1 cnts τhi hL h1 hβ] at hc
  have h := outW_add_le (nS := nS) (nP := nP) hb cnts lo hi τlo τhi hlo hhi
  nlinarith

end Coefficient
