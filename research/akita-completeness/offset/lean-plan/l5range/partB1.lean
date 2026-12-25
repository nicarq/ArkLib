
/-! ## The hazard step on a packed law (hr.md Lemma 3.3) -/

section Digits

variable {α : Type*}

theorem pack_digit [DecidableEq α] {β : ℕ} (s : Finset α) (w g : α → ℕ) (i : ℕ)
    (hw : ∑ a ∈ s, w a < β) :
    pack β s w g / β ^ i % β = ∑ a ∈ s.filter (fun a => g a = i), w a := by
  have h1 := pack_mod (β := β) (s.filter fun a => i ≤ g a) w (fun a => g a - i) 1
    ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hw)
  rw [pow_one] at h1
  rw [pack_div s w g i hw, h1, filter_filter]
  have hf : (s.filter fun a => i ≤ g a ∧ g a - i < 1) = s.filter fun a => g a = i :=
    filter_congr fun a _ => by omega
  rw [hf]
  refine sum_congr rfl fun a ha => ?_
  show w a * β ^ (g a - i) = w a
  rw [(mem_filter.mp ha).2, Nat.sub_self, pow_zero, mul_one]

/-- `∑ i < L, β ^ i` in closed form. -/
def geom (β L : ℕ) : ℕ := (β ^ L - 1) / (β - 1)

theorem geom_eq {β : ℕ} (hβ : 2 ≤ β) (L : ℕ) :
    geom β L = pack β (univ : Finset (Fin L)) (fun _ => 1) Fin.val := by
  simp only [pack, one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun d => β ^ d) L, Nat.geomSum_eq hβ, geom]

/-- The packed tail weights: digit `v` of `tails β L N` is the weight of the grades `≥ v`. -/
def tails (β L N : ℕ) : ℕ := N * geom β L / β ^ (L - 1)

theorem tails_digit [DecidableEq α] {β : ℕ} (s : Finset α) (w g : α → ℕ) (L v : ℕ)
    (hg : ∀ a ∈ s, g a < L) (hv : v < L) (hβ : 2 ≤ β) (hw : (∑ a ∈ s, w a) * L < β) :
    tails β L (pack β s w g) / β ^ v % β = ∑ a ∈ s.filter (fun a => v ≤ g a), w a := by
  have hw' : ∑ p ∈ s ×ˢ (univ : Finset (Fin L)), w p.1 * 1 < β := by
    rw [sum_product]
    simp only [mul_one, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_sum, mul_comm]
    exact hw
  rw [tails, geom_eq hβ, pack_mul, Nat.div_div_eq_div_mul, ← pow_add, pack_digit _ _ _ _ hw',
    sum_filter, sum_product, sum_filter]
  refine sum_congr rfl fun a ha => ?_
  have hga := hg a ha
  simp only [mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun j => if g a + j = L - 1 + v then w a else 0) L,
    sum_range_ite_add]
  exact if_congr (by omega) rfl rfl

theorem mod_pow_div_mod (M β : ℕ) {i k : ℕ} (h : i < k) :
    M % β ^ k / β ^ i % β = M / β ^ i % β := by
  obtain ⟨j, rfl⟩ : ∃ j, k = i + (j + 1) := ⟨k - i - 1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self β (by omega))]

/-- Runs `chk (off + i) d_i` on the base-`β` digits `d_i` of `M` for `i < 2^d`, by halving. -/
def allDigits (β : ℕ) (chk : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, off, M => chk off (M % β)
  | d + 1, off, M => strictN M fun M =>
    allDigits β chk d off (M % β ^ 2 ^ d) && allDigits β chk d (off + 2 ^ d) (M / β ^ 2 ^ d)

theorem allDigits_spec (β : ℕ) (chk : ℕ → ℕ → Bool) (d off M : ℕ)
    (h : allDigits β chk d off M = true) (i : ℕ) (hi : i < 2 ^ d) :
    chk (off + i) (M / β ^ i % β) = true := by
  induction d generalizing off M i with
  | zero =>
    have : i = 0 := by omega
    subst this
    simpa [allDigits] using h
  | succ d ih =>
    rw [allDigits, strictN_eq, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge i (2 ^ d) with hlt | hge
    · have := ih off _ h.1 i hlt
      rwa [mod_pow_div_mod M β hlt] at this
    · have := ih (off + 2 ^ d) _ h.2 (i - 2 ^ d) (by rw [pow_succ] at hi; omega)
      rwa [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_assoc, Nat.add_sub_cancel' hge] at this

end Digits

section Hazard

variable {b nS nP n : ℕ}

/-- The packed law of the shell outcomes of one coefficient. -/
theorem lawN_eq (hb : b ≤ 64) (β L : ℕ) (b1 : Fin n → ℕ) (cnts : Fin n → ℕ → ℕ)
    (hL : 3968 < 2 ^ L) (h1 : ∀ r, rowMass b nS nP (cnts r) < b1 r) :
    lawN b nS nP β L b1 cnts =
      pack β (univ.filter fun ω : Om b nS nP n => Good ω) (wOm cnts) shifted := by
  classical
  set FW : Finset (Row b nS nP) := univ.filter fun ρ : Row b nS nP => hRow ρ = 31 with hFW
  have hprod : ∏ r, rowRep b nS nP β L (b1 r) (cnts r) =
      pack β (Fintype.piFinset fun _ : Fin n => FW) (fun φ => ∏ r, wRow (cnts r) (φ r))
        (fun φ => ∑ r, gRow (φ r)) := by
    rw [← pack_pi]
    exact prod_congr rfl fun r _ => repack_rowSlice hb β L (b1 r) (cnts r) hL (h1 r)
  unfold lawN
  rw [hprod, gsum_eq, pack_mul]
  unfold pack
  refine sum_congr ?_ fun ω _ => by simp [wOm, shifted]
  ext ω
  rw [mem_filter]
  simp only [mem_product, Fintype.mem_piFinset, hFW, mem_filter, mem_univ, true_and, and_true]
  exact Iff.rfl

theorem goodW_le (cnts : Fin n → ℕ → ℕ) :
    goodW b nS nP cnts ≤ (∏ r, rowMass b nS nP (cnts r)) * 64 := by
  classical
  have hsub : (univ.filter fun ω : Om b nS nP n => Good ω) ⊆
      (Fintype.piFinset fun _ : Fin n =>
        univ.filter fun ρ : Row b nS nP => hRow ρ = 31) ×ˢ (univ : Finset (Fin 64)) := by
    intro ω hω
    simp only [mem_product, Fintype.mem_piFinset, mem_filter, mem_univ, true_and, and_true]
    exact (mem_filter.mp hω).2
  refine (sum_le_sum_of_subset hsub).trans ?_
  rw [sum_product]
  simp only [wOm, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← mul_sum, mul_comm, ← prod_univ_sum]
  exact Nat.mul_le_mul_right _ (prod_le_prod fun r _ => sum_slice_le (cnts r))

theorem shifted_lt (hb : b ≤ 64) (ω : Om b nS nP n) (h : Good ω) :
    shifted ω < 3968 * n + 64 := by
  have h1 : ∑ r, gRow (ω.1 r) ≤ ∑ _r : Fin n, 3968 := sum_le_sum fun r _ => by
    have := gRow_le hb (ω.1 r)
    rw [h r] at this
    omega
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have := ω.2.isLt
  unfold shifted
  omega

/-- Weighted count of the shell outcomes whose shifted coefficient is below `τ`. -/
def lowW (b nS nP : ℕ) (cnts : Fin n → ℕ → ℕ) (τ : ℕ) : ℕ :=
  ∑ ω ∈ univ.filter (fun ω : Om b nS nP n => Good ω ∧ shifted ω < τ), wOm cnts ω

theorem lowW_add_tailW (cnts : Fin n → ℕ → ℕ) (τ : ℕ) :
    lowW b nS nP cnts τ + tailW b nS nP cnts τ = goodW b nS nP cnts := by
  simp only [lowW, tailW, goodW, sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hg : Good ω
  · simp only [hg, true_and]
    split_ifs <;> omega
  · simp [hg]

/-- One digit of the hazard check with `e^h = P/Q`: the upper tail at `v` against
`(cp/D) (P/Q)^(τhi - v)` and the lower weight below `v` against `(cm/D) (P/Q)^(v - τlo)`. -/
def hazChk (P Q τlo τhi cp cm D G v t : ℕ) : Bool :=
  decide (t * D * (P ^ v * Q ^ τhi) ≤ cp * G * (P ^ τhi * Q ^ v)) &&
    decide ((G - t) * D * (Q ^ v * P ^ τlo) ≤ cm * G * (P ^ v * Q ^ τlo))

/-- The hazard check the kernel runs on the packed law `N` with `2^d` slots. -/
def hazCheck (β d P Q τlo τhi cp cm D N : ℕ) : Bool :=
  strictN (N % (β - 1)) fun G =>
    strictN (tails β (2 ^ d) N) fun T => allDigits β (hazChk P Q τlo τhi cp cm D G) d 0 T

theorem haz_digits (hb : b ≤ 64) (β L d : ℕ) (b1 : Fin n → ℕ) (cnts : Fin n → ℕ → ℕ)
    (P Q τlo τhi cp cm D : ℕ) (hL : 3968 < 2 ^ L)
    (h1 : ∀ r, rowMass b nS nP (cnts r) < b1 r) (hd : 3968 * n + 64 ≤ 2 ^ d)
    (hβ2 : 2 ≤ β) (hβ : (∏ r, rowMass b nS nP (cnts r)) * 64 * 2 ^ d < β)
    (hc : strictN (lawN b nS nP β L b1 cnts) (hazCheck β d P Q τlo τhi cp cm D) = true)
    (v : ℕ) (hv : v < 2 ^ d) :
    tailW b nS nP cnts v * D * (P ^ v * Q ^ τhi) ≤
        cp * goodW b nS nP cnts * (P ^ τhi * Q ^ v) ∧
      lowW b nS nP cnts v * D * (Q ^ v * P ^ τlo) ≤
        cm * goodW b nS nP cnts * (P ^ v * Q ^ τlo) := by
  classical
  have hG := goodW_le (b := b) (nS := nS) (nP := nP) cnts
  have hd0 : 0 < 2 ^ d := by positivity
  have hw : (∑ ω ∈ univ.filter (fun ω : Om b nS nP n => Good ω), wOm cnts ω) * 2 ^ d < β :=
    (Nat.mul_le_mul_right _ hG).trans_lt hβ
  have hw1 : ∑ ω ∈ univ.filter (fun ω : Om b nS nP n => Good ω), wOm cnts ω + 1 < β := by
    have h2 : 2 ≤ 2 ^ d := by omega
    have := Nat.mul_le_mul_left (∑ ω ∈ univ.filter (fun ω : Om b nS nP n => Good ω), wOm cnts ω) h2
    omega
  have hN := lawN_eq (nS := nS) (nP := nP) hb β L b1 cnts hL h1
  simp only [strictN_eq, hazCheck] at hc
  have hGd : lawN b nS nP β L b1 cnts % (β - 1) = goodW b nS nP cnts := by
    rw [hN, pack_mod_pred (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hT : tails β (2 ^ d) (lawN b nS nP β L b1 cnts) / β ^ v % β = tailW b nS nP cnts v := by
    rw [hN, tails_digit _ _ _ _ v (fun ω hω =>
      (shifted_lt hb ω (mem_filter.mp hω).2).trans_le hd) hv hβ2 hw, filter_filter]
    rfl
  have h := allDigits_spec _ _ _ _ _ hc v hv
  rw [zero_add, hT, hGd, hazChk, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  have := lowW_add_tailW (b := b) (nS := nS) (nP := nP) cnts v
  rw [show lowW b nS nP cnts v = goodW b nS nP cnts - tailW b nS nP cnts v by omega]
  exact h.2

/-- Weighted count of the shell outcomes whose coefficient plus `y` is above `hi`. -/
def upW (b nS nP : ℕ) (cnts : Fin n → ℕ → ℕ) (hi y : ℤ) : ℕ :=
  ∑ ω ∈ univ.filter (fun ω : Om b nS nP n => Good ω ∧ hi < total ω + y), wOm cnts ω

/-- Weighted count of the shell outcomes whose coefficient plus `y` is below `lo`. -/
def dnW (b nS nP : ℕ) (cnts : Fin n → ℕ → ℕ) (lo y : ℤ) : ℕ :=
  ∑ ω ∈ univ.filter (fun ω : Om b nS nP n => Good ω ∧ total ω + y < lo), wOm cnts ω

theorem upW_eq (hb : b ≤ 64) (cnts : Fin n → ℕ → ℕ) (hi y : ℤ) (v : ℕ)
    (hv : (v : ℤ) = hi + 1 + (1984 * n + 32) - y) :
    upW b nS nP cnts hi y = tailW b nS nP cnts v := by
  unfold upW tailW
  refine sum_congr (filter_congr fun ω _ => ?_) fun _ _ => rfl
  refine and_congr_right fun hg => ?_
  have := shifted_cast hb ω hg
  omega

theorem dnW_eq (hb : b ≤ 64) (cnts : Fin n → ℕ → ℕ) (lo y : ℤ) (v : ℕ)
    (hv : (v : ℤ) = lo + (1984 * n + 32) - y) :
    dnW b nS nP cnts lo y = lowW b nS nP cnts v := by
  unfold dnW lowW
  refine sum_congr (filter_congr fun ω _ => ?_) fun _ _ => rfl
  refine and_congr_right fun hg => ?_
  have := shifted_cast hb ω hg
  omega

theorem dnW_zero (hb : b ≤ 64) (cnts : Fin n → ℕ → ℕ) (lo y : ℤ)
    (hv : lo + (1984 * n + 32) - y ≤ 0) : dnW b nS nP cnts lo y = 0 := by
  unfold dnW
  refine sum_eq_zero fun ω hω => ?_
  have hg := (mem_filter.mp hω).2
  have := shifted_cast hb ω hg.1
  omega

/-- **hr.md Lemma 3.3 on the exact law.** If the kernel check passes for `e^h = P/Q`, then for
every shift `y` with `|y| ≤ Y` the weight above `hi` is at most `(cp/D) (P/Q)^y` times the shell
weight and the weight below `lo` at most `(cm/D) (Q/P)^y` times it. -/
theorem hazard (hb : b ≤ 64) (β L d : ℕ) (b1 : Fin n → ℕ) (cnts : Fin n → ℕ → ℕ)
    (P Q τlo τhi cp cm D : ℕ) (lo hi : ℤ) (Y : ℕ) (hL : 3968 < 2 ^ L)
    (h1 : ∀ r, rowMass b nS nP (cnts r) < b1 r) (hd : 3968 * n + 64 ≤ 2 ^ d)
    (hβ2 : 2 ≤ β) (hβ : (∏ r, rowMass b nS nP (cnts r)) * 64 * 2 ^ d < β)
    (hlo : (τlo : ℤ) = lo + (1984 * n + 32)) (hhi : (τhi : ℤ) = hi + 1 + (1984 * n + 32))
    (hY1 : Y ≤ τhi) (hY2 : τhi + Y < 2 ^ d) (hY3 : τlo + Y < 2 ^ d)
    (hP : 0 < P) (hQ : 0 < Q) (hD : 0 < D)
    (hc : strictN (lawN b nS nP β L b1 cnts) (hazCheck β d P Q τlo τhi cp cm D) = true)
    (y : ℤ) (hy : |y| ≤ Y) :
    (upW b nS nP cnts hi y : ℝ) ≤
        cp / D * ((P : ℝ) / Q) ^ y * goodW b nS nP cnts ∧
      (dnW b nS nP cnts lo y : ℝ) ≤
        cm / D * (((P : ℝ) / Q) ^ y)⁻¹ * goodW b nS nP cnts := by
  have hy' := abs_le.mp hy
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hρ : (0 : ℝ) < (P : ℝ) / Q := div_pos hPr hQr
  constructor
  · obtain ⟨v, hv⟩ : ∃ v : ℕ, (v : ℤ) = τhi - y := ⟨(τhi - y).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hk := (haz_digits (nS := nS) (nP := nP) hb β L d b1 cnts P Q τlo τhi cp cm D hL h1 hd
      hβ2 hβ hc v (by omega)).1
    rw [upW_eq hb cnts hi y v (by omega)]
    have hyv : y = (τhi : ℤ) - v := by omega
    have hk' : (tailW b nS nP cnts v : ℝ) * D * ((P : ℝ) ^ v * (Q : ℝ) ^ τhi) ≤
        cp * goodW b nS nP cnts * ((P : ℝ) ^ τhi * (Q : ℝ) ^ v) := by exact_mod_cast hk
    rw [hyv, zpow_sub₀ hρ.ne', zpow_natCast, zpow_natCast, div_pow, div_pow]
    rw [show (cp : ℝ) / D * ((P : ℝ) ^ τhi / (Q : ℝ) ^ τhi / ((P : ℝ) ^ v / (Q : ℝ) ^ v)) *
        goodW b nS nP cnts = cp * goodW b nS nP cnts * ((P : ℝ) ^ τhi * (Q : ℝ) ^ v) /
          (D * ((P : ℝ) ^ v * (Q : ℝ) ^ τhi)) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    linarith
  · rcases le_or_gt ((τlo : ℤ) - y) 0 with hneg | hpos
    · rw [dnW_zero hb cnts lo y (by omega)]
      simp only [Nat.cast_zero]
      positivity
    · obtain ⟨v, hv⟩ : ∃ v : ℕ, (v : ℤ) = τlo - y := ⟨(τlo - y).toNat, Int.toNat_of_nonneg hpos.le⟩
      have hk := (haz_digits (nS := nS) (nP := nP) hb β L d b1 cnts P Q τlo τhi cp cm D hL h1
        hd hβ2 hβ hc v (by omega)).2
      rw [dnW_eq hb cnts lo y v (by omega)]
      have hyv : y = (τlo : ℤ) - v := by omega
      have hk' : (lowW b nS nP cnts v : ℝ) * D * ((Q : ℝ) ^ v * (P : ℝ) ^ τlo) ≤
          cm * goodW b nS nP cnts * ((P : ℝ) ^ v * (Q : ℝ) ^ τlo) := by exact_mod_cast hk
      rw [hyv, zpow_sub₀ hρ.ne', zpow_natCast, zpow_natCast, div_pow, div_pow]
      rw [show (cm : ℝ) / D * ((P : ℝ) ^ τlo / (Q : ℝ) ^ τlo / ((P : ℝ) ^ v / (Q : ℝ) ^ v))⁻¹ *
          goodW b nS nP cnts = cm * goodW b nS nP cnts * ((P : ℝ) ^ v * (Q : ℝ) ^ τlo) /
            (D * ((Q : ℝ) ^ v * (P : ℝ) ^ τlo)) by field_simp]
      rw [le_div_iff₀ (by positivity)]
      linarith

end Hazard
