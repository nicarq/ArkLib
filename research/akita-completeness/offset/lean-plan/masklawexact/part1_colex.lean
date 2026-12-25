namespace AkitaOffset

namespace C1

/-! ## 1. The colex layout: in-range 130-bit candidates are the masks of weight 31 -/

section MaskBij

theorem exists_colexSet {n m : ℕ} {S : Finset (Fin n)} (hS : #S = m) :
    ∃ r, r < #(colexSets n m) ∧ colexSet n m r = S := by
  have hmem : toColex S ∈ colexSets n m :=
    mem_map_of_mem _ (mem_powersetCard.mpr ⟨subset_univ _, hS⟩)
  have hr : toColex S ∈ Set.range ((colexSets n m).orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact hmem
  obtain ⟨i, hi⟩ := hr
  refine ⟨i.val, i.2, ?_⟩
  rw [colexSet_eq i, hi]
  rfl

theorem signedMask_ne_zero_iff {n : ℕ} (S : Finset (Fin n)) (s : ℕ) (i : Fin n) :
    signedMask S s i ≠ 0 ↔ i ∈ S := by
  unfold signedMask
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, iff_true]
    split_ifs <;> norm_num
  · simp [hi]

theorem signedMask_support {n : ℕ} (S : Finset (Fin n)) (s : ℕ) :
    (univ.filter fun i => signedMask S s i ≠ 0) = S := by
  ext i
  rw [mem_filter, signedMask_ne_zero_iff]
  simp

theorem signedMask_orderEmb {n k : ℕ} (S : Finset (Fin n)) (h : #S = k) (s : ℕ) (j : Fin k) :
    signedMask S s (S.orderEmbOfFin h j) = if s.testBit j.val then -1 else 1 := by
  unfold signedMask
  simp only [S.orderEmbOfFin_mem h j, ↓reduceIte, card_filter_lt_orderEmb S h j]

/-- The sign word is determined by the mask. -/
theorem signedMask_signs_inj {n k : ℕ} (S : Finset (Fin n)) (h : #S = k) {s s' : ℕ}
    (hs : s < 2 ^ k) (hs' : s' < 2 ^ k) (heq : signedMask S s = signedMask S s') : s = s' := by
  refine Nat.eq_of_testBit_eq fun t => ?_
  by_cases ht : t < k
  · have h1 := congrFun heq (S.orderEmbOfFin h ⟨t, ht⟩)
    rw [signedMask_orderEmb, signedMask_orderEmb] at h1
    cases hb : s.testBit t <;> cases hb' : s'.testBit t <;> simp [hb, hb'] at h1 ⊢
  · have hk : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (not_lt.mp ht)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hs hk),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hs' hk)]

/-- Every sign pattern on the support is a sign word. -/
theorem exists_signs {n k : ℕ} (S : Finset (Fin n)) (h : #S = k) (m : Fin n → ℤ)
    (hm : ∀ i, m i = 0 ∨ m i = 1 ∨ m i = -1) (hsupp : ∀ i, m i ≠ 0 ↔ i ∈ S) :
    ∃ s, s < 2 ^ k ∧ signedMask S s = m := by
  refine ⟨Nat.ofBits fun t : Fin k => decide (m (S.orderEmbOfFin h t) = -1),
    Nat.ofBits_lt_two_pow _, ?_⟩
  funext i
  by_cases hi : i ∈ S
  · have hr : i ∈ Set.range (S.orderEmbOfFin h) := by
      rw [range_orderEmbOfFin]
      exact hi
    obtain ⟨j, rfl⟩ := hr
    rw [signedMask_orderEmb, Nat.testBit_ofBits_lt _ _ j.2]
    have h0 := (hsupp _).mpr hi
    rcases hm (S.orderEmbOfFin h j) with h1 | h1 | h1
    · exact absurd h1 h0
    · simp [h1]
    · simp [h1]
  · have h0 : m i = 0 := by
      by_contra hne
      exact hi ((hsupp i).mp hne)
    unfold signedMask
    simp only [hi, ↓reduceIte, h0]

theorem signedMask_shell (S : Finset (Fin 128)) (hS : #S = 31) (s : ℕ) :
    Shell31 (signedMask S s) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold signedMask
    split_ifs <;> simp
  · rw [signedMask_support, hS]

theorem choose_le : Nat.choose 128 31 * 2 ^ 31 ≤ 2 ^ 130 := by decide +kernel

/-- **The colex layout.** On in-range 130-bit candidates `mask31` is a bijection onto the masks
of weight 31: the high bits are the colex rank of the support and the low 31 bits are the signs
in increasing position order. -/
structure MaskBij : Prop where
  range : ∀ c : Fin (2 ^ 130), inRange31 c.val → Shell31 (mask31 c.val)
  inj : ∀ c c' : Fin (2 ^ 130), inRange31 c.val → inRange31 c'.val →
    mask31 c.val = mask31 c'.val → c = c'
  surj : ∀ m, Shell31 m → ∃ c : Fin (2 ^ 130), inRange31 c.val ∧ mask31 c.val = m

theorem maskBij : MaskBij where
  range c hc := signedMask_shell _ (card_colexSet hc) _
  inj c c' hc hc' h := by
    unfold mask31 at h
    have hsupp := congrArg (fun m : Fin 128 → ℤ => univ.filter fun i => m i ≠ 0) h
    simp only [signedMask_support] at hsupp
    have hr : c.val / 2 ^ 31 = c'.val / 2 ^ 31 := colexSet_injOn 128 31 hc hc' hsupp
    rw [← hr] at h
    have hs := signedMask_signs_inj _ (card_colexSet hc) (Nat.mod_lt _ (by positivity))
      (Nat.mod_lt _ (by positivity)) h
    refine Fin.ext ?_
    rw [← Nat.div_add_mod c.val (2 ^ 31), ← Nat.div_add_mod c'.val (2 ^ 31), hr, hs]
  surj m hm := by
    obtain ⟨r, hr, hS⟩ := exists_colexSet (n := 128) (m := 31)
      (S := univ.filter fun i => m i ≠ 0) hm.2
    obtain ⟨s, hs, hsm⟩ := exists_signs (univ.filter fun i => m i ≠ 0) hm.2 m hm.1
      (fun i => by simp)
    have hr' : r < Nat.choose 128 31 := by rwa [card_colexSets] at hr
    have hlt : r * 2 ^ 31 + s < 2 ^ 130 := by
      have h1 : (r + 1) * 2 ^ 31 ≤ Nat.choose 128 31 * 2 ^ 31 := Nat.mul_le_mul_right _ hr'
      have h2 := choose_le
      have h3 : (r + 1) * 2 ^ 31 = r * 2 ^ 31 + 2 ^ 31 := by ring
      omega
    have hdiv : (r * 2 ^ 31 + s) / 2 ^ 31 = r := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hs,
        Nat.zero_add]
    have hmod : (r * 2 ^ 31 + s) % 2 ^ 31 = s := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
    refine ⟨⟨r * 2 ^ 31 + s, hlt⟩, ?_, ?_⟩
    · show (r * 2 ^ 31 + s) / 2 ^ 31 < #(colexSets 128 31)
      rw [hdiv]
      exact hr
    · show signedMask (colexSet 128 31 ((r * 2 ^ 31 + s) / 2 ^ 31)) ((r * 2 ^ 31 + s) % 2 ^ 31) = m
      rw [hdiv, hmod, hS, hsm]

end MaskBij

end C1

end AkitaOffset
