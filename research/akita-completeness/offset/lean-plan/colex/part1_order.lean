namespace ColexLaw

open TopRows AkitaOffset.C1

section Order

theorem fin_lower_iff {k : ℕ} (P : Finset (Fin k)) (hP : ∀ i ∈ P, ∀ j, j ≤ i → j ∈ P)
    (i : Fin k) : i ∈ P ↔ i.val < #P := by
  constructor
  · intro hi
    have h1 : Iic i ⊆ P := fun j hj => hP i hi j (mem_Iic.mp hj)
    have h2 := card_le_card h1
    rw [Fin.card_Iic] at h2
    omega
  · intro hi
    by_contra hni
    have h1 : P ⊆ Iio i := fun j hj => mem_Iio.mpr (lt_of_not_ge fun hij => hni (hP j hj i hij))
    have h2 := card_le_card h1
    rw [Fin.card_Iio] at h2
    omega

variable {α : Type*} [LinearOrder α]

theorem filter_lt_eq_map (s : Finset α) {k : ℕ} (h : #s = k) (t : α) :
    s.filter (· < t) =
      (univ.filter fun j : Fin k => s.orderEmbOfFin h j < t).map (s.orderEmbOfFin h).toEmbedding := by
  conv_lhs => rw [← map_orderEmbOfFin_univ s h]
  rw [filter_map]
  rfl

/-- The elements of `s` below `t` are the first `#{x ∈ s | x < t}` elements of `s`. -/
theorem orderEmb_lt_iff (s : Finset α) {k : ℕ} (h : #s = k) (t : α) (i : Fin k) :
    s.orderEmbOfFin h i < t ↔ i.val < #(s.filter (· < t)) := by
  rw [filter_lt_eq_map s h t, card_map, ← fin_lower_iff _ _ i]
  · simp
  · intro a ha j hja
    rw [mem_filter] at ha ⊢
    exact ⟨mem_univ _, lt_of_le_of_lt ((s.orderEmbOfFin h).monotone hja) ha.2⟩

theorem sum_prefix {M : Type*} [AddCommMonoid M] (s : Finset α) {k : ℕ} (h : #s = k) (t : α)
    (G : α → M) (H : ℕ → M) (hH : ∀ i : Fin k, H i.val = G (s.orderEmbOfFin h i)) :
    ∑ r ∈ range #(s.filter (· < t)), H r = ∑ x ∈ s.filter (· < t), G x := by
  have hN : #(s.filter (· < t)) ≤ k := (card_filter_le _ _).trans h.le
  have key : ∑ x ∈ s.filter (· < t), G x =
      ∑ j : Fin k, if j.val < #(s.filter (· < t)) then H j.val else 0 := by
    conv_lhs => rw [filter_lt_eq_map s h t, sum_map, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [hH j]
    exact if_congr (orderEmb_lt_iff s h t j) rfl rfl
  rw [key, Fin.sum_univ_eq_sum_range (fun r => if r < #(s.filter (· < t)) then H r else 0) k,
    ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext r
  simp only [mem_range, mem_filter]
  omega

/-- The rank of the `j`-th smallest element. -/
theorem card_filter_lt_orderEmb (s : Finset α) {k : ℕ} (h : #s = k) (j : Fin k) :
    #(s.filter (· < s.orderEmbOfFin h j)) = j.val := by
  have h1 := orderEmb_lt_iff s h (s.orderEmbOfFin h j)
  have h3 := h1 j
  simp only [lt_self_iff_false, false_iff, not_lt] at h3
  by_contra hne
  have h4 : #(s.filter (· < s.orderEmbOfFin h j)) < j.val := lt_of_le_of_ne h3 hne
  have h5 := h1 ⟨#(s.filter (· < s.orderEmbOfFin h j)), h4.trans j.2⟩
  simp only [OrderEmbedding.lt_iff_lt, lt_self_iff_false, iff_false, not_lt] at h5
  exact absurd (Fin.le_def.mp h5) (not_le.mpr h4)

end Order

section Cylinders

variable {n : ℕ}

theorem card_split (S : Finset (Fin n)) (w : Fin n) (hw : w ∉ S) :
    S.filter (w < ·) ∪ S.filter (· < w) = S ∧ Disjoint (S.filter (w < ·)) (S.filter (· < w)) := by
  refine ⟨?_, disjoint_filter.mpr fun x _ h1 h2 => lt_asymm h1 h2⟩
  ext x
  simp only [mem_union, mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hx
    rcases lt_trichotomy w x with h | h | h
    · exact Or.inl ⟨hx, h⟩
    · exact absurd (h ▸ hx) hw
    · exact Or.inr ⟨hx, h⟩

/-- **The cylinder decomposition of a colex initial segment.** The `m`-subsets below an `m`-set
`T` in the colexicographic order are a disjoint union of cylinders, one for each `w ∈ T`: the
sets that agree with `T` above `w`, omit `w`, and hold the right number of positions below `w`. -/
theorem sum_colex_lt {M : Type*} [AddCommMonoid M] (T : Finset (Fin n)) (m : ℕ) (hT : #T = m)
    (F : Finset (Fin n) → M) :
    ∑ S ∈ (powersetCard m univ).filter (fun S => toColex S < toColex T), F S =
      ∑ w ∈ T, ∑ A ∈ powersetCard (m - #(T.filter (w < ·))) (univ.filter (· < w)),
        F (T.filter (w < ·) ∪ A) := by
  set C : Fin n → Finset (Finset (Fin n)) := fun w =>
    (powersetCard m univ).filter fun S => w ∉ S ∧ S.filter (w < ·) = T.filter (w < ·) with hC
  have hmemC : ∀ w S, S ∈ C w ↔ #S = m ∧ w ∉ S ∧ S.filter (w < ·) = T.filter (w < ·) := by
    intro w S
    simp [hC, mem_powersetCard]
  have hinner : ∀ w ∈ T, ∑ A ∈ powersetCard (m - #(T.filter (w < ·))) (univ.filter (· < w)),
      F (T.filter (w < ·) ∪ A) = ∑ S ∈ C w, F S := by
    intro w _
    have hTf : #(T.filter (w < ·)) ≤ m := hT ▸ card_filter_le _ _
    symm
    refine sum_nbij' (fun S => S.filter (· < w)) (fun A => T.filter (w < ·) ∪ A) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨h1, h2, h3⟩ := (hmemC w S).mp hS
      obtain ⟨h4, h5⟩ := card_split S w h2
      rw [mem_powersetCard]
      refine ⟨fun x hx => by simpa using (mem_filter.mp hx).2, ?_⟩
      have h6 := card_union_of_disjoint h5
      rw [h4, h1, h3] at h6
      omega
    · intro A hA
      obtain ⟨h1, h2⟩ := mem_powersetCard.mp hA
      have hA' : ∀ x ∈ A, x < w := fun x hx => by simpa using h1 hx
      have hdis : Disjoint (T.filter (w < ·)) A :=
        disjoint_left.mpr fun x hx hxA => lt_asymm (mem_filter.mp hx).2 (hA' x hxA)
      refine (hmemC w _).mpr ⟨?_, ?_, ?_⟩
      · rw [card_union_of_disjoint hdis, h2]
        omega
      · rw [mem_union]
        rintro (h | h)
        · exact lt_irrefl _ (mem_filter.mp h).2
        · exact lt_irrefl _ (hA' w h)
      · ext x
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨h | h, hx⟩
          · exact h
          · exact absurd hx (lt_asymm (hA' x h))
        · exact fun h => ⟨Or.inl h, h.2⟩
    · intro S hS
      obtain ⟨-, h2, h3⟩ := (hmemC w S).mp hS
      rw [← h3]
      exact (card_split S w h2).1
    · intro A hA
      obtain ⟨h1, -⟩ := mem_powersetCard.mp hA
      have hA' : ∀ x ∈ A, x < w := fun x hx => by simpa using h1 hx
      ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd hx (lt_asymm h.2)
        · exact h
      · exact fun h => ⟨Or.inr h, hA' x h⟩
    · intro S hS
      obtain ⟨-, h2, h3⟩ := (hmemC w S).mp hS
      rw [← h3, (card_split S w h2).1]
  have hdisj : (T : Set (Fin n)).PairwiseDisjoint C := by
    have aux : ∀ w w' S, w' ∈ T → w < w' → S ∈ C w → S ∈ C w' → False := by
      intro w w' S hw' hlt h1 h2
      obtain ⟨-, -, h3⟩ := (hmemC w S).mp h1
      obtain ⟨-, h4, -⟩ := (hmemC w' S).mp h2
      have h5 : w' ∈ S.filter (w < ·) := h3 ▸ mem_filter.mpr ⟨hw', hlt⟩
      exact h4 (mem_filter.mp h5).1
    intro w hw w' hw' hne
    rw [Function.onFun, disjoint_left]
    intro S h1 h2
    rcases lt_or_gt_of_ne hne with h | h
    · exact aux w w' S hw' h h1 h2
    · exact aux w' w S hw h h2 h1
  rw [sum_congr rfl hinner, ← sum_biUnion hdisj]
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [mem_filter, mem_powersetCard, mem_biUnion, hmemC, Colex.lt_iff_exists_filter_lt,
    mem_sdiff, subset_univ, true_and]
  constructor
  · rintro ⟨h1, w, ⟨hw, hwS⟩, h2⟩
    exact ⟨w, hw, h1, hwS, h2⟩
  · rintro ⟨w, hw, h1, hwS, h2⟩
    exact ⟨h1, w, ⟨hw, hwS⟩, h2⟩

theorem card_colexSets (n m : ℕ) : #(colexSets n m) = n.choose m := by
  simp [colexSets]

theorem colexSet_eq {m : ℕ} (i : Fin #(colexSets n m)) :
    colexSet n m i.val = ofColex ((colexSets n m).orderEmbOfFin rfl i) := by
  simp only [colexSet, i.2, ↓reduceDIte]

theorem colexSets_filter (T : Finset (Fin n)) (m : ℕ) :
    (colexSets n m).filter (· < toColex T) =
      ((powersetCard m univ).filter fun S => toColex S < toColex T).map toColex.toEmbedding := by
  unfold colexSets
  rw [filter_map]
  rfl

/-- **The first ranks are the sets below the threshold.** If `N` sets of size `m` are below `T`
in colex order, then the subsets of ranks `0, …, N − 1` are exactly those sets. -/
theorem sum_colexSet_prefix {M : Type*} [AddCommMonoid M] (T : Finset (Fin n)) (m : ℕ)
    (F : Finset (Fin n) → M) :
    ∑ r ∈ range #((powersetCard m univ).filter fun S => toColex S < toColex T),
        F (colexSet n m r) =
      ∑ S ∈ (powersetCard m univ).filter (fun S => toColex S < toColex T), F S := by
  have h := sum_prefix (colexSets n m) rfl (toColex T) (fun x => F (ofColex x))
    (fun r => F (colexSet n m r)) (fun i => by rw [colexSet_eq])
  rw [colexSets_filter, card_map, sum_map] at h
  exact h

theorem prefix_le_card (T : Finset (Fin n)) (m : ℕ) :
    #((powersetCard m univ).filter fun S => toColex S < toColex T) ≤ #(colexSets n m) := by
  rw [← card_map toColex.toEmbedding, ← colexSets_filter]
  exact card_filter_le _ _

theorem card_colexSet {m r : ℕ} (hr : r < #(colexSets n m)) : #(colexSet n m r) = m := by
  have h := colexSet_eq (n := n) (m := m) ⟨r, hr⟩
  have h2 := (colexSets n m).orderEmbOfFin_mem rfl ⟨r, hr⟩
  obtain ⟨S, hS, hS2⟩ := mem_map.mp
    (show _ ∈ map toColex.toEmbedding (powersetCard m univ) from h2)
  rw [h]
  rw [← hS2]
  exact (mem_powersetCard.mp hS).2

theorem colexSet_injOn (n m : ℕ) :
    Set.InjOn (colexSet n m) {r | r < #(colexSets n m)} := by
  intro r hr r' hr' h
  rw [colexSet_eq ⟨r, hr⟩, colexSet_eq ⟨r', hr'⟩] at h
  have := (colexSets n m).orderEmbOfFin rfl |>.injective (ofColex.injective h)
  exact congrArg Fin.val this

end Cylinders

