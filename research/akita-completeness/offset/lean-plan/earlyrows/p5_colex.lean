namespace EarlyRows

open AkitaOffset AkitaOffset.C1

/-! ### The colex law: the supports of rank below a given support are a disjoint union of
cylinders (`range.md` H1) -/

section ColexLaw

variable {n : ℕ}

/-- The supports of weight `w` below `As` in the colex order. -/
def below (w : ℕ) (As : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (powersetCard w univ).filter fun A => toColex A < toColex As

/-- `A` agrees with `As` above `m` and misses `m`. -/
def InCyl (As : Finset (Fin n)) (m : Fin n) (A : Finset (Fin n)) : Prop :=
  m ∉ A ∧ A.filter (m < ·) = As.filter (m < ·)

theorem lt_iff_cyl (As A : Finset (Fin n)) :
    toColex A < toColex As ↔ ∃ m ∈ As, InCyl As m A := by
  rw [Finset.Colex.lt_iff_exists_filter_lt]
  constructor
  · rintro ⟨m, hm, h⟩
    exact ⟨m, (mem_sdiff.mp hm).1, (mem_sdiff.mp hm).2, h⟩
  · rintro ⟨m, hm, h1, h2⟩
    exact ⟨m, mem_sdiff.mpr ⟨hm, h1⟩, h2⟩

theorem cyl_unique {As A : Finset (Fin n)} {m m' : Fin n} (hm : m ∈ As) (hm' : m' ∈ As)
    (h : InCyl As m A) (h' : InCyl As m' A) : m = m' := by
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · have h1 : m' ∈ As.filter (m < ·) := mem_filter.mpr ⟨hm', hlt⟩
    rw [← h.2] at h1
    exact absurd (mem_filter.mp h1).1 h'.1
  · exact heq
  · have h1 : m ∈ As.filter (m' < ·) := mem_filter.mpr ⟨hm, hgt⟩
    rw [← h'.2] at h1
    exact absurd (mem_filter.mp h1).1 h.1

/-- The free positions of the cylinder at `m`. -/
def freeOf (m : Fin n) : Finset (Fin n) := univ.filter fun i => i.val < m.val

theorem card_freeOf (m : Fin n) : #(freeOf m) = m.val := by
  unfold freeOf
  rw [Fin.card_filter_val_lt, min_eq_right m.isLt.le]

theorem card_fix_add {w : ℕ} {As : Finset (Fin n)} (hAs : #As = w) (m : Fin n) :
    #(As.filter (m < ·)) + #(As.filter (· ≤ m)) = w := by
  rw [← hAs, ← card_filter_add_card_filter_not (s := As) (fun x => m < x)]
  congr 2
  ext x
  simp only [mem_filter, not_lt]

/-- One cylinder: the supports that agree with `As` above `m` and miss `m` are the unions of the
fixed part with a subset of the positions below `m`. -/
theorem sum_cyl {M : Type*} [AddCommMonoid M] {w : ℕ} {As : Finset (Fin n)} (hAs : #As = w)
    (m : Fin n) (G : Finset (Fin n) → M) :
    ∑ A ∈ (powersetCard w univ).filter (InCyl As m), G A =
      ∑ B ∈ powersetCard #(As.filter (· ≤ m)) (freeOf m), G (As.filter (m < ·) ∪ B) := by
  symm
  have hc := card_fix_add hAs m
  refine sum_bij' (fun B _ => As.filter (m < ·) ∪ B) (fun A _ => A.filter (· < m)) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨hBs, hBc⟩ := mem_powersetCard.mp hB
    have hBlt : ∀ x ∈ B, x < m := fun x hx => (mem_filter.mp (hBs hx)).2
    have hdis : Disjoint (As.filter (m < ·)) B := by
      rw [disjoint_left]
      intro x hx hxB
      exact lt_asymm (mem_filter.mp hx).2 (hBlt x hxB)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_, ?_⟩
    · rw [card_union_of_disjoint hdis, hBc, hc]
    · intro hmem
      rcases mem_union.mp hmem with h | h
      · exact lt_irrefl _ (mem_filter.mp h).2
      · exact lt_irrefl _ (hBlt m h)
    · ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact h
        · exact absurd hx (lt_asymm (hBlt x h))
      · intro h
        exact ⟨Or.inl h, h.2⟩
  · intro A hA
    obtain ⟨hAp, hmA, hfix⟩ := mem_filter.mp hA
    have hAc := (mem_powersetCard.mp hAp).2
    refine mem_powersetCard.mpr ⟨fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, ?_⟩
    have h1 := card_filter_add_card_filter_not (s := A) (fun x => x < m)
    have h2 : A.filter (fun x => ¬ x < m) = As.filter (m < ·) := by
      rw [← hfix]
      ext x
      simp only [mem_filter, not_lt]
      constructor
      · rintro ⟨hx, hle⟩
        exact ⟨hx, lt_of_le_of_ne hle fun h => hmA (h ▸ hx)⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨hx, hlt.le⟩
    rw [h2, hAc] at h1
    omega
  · intro B hB
    obtain ⟨hBs, -⟩ := mem_powersetCard.mp hB
    have hBlt : ∀ x ∈ B, x < m := fun x hx => (mem_filter.mp (hBs hx)).2
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact absurd hx (lt_asymm h.2)
      · exact h
    · intro h
      exact ⟨Or.inr h, hBlt x h⟩
  · intro A hA
    obtain ⟨-, hmA, hfix⟩ := mem_filter.mp hA
    rw [← hfix]
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      rcases lt_trichotomy m x with h | h | h
      · exact Or.inl ⟨hx, h⟩
      · exact absurd (h ▸ hx) hmA
      · exact Or.inr ⟨hx, h⟩
  · intro B _
    rfl

/-- The cylinder decomposition of the supports below `As`. -/
theorem sum_below {M : Type*} [AddCommMonoid M] {w : ℕ} {As : Finset (Fin n)} (hAs : #As = w)
    (G : Finset (Fin n) → M) :
    ∑ A ∈ below w As, G A =
      ∑ m ∈ As, ∑ B ∈ powersetCard #(As.filter (· ≤ m)) (freeOf m), G (As.filter (m < ·) ∪ B) := by
  have h1 : ∀ A ∈ below w As, G A = ∑ m ∈ As, if InCyl As m A then G A else 0 := by
    intro A hA
    obtain ⟨m0, hm0, hc0⟩ := (lt_iff_cyl As A).mp (mem_filter.mp hA).2
    rw [sum_eq_single_of_mem m0 hm0]
    · simp only [hc0, ↓reduceIte]
    · intro m hm hne
      have : ¬ InCyl As m A := fun h => hne (cyl_unique hm hm0 h hc0)
      simp only [this, ↓reduceIte]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_filter, ← sum_cyl hAs m G]
  refine sum_congr ?_ fun _ _ => rfl
  ext A
  simp only [below, mem_filter]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, (lt_iff_cyl As A).mpr ⟨m, hm, h2⟩⟩, h2⟩

theorem card_below {w : ℕ} {As : Finset (Fin n)} (hAs : #As = w) :
    #(below w As) = ∑ m ∈ As, m.val.choose #(As.filter (· ≤ m)) := by
  rw [card_eq_sum_ones, sum_below hAs]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_const, card_powersetCard, card_freeOf, smul_eq_mul, mul_one]

/-- The supports of rank below the rank of `As` are the supports below `As`. -/
theorem sum_colexSet {M : Type*} [AddCommMonoid M] {w : ℕ} {As : Finset (Fin n)} (hAs : #As = w)
    (G : Finset (Fin n) → M) :
    ∑ r ∈ range #(below w As), G (colexSet n w r) = ∑ A ∈ below w As, G A := by
  set e := (colexSets n w).orderEmbOfFin rfl with he
  have hmemAs : toColex As ∈ colexSets n w :=
    mem_map.mpr ⟨As, mem_powersetCard.mpr ⟨subset_univ _, hAs⟩, rfl⟩
  obtain ⟨i0, hi0⟩ : ∃ i0, e i0 = toColex As := by
    have h := range_orderEmbOfFin (colexSets n w) rfl
    have h2 : toColex As ∈ Set.range e := by
      rw [he, h]
      exact hmemAs
    exact h2
  have himg : below w As = (Iio i0).image fun j => ofColex (e j) := by
    ext A
    simp only [below, mem_filter, mem_image, mem_Iio]
    constructor
    · rintro ⟨hA, hlt⟩
      have hA' : toColex A ∈ colexSets n w := mem_map.mpr ⟨A, hA, rfl⟩
      obtain ⟨j, hj⟩ : ∃ j, e j = toColex A := by
        have h := range_orderEmbOfFin (colexSets n w) rfl
        have h2 : toColex A ∈ Set.range e := by
          rw [he, h]
          exact hA'
        exact h2
      refine ⟨j, ?_, by rw [hj]; rfl⟩
      rw [← hj, ← hi0] at hlt
      exact e.lt_iff_lt.mp hlt
    · rintro ⟨j, hj, rfl⟩
      have hmem := orderEmbOfFin_mem (colexSets n w) rfl j
      obtain ⟨A', hA', hAe⟩ := mem_map.mp
        (show _ ∈ (powersetCard w (univ : Finset (Fin n))).map toColex.toEmbedding from hmem)
      refine ⟨?_, ?_⟩
      · rw [← he] at hAe
        rw [← hAe]
        exact hA'
      · rw [← hi0]
        exact e.lt_iff_lt.mpr hj
  have hinj : Function.Injective fun j => ofColex (e j) := fun a b h =>
    e.injective (ofColex.injective h)
  have hcard : #(below w As) = i0.val := by
    rw [himg, card_image_of_injective _ hinj, Fin.card_Iio]
  rw [hcard, himg, sum_image fun a _ b _ h => hinj h]
  symm
  refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    have hlt : j < i0 := mem_Iio.mp hj
    exact mem_range.mpr hlt
  · intro a _ b _ h
    exact Fin.ext h
  · intro r hr
    exact ⟨⟨r, (mem_range.mp hr).trans i0.isLt⟩, mem_Iio.mpr (mem_range.mp hr), rfl⟩
  · intro j _
    unfold colexSet
    rw [dite_eq_left_of_eq_true (eq_true j.isLt)]

end ColexLaw

end EarlyRows
