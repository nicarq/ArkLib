section First

/-- The threshold set: the support of colex rank `2^98`, largest position first. Its first 30
entries are the free ranges `a` of the cylinders `cyls`. -/
def thr : List (Fin 128) := [126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64,
  54, 53, 51, 49, 45, 44, 41, 36, 34, 25, 20, 17, 8, 4, 0]

theorem thr_eq : thr = cyls.map (fun c => Fin.ofNat 128 c.a) ++ [0] := by decide

theorem thr_nodup : thr.Nodup := by decide

theorem card_thr : #thr.toFinset = 31 := by
  rw [List.toFinset_card_of_nodup thr_nodup]
  rfl

theorem cyls_a_lt : ∀ c ∈ cyls, c.a < 128 := by decide

theorem cyls_fixed : ∀ c ∈ cyls, ∀ i : Fin 128, (i ∈ thr ∧ c.a < i.val) ↔ i.val ∈ c.fx := by
  decide +kernel

theorem cyls_card_fixed : ∀ c ∈ cyls, #c.fixed + c.kk = 31 := by decide +kernel

theorem thr_above_zero : #(thr.toFinset.filter ((0 : Fin 128) < ·)) = 30 := by decide +kernel

/-- The cylinders of the threshold set `thr` are the cylinders `cyls`. -/
theorem thr_sum {M : Type*} [AddCommMonoid M] (F : Finset (Fin 128) → M) :
    ∑ w ∈ thr.toFinset, ∑ A ∈ powersetCard (31 - #(thr.toFinset.filter (w < ·)))
        (univ.filter (· < w)), F (thr.toFinset.filter (w < ·) ∪ A) =
      (cyls.map fun c => ∑ A ∈ c.free.powersetCard c.kk, F (c.fixed ∪ A)).sum := by
  rw [List.sum_toFinset _ thr_nodup, thr_eq, List.map_append, List.sum_append, List.map_map,
    ← thr_eq]
  have hzero : (univ.filter (· < (0 : Fin 128))) = ∅ := by
    ext x
    simp
  have hlast : ([(0 : Fin 128)].map fun w => ∑ A ∈ powersetCard
      (31 - #(thr.toFinset.filter (w < ·))) (univ.filter (· < w)),
      F (thr.toFinset.filter (w < ·) ∪ A)).sum = 0 := by
    rw [List.map_singleton, List.sum_singleton, thr_above_zero, hzero]
    rfl
  rw [hlast, add_zero]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  have hval : (Fin.ofNat 128 c.a).val = c.a := by
    rw [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (cyls_a_lt c hc)
  have hfix : thr.toFinset.filter (Fin.ofNat 128 c.a < ·) = c.fixed := by
    ext i
    rw [mem_filter, List.mem_toFinset, Fin.lt_def, hval, cyls_fixed c hc i]
    simp [Cyl.fixed]
  have hfree : univ.filter (· < Fin.ofNat 128 c.a) = c.free := by
    ext i
    unfold Cyl.free
    rw [mem_filter, mem_filter, Fin.lt_def, hval]
  have hk : 31 - #c.fixed = c.kk := by
    have := cyls_card_fixed c hc
    omega
  simp only [Function.comp_apply]
  rw [hfix, hfree, hk]

theorem card_free : ∀ c ∈ cyls, #c.free = c.a := by
  intro c hc
  have h : c.free = Iio (⟨c.a, cyls_a_lt c hc⟩ : Fin 128) := by
    ext i
    simp [Cyl.free, Fin.lt_def]
  exact (congrArg card h).trans (Fin.card_Iio _)

/-- The cylinder sizes: `Σ C(a, kk) = 2^98`. -/
theorem cyls_total : (cyls.map fun c => c.a.choose c.kk).sum = 2 ^ 98 := by
  have h : (cyls.map fun c => c.a.descFactorial c.kk / c.kk.factorial).sum = 2 ^ 98 := by
    decide +kernel
  rw [← h]
  exact congrArg List.sum
    (List.map_congr_left fun c _ => Nat.choose_eq_descFactorial_div_factorial _ _)

/-- Exactly `2^98` supports of weight 31 are below the threshold set. -/
theorem card_below_thr :
    #((powersetCard 31 (univ : Finset (Fin 128))).filter
      fun S => toColex S < toColex thr.toFinset) = 2 ^ 98 := by
  rw [card_eq_sum_ones, sum_colex_lt thr.toFinset 31 card_thr, thr_sum fun _ => 1, ← cyls_total]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  rw [← card_eq_sum_ones, card_powersetCard, card_free c hc]

/-- **`range.md` H2, the support law.** The supports of the first `2^98` colexicographic ranks of
the 31-subsets of 128 positions, each counted once, are the supports of the 30 cylinders `cyls`:
the fixed positions of a cylinder and a `kk`-subset of its free positions. -/
theorem colex_first_ranks {M : Type*} [AddCommMonoid M] (F : Finset (Fin 128) → M) :
    ∑ r ∈ range (2 ^ 98), F (colexSet 128 31 r) =
      (cyls.map fun c => ∑ A ∈ c.free.powersetCard c.kk, F (c.fixed ∪ A)).sum := by
  rw [← thr_sum, ← sum_colex_lt thr.toFinset 31 card_thr, ← sum_colexSet_prefix, card_below_thr]

/-- The uniform law on the first `2^98` ranks is the support law `TopRows.suppE`. -/
theorem colex_first_ranks_suppE (F : Finset (Fin 128) → ℝ) :
    (∑ r ∈ range (2 ^ 98), F (colexSet 128 31 r)) / 2 ^ 98 = suppE F := by
  rw [colex_first_ranks]
  rfl

/-- Every 98-bit rank is the rank of a support. -/
theorem rank_lt (r : ℕ) (hr : r < 2 ^ 98) : r < #(colexSets 128 31) :=
  hr.trans_le (card_below_thr ▸ prefix_le_card thr.toFinset 31)

/-- The supports of distinct ranks below `2^98` are distinct. -/
theorem colexSet_injOn_first : Set.InjOn (colexSet 128 31) {r | r < 2 ^ 98} :=
  (colexSet_injOn 128 31).mono fun r hr => rank_lt r hr

/-- The cylinders are pairwise disjoint and each lists a support once: a set is
`c.fixed ∪ A` for at most one cylinder `c` and one `A`. -/
theorem cyl_multiplicity_le_one (S : Finset (Fin 128)) :
    (cyls.map fun c => ∑ A ∈ c.free.powersetCard c.kk, if c.fixed ∪ A = S then 1 else 0).sum
      ≤ 1 := by
  rw [← colex_first_ranks fun B => if B = S then 1 else 0, ← card_filter, card_le_one]
  intro a ha b hb
  rw [mem_filter, mem_range] at ha hb
  exact colexSet_injOn_first ha.1 hb.1 (ha.2.trans hb.2.symm)

/-- A set is the support of a rank below `2^98` exactly when it lies in a cylinder. -/
theorem mem_first_ranks_iff (S : Finset (Fin 128)) :
    (∃ r < 2 ^ 98, colexSet 128 31 r = S) ↔
      ∃ c ∈ cyls, ∃ A ∈ c.free.powersetCard c.kk, c.fixed ∪ A = S := by
  have h := colex_first_ranks fun B => if B = S then 1 else 0
  constructor
  · rintro ⟨r, hr, hS⟩
    by_contra hne
    have h0 : (cyls.map fun c => ∑ A ∈ c.free.powersetCard c.kk,
        if c.fixed ∪ A = S then 1 else 0).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact sum_eq_zero fun A hA => by
        have hAS : ¬ c.fixed ∪ A = S := fun hAS => hne ⟨c, hc, A, hA, hAS⟩
        simp [hAS]
    rw [h0, ← card_filter, card_eq_zero] at h
    exact notMem_empty r (h ▸ mem_filter.mpr ⟨mem_range.mpr hr, hS⟩)
  · rintro ⟨c, hc, A, hA, hS⟩
    by_contra hne
    have h0 : ∑ r ∈ range (2 ^ 98), (if colexSet 128 31 r = S then 1 else 0) = 0 :=
      sum_eq_zero fun r hr => by
        have hrS : ¬ colexSet 128 31 r = S := fun hrS => hne ⟨r, mem_range.mp hr, hrS⟩
        simp [hrS]
    rw [h0] at h
    have h1 := List.sum_eq_zero_iff.mp h.symm _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have h2 := (sum_eq_zero_iff.mp h1) A hA
    simp [hS] at h2

end First

