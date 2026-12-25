namespace AkitaOffset

namespace C1

/-! ## 3. The mask law of the exact filter -/

section Law

/-- The exact filter of the edited protocol: a mask is accepted iff it lies in the outer level
set `O = {ρ ≤ 13}`. -/
def outerFilter : Filter where
  acc := Outer
  inner c h k := (h k).le.trans (by norm_num)
  outer _ h := h

theorem uPr_bridge (α : Type) [Fintype α] (A : α → Prop) : AkitaAnnulus.uPr α A = uPr α A := rfl

/-- The acceptance test of a candidate, as `poolMasks` writes it. -/
def accB (F : Filter) : Fin (2 ^ 130) → Bool := fun c => inRange31 c.val ∧ F.acc (mask31 c.val)

theorem poolMasks_eq (F : Filter) {n : ℕ} (W : ℕ) (pool : Fin n → Fin (2 ^ 130)) :
    poolMasks F W pool
      = (AkitaAnnulus.firstW W ((List.ofFn pool).filter (accB F))).map
        fun m r => mask31 (m r).val := by
  unfold poolMasks AkitaAnnulus.firstW accB
  split <;> rfl

variable {F : Filter} {I : Finset (Fin 128 → ℤ)} (hI : ∀ c, c ∈ I ↔ Shell31 c ∧ F.acc c)
include hI

theorem mem_of_accB {c : Fin (2 ^ 130)} (h : accB F c = true) : mask31 c.val ∈ I :=
  (hI _).mpr ⟨maskBij.range c (of_decide_eq_true h).1, (of_decide_eq_true h).2⟩

/-- The accepted candidates are in bijection with the accepted masks. -/
theorem card_accB : AkitaAnnulus.cardP (fun c => accB F c = true) = #I := by
  rw [AkitaAnnulus.cardP_eq]
  refine card_bij (fun c _ => mask31 c.val) ?_ ?_ ?_
  · intro c hc
    exact mem_of_accB hI (mem_filter.mp hc).2
  · intro c hc c' hc' h
    exact maskBij.inj c c' (of_decide_eq_true (mem_filter.mp hc).2).1
      (of_decide_eq_true (mem_filter.mp hc').2).1 h
  · intro m hm
    obtain ⟨c, hc, rfl⟩ := maskBij.surj m ((hI m).mp hm).1
    exact ⟨c, mem_filter.mpr ⟨mem_univ _, decide_eq_true ⟨hc, ((hI _).mp hm).2⟩⟩, rfl⟩

/-- Tuples of accepted candidates are in bijection with tuples of accepted masks. The predicate
`i` is the accepted predicate, kept abstract so that the statement applies to the subtype that
`AkitaAnnulus.pool_inner_count` produces. -/
theorem card_accB_tuples (i : Fin (2 ^ 130) → Prop) (hi : ∀ c, i c ↔ accB F c = true) (W : ℕ)
    (A : (Fin W → Fin 128 → ℤ) → Prop) :
    AkitaAnnulus.cardP (fun c : Fin W → {c : Fin (2 ^ 130) // i c} => A fun r => mask31 (c r).1.val)
      = #((Fintype.piFinset fun _ : Fin W => I).filter A) := by
  rw [AkitaAnnulus.cardP_eq]
  refine card_bij (fun c _ r => mask31 (c r).1.val) ?_ ?_ ?_
  · intro c hc
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => mem_of_accB hI ((hi _).mp (c r).2),
      (mem_filter.mp hc).2⟩
  · intro c _ c' _ h
    funext r
    exact Subtype.ext (maskBij.inj _ _ (of_decide_eq_true ((hi _).mp (c r).2)).1
      (of_decide_eq_true ((hi _).mp (c' r).2)).1 (congrFun h r))
  · intro m hm
    have hm1 := Fintype.mem_piFinset.mp (mem_filter.mp hm).1
    choose f hf using fun r => maskBij.surj (m r) ((hI _).mp (hm1 r)).1
    have hfm : (fun r => mask31 (f r).val) = m := funext fun r => (hf r).2
    refine ⟨fun r => ⟨f r, (hi _).mpr (decide_eq_true ⟨(hf r).1, ?_⟩)⟩,
      mem_filter.mpr ⟨mem_univ _, ?_⟩, hfm⟩
    · rw [(hf r).2]
      exact ((hI _).mp (hm1 r)).2
    · show A fun r => mask31 (f r).val
      rw [hfm]
      exact (mem_filter.mp hm).2

/-- Every mask the filter selects lies in `I`: the event "all masks in `I`" is the event "the
pool gives `W` masks". -/
theorem poolMasks_mem {n W : ℕ} {a : Fin n → Fin (2 ^ 130)} {m : Fin W → Fin 128 → ℤ}
    (h : poolMasks F W a = some m) (r : Fin W) : m r ∈ I := by
  rw [poolMasks_eq] at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact mem_of_accB hI (AkitaAnnulus.firstW_mem _ hc r)

theorem poolMasks_event_iff {n : ℕ} (W : ℕ) (pool : Fin n → Fin (2 ^ 130))
    (A : (Fin W → Fin 128 → ℤ) → Prop) :
    (∃ m, poolMasks F W pool = some m ∧ (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ A m)
      ↔ ∃ c, AkitaAnnulus.firstW W ((List.ofFn pool).filter (accB F)) = some c ∧
        (∀ r, accB F (c r) = true) ∧ A fun r => mask31 (c r).val := by
  rw [poolMasks_eq]
  constructor
  · rintro ⟨m, hm, -, hA⟩
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hm
    exact ⟨c, hc, AkitaAnnulus.firstW_mem (accB F) hc, hA⟩
  · rintro ⟨c, hc, hacc, hA⟩
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨c, hc, rfl⟩,
      Fintype.mem_piFinset.mpr fun r => mem_of_accB hI (hacc r), hA⟩

/-- **The product law of the exact filter, exact form.** For a filter whose accepted masks are
exactly the finite set `I`: `Pr[the pool gives W masks m, and A(m)] · #I^W =
Pr[the pool gives W masks] · #{m ∈ I^W | A(m)}`. Given that the pool does not run out, the `W`
masks are independent and uniform on `I`. Every selected mask lies in `I`, so the event
"all masks in `I`" is the event "the pool gives `W` masks". -/
theorem poolMasks_exact (n W : ℕ) (A : (Fin W → Fin 128 → ℤ) → Prop) :
    uPr (Fin n → Fin (2 ^ 130))
        (fun a => ∃ m, poolMasks F W a = some m ∧ (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ A m)
      * (#I : ℝ) ^ W
      = uPr (Fin n → Fin (2 ^ 130)) (fun a => (poolMasks F W a).isSome)
        * #((Fintype.piFinset fun _ : Fin W => I).filter A) := by
  have h := AkitaAnnulus.pool_inner_count (accB F) (fun c => accB F c = true) (fun _ h => h) n W
    fun c => A fun r => mask31 (c r).val
  rw [card_accB_tuples hI (fun c => accB F c = true) (fun _ => Iff.rfl) W A, card_accB hI,
    uPr_bridge, uPr_bridge] at h
  have e1 : uPr (Fin n → Fin (2 ^ 130))
      (fun a => ∃ m, poolMasks F W a = some m ∧ (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ A m)
      = uPr (Fin n → Fin (2 ^ 130)) (fun pool =>
        ∃ c, AkitaAnnulus.firstW W ((List.ofFn pool).filter (accB F)) = some c ∧
          (∀ r, accB F (c r) = true) ∧ A fun r => mask31 (c r).val) :=
    uPr_congr fun pool => poolMasks_event_iff hI W pool A
  have e2 : uPr (Fin n → Fin (2 ^ 130)) (fun a => (poolMasks F W a).isSome)
      = uPr (Fin n → Fin (2 ^ 130))
        (fun pool => (AkitaAnnulus.firstW W ((List.ofFn pool).filter (accB F))).isSome) :=
    uPr_congr fun pool => by rw [poolMasks_eq, Option.isSome_map]
  rw [e1, e2]
  exact h

omit hI in
/-- The pool gives `W` masks iff at least `W` of its candidates are accepted. -/
theorem poolMasks_isSome_iff {n : ℕ} (W : ℕ) (pool : Fin n → Fin (2 ^ 130)) :
    (poolMasks F W pool).isSome ↔ W ≤ #(univ.filter fun i => accB F (pool i) = true) := by
  rw [poolMasks_eq, Option.isSome_map, AkitaAnnulus.success_iff]

/-- **Pool run-out.** If at least `accFloor` masks are accepted and the count of
`AkitaFilter.pool_runout_*` holds for `(n, W)`, the pool gives fewer than `W` masks with
probability at most `2^-79`. Out-of-range candidates are counted as rejected, as in
`poolMasks`. -/
theorem runout_le {n W : ℕ} (hfloor : AkitaFilter.accFloor ≤ #I)
    (hrun : ∀ Acc : Finset (Fin (2 ^ 130)), AkitaFilter.accFloor ≤ #Acc →
      #(AkitaFilter.poolFail Acc n W) * 2 ^ 79 ≤ Fintype.card (Fin (2 ^ 130)) ^ n) :
    uPr (Fin n → Fin (2 ^ 130)) (fun a => ¬ (poolMasks F W a).isSome) ≤ 1 / 2 ^ 79 := by
  set Acc : Finset (Fin (2 ^ 130)) := univ.filter fun c => accB F c = true with hAcc
  have hcA : #Acc = #I := by rw [hAcc, ← AkitaAnnulus.cardP_eq, card_accB hI]
  have h1 := hrun Acc (by rw [hcA]; exact hfloor)
  have hfail : AkitaAnnulus.cardP (fun a : Fin n → Fin (2 ^ 130) => ¬ (poolMasks F W a).isSome)
      = #(AkitaFilter.poolFail Acc n W) := by
    rw [AkitaAnnulus.cardP_eq]
    unfold AkitaFilter.poolFail
    refine congrArg card (Finset.ext fun a => ?_)
    simp only [mem_filter, mem_univ, true_and, poolMasks_isSome_iff W a, not_le, hAcc]
  have hT : Fintype.card (Fin n → Fin (2 ^ 130)) = Fintype.card (Fin (2 ^ 130)) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin n]
  have hTpos : (0 : ℝ) < Fintype.card (Fin n → Fin (2 ^ 130)) := by
    exact_mod_cast Fintype.card_pos
  rw [← uPr_bridge, AkitaAnnulus.uPr_eq, hfail, div_le_div_iff₀ hTpos (by positivity)]
  have h2 : (#(AkitaFilter.poolFail Acc n W) : ℝ) * 2 ^ 79
      ≤ Fintype.card (Fin n → Fin (2 ^ 130)) := by
    rw [hT]
    exact_mod_cast h1
  linarith

/-- **`PoolLaw` for a filter with accepted set `I`**, with constant `1 − 2^-79` and no inner
ratio: `(1 − 2^-79) · #{m ∈ I^W | A(m)} ≤ #I^W · Pr[the pool gives m ∈ I^W, and A(m)]`. -/
theorem poolLaw_exact {n W : ℕ} (hfloor : AkitaFilter.accFloor ≤ #I)
    (hrun : ∀ Acc : Finset (Fin (2 ^ 130)), AkitaFilter.accFloor ≤ #Acc →
      #(AkitaFilter.poolFail Acc n W) * 2 ^ 79 ≤ Fintype.card (Fin (2 ^ 130)) ^ n) :
    PoolLaw F I W n (1 - 1 / 2 ^ 79) := by
  intro A
  have hne' : Nonempty (Fin n → Fin (2 ^ 130)) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have hex := poolMasks_exact hI n W A
  have hrunout := runout_le hI hfloor hrun
  have hS : 1 - 1 / 2 ^ 79 ≤ uPr (Fin n → Fin (2 ^ 130)) (fun a => (poolMasks F W a).isSome) := by
    have hnot := AkitaAnnulus.uPr_not (Fin n → Fin (2 ^ 130)) fun a => (poolMasks F W a).isSome
    rw [uPr_bridge, uPr_bridge] at hnot
    linarith
  have hK : (0 : ℝ) ≤ #((Fintype.piFinset fun _ : Fin W => I).filter A) := by positivity
  calc (1 - 1 / 2 ^ 79) * (#((Fintype.piFinset fun _ : Fin W => I).filter A) : ℝ)
      ≤ uPr (Fin n → Fin (2 ^ 130)) (fun a => (poolMasks F W a).isSome)
        * #((Fintype.piFinset fun _ : Fin W => I).filter A) := mul_le_mul_of_nonneg_right hS hK
    _ = (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130)) (fun a =>
        ∃ m, poolMasks F W a = some m ∧ (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ A m) := by
      rw [← hex, mul_comm]

end Law

/-- **The sampling law of one attempt under the exact filter.** The accepted set
`O = {ρ ≤ 13}` of the shell is nonempty and isotropic, and one attempt with a pool of `n`
candidates gives `W` masks independent and uniform on `O` up to the factor `g`:
`g · #{m ∈ O^W | A(m)} ≤ #O^W · Pr[the pool gives m, and A(m)]` for every event `A`. This is
`MaskLaw` of `Terminal.lean` with `Outer` for `Inner` and the one filter `outerFilter`. -/
def MaskLawExact (W n : ℕ) (g : ℝ) : Prop :=
  ∃ I : Finset (Fin 128 → ℤ), (∀ c, c ∈ I ↔ Shell31 c ∧ Outer c) ∧ I.Nonempty ∧ Isotropic I ∧
    PoolLaw outerFilter I W n g

theorem card_cand : Fintype.card (Fin (2 ^ 130)) = 2 ^ 130 := Fintype.card_fin _

/-- **The mask law of the exact filter at L4**: pool of 172 candidates, 8 masks,
`g_8 = 1 − 2^-79`. No open hypothesis. -/
theorem maskLawExact_L4 : MaskLawExact 8 172 (1 - 1 / 2 ^ 79) :=
  ⟨outerMasks, mem_outerMasks, outerMasks_nonempty, outerMasks_isotropic,
    poolLaw_exact (F := outerFilter) mem_outerMasks accFloor_le_outerMasks
      fun Acc h => AkitaFilter.pool_runout_L4 card_cand Acc h⟩

/-- **The mask law of the exact filter at L5**: pool of 165 candidates, 7 masks,
`g_7 = 1 − 2^-79`. -/
theorem maskLawExact_L5 : MaskLawExact 7 165 (1 - 1 / 2 ^ 79) :=
  ⟨outerMasks, mem_outerMasks, outerMasks_nonempty, outerMasks_isotropic,
    poolLaw_exact (F := outerFilter) mem_outerMasks accFloor_le_outerMasks
      fun Acc h => AkitaFilter.pool_runout_L5 card_cand Acc h⟩

/-- **The mask law of the exact filter at T**: pool of 151 candidates, 5 masks,
`g_5 = 1 − 2^-79`. -/
theorem maskLawExact_T : MaskLawExact 5 151 (1 - 1 / 2 ^ 79) :=
  ⟨outerMasks, mem_outerMasks, outerMasks_nonempty, outerMasks_isotropic,
    poolLaw_exact (F := outerFilter) mem_outerMasks accFloor_le_outerMasks
      fun Acc h => AkitaFilter.pool_runout_T card_cand Acc h⟩

/-- The exact product law at the three levels, as an identity: with `O` the accepted set,
`Pr[the pool gives m, and A(m)] · #O^W = Pr[the pool gives W masks] · #{m ∈ O^W | A(m)}`. -/
theorem poolMasks_outer_exact (n W : ℕ) (A : (Fin W → Fin 128 → ℤ) → Prop) :
    uPr (Fin n → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks outerFilter W a = some m ∧
        (m ∈ Fintype.piFinset fun _ : Fin W => outerMasks) ∧ A m) * (#outerMasks : ℝ) ^ W
      = uPr (Fin n → Fin (2 ^ 130)) (fun a => (poolMasks outerFilter W a).isSome)
        * #((Fintype.piFinset fun _ : Fin W => outerMasks).filter A) :=
  poolMasks_exact (F := outerFilter) mem_outerMasks n W A

/-- The three run-out bounds for the exact filter: the pool gives fewer than `W` masks with
probability at most `2^-79`. -/
theorem runout_outer :
    uPr (Fin 172 → Fin (2 ^ 130)) (fun a => ¬ (poolMasks outerFilter 8 a).isSome) ≤ 1 / 2 ^ 79 ∧
    uPr (Fin 165 → Fin (2 ^ 130)) (fun a => ¬ (poolMasks outerFilter 7 a).isSome) ≤ 1 / 2 ^ 79 ∧
    uPr (Fin 151 → Fin (2 ^ 130)) (fun a => ¬ (poolMasks outerFilter 5 a).isSome) ≤ 1 / 2 ^ 79 :=
  ⟨runout_le (F := outerFilter) mem_outerMasks accFloor_le_outerMasks
      fun Acc h => AkitaFilter.pool_runout_L4 card_cand Acc h,
    runout_le (F := outerFilter) mem_outerMasks accFloor_le_outerMasks
      fun Acc h => AkitaFilter.pool_runout_L5 card_cand Acc h,
    runout_le (F := outerFilter) mem_outerMasks accFloor_le_outerMasks
      fun Acc h => AkitaFilter.pool_runout_T card_cand Acc h⟩

end C1

end AkitaOffset
