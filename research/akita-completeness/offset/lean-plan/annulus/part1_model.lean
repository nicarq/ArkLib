
/-! ## 5. The law of `poolMasks` -/

section Model

/-- The acceptance test of a candidate, as `poolMasks` writes it. -/
def accB (F : Filter) : Fin (2 ^ 130) → Bool := fun c => inRange31 c.val ∧ F.acc (mask31 c.val)

/-- An inner candidate: in range, with its mask in the inner level set `I`. -/
def InnC (c : Fin (2 ^ 130)) : Prop := inRange31 c.val ∧ Inner (mask31 c.val)

theorem accB_of_innC (F : Filter) (c : Fin (2 ^ 130)) (h : InnC c) : accB F c = true :=
  decide_eq_true ⟨h.1, F.inner _ h.2⟩

theorem poolMasks_eq (F : Filter) {n : ℕ} (W : ℕ) (pool : Fin n → Fin (2 ^ 130)) :
    poolMasks F W pool
      = (firstW W ((List.ofFn pool).filter (accB F))).map fun m r => mask31 (m r).val := by
  unfold poolMasks firstW accB
  split <;> rfl

theorem poolMasks_isSome (F : Filter) {n : ℕ} (W : ℕ) (pool : Fin n → Fin (2 ^ 130)) :
    (poolMasks F W pool).isSome ↔ (firstW W ((List.ofFn pool).filter (accB F))).isSome := by
  rw [poolMasks_eq, Option.isSome_map]

theorem poolMasks_inner_iff (F : Filter) {n : ℕ} (W : ℕ) (pool : Fin n → Fin (2 ^ 130))
    (Q : (Fin W → Fin 128 → ℤ) → Prop) :
    (∃ m, poolMasks F W pool = some m ∧ (∀ r, Inner (m r)) ∧ Q m)
      ↔ ∃ c, firstW W ((List.ofFn pool).filter (accB F)) = some c ∧ (∀ r, InnC (c r)) ∧
        Q fun r => mask31 (c r).val := by
  rw [poolMasks_eq]
  constructor
  · rintro ⟨m, hm, hI, hQ⟩
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hm
    refine ⟨c, hc, fun r => ⟨?_, hI r⟩, hQ⟩
    have hacc : accB F (c r) = true := firstW_mem (accB F) hc r
    exact (of_decide_eq_true hacc).1
  · rintro ⟨c, hc, hI, hQ⟩
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨c, hc, rfl⟩, fun r => (hI r).2, hQ⟩

/-- **Product law for `poolMasks`, row form** (PLAN.md leaf 28). For every filter of the model,
every pool length `n`, every `W` and every event `Q` of the `W` masks:
`Pr[poolMasks succeeds, all masks in I, Q] ≤ Pr[Q]` under `W` independent uniform inner
candidates. -/
theorem poolMasks_inner_le (F : Filter) (n W : ℕ) (Q : (Fin W → Fin 128 → ℤ) → Prop) :
    uPr (Fin n → Fin (2 ^ 130))
        (fun pool => ∃ m, poolMasks F W pool = some m ∧ (∀ r, Inner (m r)) ∧ Q m)
      ≤ uPr (Fin W → {c : Fin (2 ^ 130) // InnC c}) (fun c => Q fun r => mask31 (c r).1.val) := by
  have h := pool_inner_le (accB F) InnC (accB_of_innC F) n W fun c => Q fun r => mask31 (c r).val
  refine le_of_eq_of_le ?_ h
  exact uPr_congr fun pool => poolMasks_inner_iff F W pool Q

/-- **Product law for `poolMasks`, exact form.** -/
theorem poolMasks_inner_exact (F : Filter) (n W : ℕ) (Q : (Fin W → Fin 128 → ℤ) → Prop) :
    uPr (Fin n → Fin (2 ^ 130))
        (fun pool => ∃ m, poolMasks F W pool = some m ∧ (∀ r, Inner (m r)) ∧ Q m)
      * (cardP fun c => accB F c = true : ℝ) ^ W
      = uPr (Fin n → Fin (2 ^ 130)) (fun pool => (poolMasks F W pool).isSome)
        * (cardP InnC : ℝ) ^ W
        * uPr (Fin W → {c : Fin (2 ^ 130) // InnC c}) (fun c => Q fun r => mask31 (c r).1.val) := by
  have h := pool_inner_exact (accB F) InnC (accB_of_innC F) n W
    fun c => Q fun r => mask31 (c r).val
  have e1 : uPr (Fin n → Fin (2 ^ 130))
      (fun pool => ∃ m, poolMasks F W pool = some m ∧ (∀ r, Inner (m r)) ∧ Q m)
      = uPr (Fin n → Fin (2 ^ 130)) (fun pool =>
        ∃ c, firstW W ((List.ofFn pool).filter (accB F)) = some c ∧ (∀ r, InnC (c r)) ∧
          Q fun r => mask31 (c r).val) := by
    exact uPr_congr fun pool => poolMasks_inner_iff F W pool Q
  have e2 : uPr (Fin n → Fin (2 ^ 130)) (fun pool => (poolMasks F W pool).isSome)
      = uPr (Fin n → Fin (2 ^ 130))
        (fun pool => (firstW W ((List.ofFn pool).filter (accB F))).isSome) := by
    exact uPr_congr fun pool => by rw [poolMasks_isSome]
  rw [e1, e2]
  exact h

/-- The event `G_h` of `completeness.md` Section 2.3 for a pool of `n` candidates and `W` masks:
the pool succeeds and all `W` masks lie in `I`. -/
def G (F : Filter) {n : ℕ} (W : ℕ) (pool : Fin n → Fin (2 ^ 130)) : Prop :=
  ∃ m, poolMasks F W pool = some m ∧ ∀ r, Inner (m r)

/-- **`Pr[G_h^c] ≤ 1 − (1 − ε)(1 − η)^W`** from the pool run-out bound and the inner ratio. The
first hypothesis is the conclusion of `AkitaFilter.pool_runout_*` (the pools with fewer than `W`
accepted candidates); the second is the inner ratio on candidates. -/
theorem notG_le (F : Filter) (n W : ℕ) {ε η : ℝ} (hη : η ≤ 1)
    (ha : 0 < cardP fun c => accB F c = true)
    (hs : uPr (Fin n → Fin (2 ^ 130))
      (fun pool => #(univ.filter fun i => accB F (pool i) = true) < W) ≤ ε)
    (hr : (1 - η) * (cardP fun c => accB F c = true : ℝ) ≤ cardP InnC) :
    uPr (Fin n → Fin (2 ^ 130)) (fun pool => ¬ G F W pool) ≤ 1 - (1 - ε) * (1 - η) ^ W := by
  have hne : Nonempty (Fin (2 ^ 130)) := ⟨⟨0, by positivity⟩⟩
  have hs' : 1 - ε ≤ uPr (Fin n → Fin (2 ^ 130))
      fun pool => (firstW W ((List.ofFn pool).filter (accB F))).isSome := by
    have e : uPr (Fin n → Fin (2 ^ 130))
        (fun pool => #(univ.filter fun i => accB F (pool i) = true) < W)
        = 1 - uPr (Fin n → Fin (2 ^ 130))
          (fun pool => (firstW W ((List.ofFn pool).filter (accB F))).isSome) := by
      rw [← uPr_not]
      exact uPr_congr fun pool => by rw [success_iff, not_le]
    linarith
  have h := pool_notG_le (accB F) InnC (accB_of_innC F) n W hη ha hs' hr
  refine le_of_eq_of_le ?_ h
  refine uPr_congr fun pool => not_congr ?_
  have h1 := poolMasks_inner_iff F W pool fun _ => True
  simp only [and_true] at h1
  exact h1

theorem frac_aux {x T : ℕ} (h : x * 2 ^ 79 ≤ T) (hT : 0 < T) : (x : ℝ) / T ≤ 1 / 2 ^ 79 := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h' : (x : ℝ) * 2 ^ 79 ≤ T := by exact_mod_cast h
  rw [div_le_div_iff₀ hT' (by positivity)]
  linarith

theorem ratio_aux {a b : ℕ} (h : 99909 * a ≤ 100000 * b) :
    (1 - 91 / 100000 : ℝ) * a ≤ b := by
  have h' : (99909 : ℝ) * a ≤ 100000 * b := by exact_mod_cast h
  linarith

/-- **`Pr[G_h^c] ≤ 1 − g_k`** with the constants of `orbit.md`: `g_k = (1 − 2^-79)(1 − 0.00091)^k`.
The hypotheses are the conclusions of `AkitaFilter.pool_runout_*` and `AkitaFilter.inner_ratio`,
read on candidates. The second one rests on the unproved premise `AkitaFilter.AnnulusOne`. -/
theorem notG_le_orbit (F : Filter) (n W : ℕ)
    (ha : 0 < cardP fun c => accB F c = true)
    (hpool : (cardP fun pool : Fin n → Fin (2 ^ 130) =>
        #(univ.filter fun i => accB F (pool i) = true) < W) * 2 ^ 79
      ≤ Fintype.card (Fin n → Fin (2 ^ 130)))
    (hratio : 99909 * (cardP fun c => accB F c = true) ≤ 100000 * cardP InnC) :
    uPr (Fin n → Fin (2 ^ 130)) (fun pool => ¬ G F W pool)
      ≤ 1 - (1 - 1 / 2 ^ 79) * (1 - 91 / 100000) ^ W := by
  have hne : Nonempty (Fin (2 ^ 130)) := ⟨⟨0, by positivity⟩⟩
  refine notG_le F n W (by norm_num) ha ?_ (ratio_aux hratio)
  rw [uPr_eq]
  exact frac_aux hpool Fintype.card_pos


/-! ### Definitions of `Terminal.lean`, restated with identical text -/

@@TERMINAL@@

/-! ## 6. The predicate `MaskLaw` of `Terminal.lean` -/

/-- **Hypothesis (colex layout).** On in-range candidates `mask31` is a bijection onto the masks
of weight 31. Not proved in this folder: `Colex.lean` has the law of `mask31` on 129-bit
candidates, not this statement. -/
structure MaskBij : Prop where
  range : ∀ c : Fin (2 ^ 130), inRange31 c.val → Shell31 (mask31 c.val)
  inj : ∀ c c' : Fin (2 ^ 130), inRange31 c.val → inRange31 c'.val →
    mask31 c.val = mask31 c'.val → c = c'
  surj : ∀ m, Shell31 m → ∃ c : Fin (2 ^ 130), inRange31 c.val ∧ mask31 c.val = m

section MaskLaw

variable (hb : MaskBij) {I : Finset (Fin 128 → ℤ)} (hI : ∀ c, c ∈ I ↔ Shell31 c ∧ Inner c)
include hb hI

theorem card_innC : cardP InnC = #I := by
  rw [cardP_eq]
  refine card_bij (fun c _ => mask31 c.val) ?_ ?_ ?_
  · intro c hc
    have h := (mem_filter.mp hc).2
    exact (hI _).mpr ⟨hb.range c h.1, h.2⟩
  · intro c hc c' hc' h
    exact hb.inj c c' (mem_filter.mp hc).2.1 (mem_filter.mp hc').2.1 h
  · intro m hm
    obtain ⟨c, hc, rfl⟩ := hb.surj m ((hI m).mp hm).1
    exact ⟨c, mem_filter.mpr ⟨mem_univ _, hc, ((hI _).mp hm).2⟩, rfl⟩

theorem card_innC_tuples (W : ℕ) (A : (Fin W → Fin 128 → ℤ) → Prop) :
    cardP (fun c : Fin W → {c : Fin (2 ^ 130) // InnC c} => A fun r => mask31 (c r).1.val)
      = #((Fintype.piFinset fun _ : Fin W => I).filter A) := by
  rw [cardP_eq]
  refine card_bij (fun c _ r => mask31 (c r).1.val) ?_ ?_ ?_
  · intro c hc
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => ?_, (mem_filter.mp hc).2⟩
    exact (hI _).mpr ⟨hb.range _ (c r).2.1, (c r).2.2⟩
  · intro c _ c' _ h
    funext r
    exact Subtype.ext (hb.inj _ _ (c r).2.1 (c' r).2.1 (congrFun h r))
  · intro m hm
    have hm1 := Fintype.mem_piFinset.mp (mem_filter.mp hm).1
    choose f hf using fun r => hb.surj (m r) ((hI _).mp (hm1 r)).1
    have hfm : (fun r => mask31 (f r).val) = m := funext fun r => (hf r).2
    refine ⟨fun r => ⟨f r, (hf r).1, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, hfm⟩
    · rw [(hf r).2]
      exact ((hI _).mp (hm1 r)).2
    · show A fun r => mask31 (f r).val
      rw [hfm]
      exact (mem_filter.mp hm).2

/-- **`PoolLaw` from the product law.** For one filter: if the pool runs out with probability at
most `ε` and the inner candidates are at least a `1 − η` fraction of the accepted ones, then
`PoolLaw F I W n ((1 − ε)(1 − η)^W)`. -/
theorem poolLaw_of (hne : I.Nonempty) (F : Filter) (n W : ℕ) {ε η : ℝ} (hε : ε ≤ 1) (hη : η ≤ 1)
    (hs : uPr (Fin n → Fin (2 ^ 130))
      (fun pool => #(univ.filter fun i => accB F (pool i) = true) < W) ≤ ε)
    (hr : (1 - η) * (cardP fun c => accB F c = true : ℝ) ≤ cardP InnC) :
    PoolLaw F I W n ((1 - ε) * (1 - η) ^ W) := by
  intro A
  have hne' : Nonempty (Fin (2 ^ 130)) := ⟨⟨0, by positivity⟩⟩
  have hbI : cardP InnC = #I := card_innC hb hI
  have hbpos : 0 < cardP InnC := by rw [hbI]; exact hne.card_pos
  have ha : 0 < cardP fun c => accB F c = true :=
    lt_of_lt_of_le hbpos (cardP_mono (accB_of_innC F))
  have haR : (0 : ℝ) < (cardP fun c => accB F c = true : ℝ) := by exact_mod_cast ha
  have hs' : 1 - ε ≤ uPr (Fin n → Fin (2 ^ 130))
      fun pool => (firstW W ((List.ofFn pool).filter (accB F))).isSome := by
    have e : uPr (Fin n → Fin (2 ^ 130))
        (fun pool => #(univ.filter fun i => accB F (pool i) = true) < W)
        = 1 - uPr (Fin n → Fin (2 ^ 130))
          (fun pool => (firstW W ((List.ofFn pool).filter (accB F))).isSome) := by
      rw [← uPr_not]
      exact uPr_congr fun pool => by rw [success_iff, not_le]
    linarith
  have hev : uPr (Fin n → Fin (2 ^ 130))
      (fun a => ∃ m, poolMasks F W a = some m ∧ (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ A m)
      = uPr (Fin n → Fin (2 ^ 130)) (fun pool =>
        ∃ c, firstW W ((List.ofFn pool).filter (accB F)) = some c ∧ (∀ r, InnC (c r)) ∧
          A fun r => mask31 (c r).val) := by
    refine uPr_congr fun pool => ?_
    rw [← poolMasks_inner_iff F W pool A]
    refine exists_congr fun m => and_congr_right fun hm => and_congr_left fun _ => ?_
    rw [Fintype.mem_piFinset]
    constructor
    · exact fun h r => ((hI _).mp (h r)).2
    · intro h r
      refine (hI _).mpr ⟨?_, h r⟩
      rw [poolMasks_eq] at hm
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact hb.range _ (of_decide_eq_true (firstW_mem (accB F) hc r)).1
  have hcount := pool_inner_count (accB F) InnC (accB_of_innC F) n W
    fun c => A fun r => mask31 (c r).val
  rw [card_innC_tuples hb hI W A] at hcount
  rw [hev, ← hbI]
  set P := uPr (Fin n → Fin (2 ^ 130)) (fun pool =>
    ∃ c, firstW W ((List.ofFn pool).filter (accB F)) = some c ∧ (∀ r, InnC (c r)) ∧
      A fun r => mask31 (c r).val) with hP
  set S := uPr (Fin n → Fin (2 ^ 130))
    (fun pool => (firstW W ((List.ofFn pool).filter (accB F))).isSome) with hS
  set K : ℝ := (#((Fintype.piFinset fun _ : Fin W => I).filter A) : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpow : (1 - η) ^ W * (cardP fun c => accB F c = true : ℝ) ^ W ≤ (cardP InnC : ℝ) ^ W := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) haR.le) hr W
  have hapow : (0 : ℝ) < (cardP fun c => accB F c = true : ℝ) ^ W := pow_pos haR W
  have h1 : ((1 - ε) * (1 - η) ^ W * K) * (cardP fun c => accB F c = true : ℝ) ^ W
      ≤ ((cardP InnC : ℝ) ^ W * P) * (cardP fun c => accB F c = true : ℝ) ^ W := by
    calc ((1 - ε) * (1 - η) ^ W * K) * (cardP fun c => accB F c = true : ℝ) ^ W
        = ((1 - η) ^ W * (cardP fun c => accB F c = true : ℝ) ^ W) * ((1 - ε) * K) := by ring
      _ ≤ (cardP InnC : ℝ) ^ W * (S * K) :=
        mul_le_mul hpow (mul_le_mul_of_nonneg_right hs' hK0)
          (mul_nonneg (by linarith) hK0) (by positivity)
      _ = ((cardP InnC : ℝ) ^ W * P) * (cardP fun c => accB F c = true : ℝ) ^ W := by
        rw [← hcount]; ring
  exact le_of_mul_le_mul_right h1 hapow

end MaskLaw

theorem one_div_two_pow_le : (1 : ℝ) / 2 ^ 79 ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)

/-- **`MaskLaw` in the form `Terminal.lean` consumes**, with
`g = (1 − 1/2^79)(1 − 91/100000)^W`, from: the colex bijection; the inner set being nonempty and
isotropic (`AkitaFilter.alpha`, `innerSet_mean`, `innerSet_cross`, `innerSet_diag`); the pool
run-out bound (`AkitaFilter.pool_runout_*`); and the inner ratio (`AkitaFilter.inner_ratio`, which
rests on the unproved `AkitaFilter.AnnulusOne`). -/
theorem maskLaw_of (hb : MaskBij) {I : Finset (Fin 128 → ℤ)}
    (hI : ∀ c, c ∈ I ↔ Shell31 c ∧ Inner c) (hne : I.Nonempty) (hiso : Isotropic I) (n W : ℕ)
    (hpool : ∀ F : Filter, (cardP fun pool : Fin n → Fin (2 ^ 130) =>
        #(univ.filter fun i => accB F (pool i) = true) < W) * 2 ^ 79
      ≤ Fintype.card (Fin n → Fin (2 ^ 130)))
    (hratio : ∀ F : Filter, 99909 * (cardP fun c => accB F c = true) ≤ 100000 * cardP InnC) :
    MaskLaw W n ((1 - 1 / 2 ^ 79) * (1 - 91 / 100000) ^ W) := by
  have hne' : Nonempty (Fin (2 ^ 130)) := ⟨⟨0, by positivity⟩⟩
  refine ⟨I, hI, hne, hiso, fun F => ?_⟩
  refine poolLaw_of hb hI hne F n W one_div_two_pow_le (by norm_num) ?_ (ratio_aux (hratio F))
  rw [uPr_eq]
  exact frac_aux (hpool F) Fintype.card_pos

/-- The same with a general inner ratio `1 − η`, for use with a different annulus bound. -/
theorem maskLaw_of_eta (hb : MaskBij) {I : Finset (Fin 128 → ℤ)}
    (hI : ∀ c, c ∈ I ↔ Shell31 c ∧ Inner c) (hne : I.Nonempty) (hiso : Isotropic I) (n W : ℕ)
    {η : ℝ} (hη : η ≤ 1)
    (hpool : ∀ F : Filter, (cardP fun pool : Fin n → Fin (2 ^ 130) =>
        #(univ.filter fun i => accB F (pool i) = true) < W) * 2 ^ 79
      ≤ Fintype.card (Fin n → Fin (2 ^ 130)))
    (hratio : ∀ F : Filter, (1 - η) * (cardP fun c => accB F c = true : ℝ) ≤ cardP InnC) :
    MaskLaw W n ((1 - 1 / 2 ^ 79) * (1 - η) ^ W) := by
  have hne' : Nonempty (Fin (2 ^ 130)) := ⟨⟨0, by positivity⟩⟩
  refine ⟨I, hI, hne, hiso, fun F => ?_⟩
  refine poolLaw_of hb hI hne F n W one_div_two_pow_le hη ?_ (hratio F)
  rw [uPr_eq]
  exact frac_aux (hpool F) Fintype.card_pos

end Model

end AkitaAnnulus

#print axioms AkitaAnnulus.firstW_eq_some_iff
#print axioms AkitaAnnulus.card_event
#print axioms AkitaAnnulus.card_success
#print axioms AkitaAnnulus.success_iff
#print axioms AkitaAnnulus.pool_inner_exact
#print axioms AkitaAnnulus.pool_inner_le
#print axioms AkitaAnnulus.pool_G_eq
#print axioms AkitaAnnulus.pool_notG_le
#print axioms AkitaAnnulus.poolMasks_eq
#print axioms AkitaAnnulus.poolMasks_inner_le
#print axioms AkitaAnnulus.poolMasks_inner_exact
#print axioms AkitaAnnulus.notG_le
#print axioms AkitaAnnulus.notG_le_orbit
#print axioms AkitaAnnulus.pool_inner_count
#print axioms AkitaAnnulus.poolLaw_of
#print axioms AkitaAnnulus.maskLaw_of
#print axioms AkitaAnnulus.maskLaw_of_eta
