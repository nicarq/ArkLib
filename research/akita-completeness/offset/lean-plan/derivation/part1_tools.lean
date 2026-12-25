/-! ## Lemma 1.1, tools: adaptive reads of a uniform table

`fibre_adaptive` is lazy sampling on an eager table: a reader that makes its reads at keys that
depend only on earlier answers, and whose keys are pairwise distinct for the answer vector `w`,
sees `w` on exactly `card (K → V) / card (ι → V)` tables. `uPr_comp_good` and
`uPr_comp_le_good` turn this count into statements about probabilities. -/

theorem Bal.card_mul {α β : Type} [Fintype α] [Fintype β] {f : α → β} (hf : Bal f) (y : β) :
    #(univ.filter fun x => f x = y) * Fintype.card β = Fintype.card α := by
  obtain ⟨c, _, h⟩ := hf
  have h0 := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) fun x _ => mem_univ _
  simp only [h, sum_const, card_univ, smul_eq_mul] at h0
  rw [h y, h0, mul_comm]

theorem uPr_not {α : Type} [Fintype α] [Nonempty α] (A : α → Prop) :
    uPr α (fun a => ¬ A a) = 1 - uPr α A := by
  rw [← unif_Pr, ← unif_Pr, Chain.FinProb.Pr_not]

/-- If every point of `G` has a fibre of the balanced size under `R`, then an event inside `G`
has the same probability before and after `R`. -/
theorem uPr_comp_good {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] {R : α → β}
    {G : β → Prop}
    (hG : ∀ y, G y → #(univ.filter fun x => R x = y) * Fintype.card β = Fintype.card α)
    (C : β → Prop) (hC : ∀ y, C y → G y) : uPr α (fun x => C (R x)) = uPr β C := by
  have h0 := card_eq_sum_card_fiberwise (f := R) (s := univ.filter fun x => C (R x))
    (t := univ.filter C) fun x hx => by simpa using hx
  have h3 : ∀ y ∈ univ.filter C,
      #((univ.filter fun x => C (R x)).filter fun x => R x = y)
        = #(univ.filter fun x => R x = y) := by
    intro y hy
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    constructor
    · exact fun hx => hx.2
    · intro hx
      exact ⟨by rw [hx]; exact hy, hx⟩
  have key : #(univ.filter fun x => C (R x)) * Fintype.card β
      = #(univ.filter C) * Fintype.card α := by
    rw [h0, sum_congr rfl h3, sum_mul,
      sum_congr rfl fun y hy => hG y (hC y (by simpa using hy)), sum_const, smul_eq_mul]
  rw [uPr_def, uPr_def, div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Fintype.card_ne_zero)]
  exact_mod_cast key

/-- The one-sided form: an event after `R` costs at most its probability under the uniform law
plus the probability, under the uniform law, of leaving `G`. -/
theorem uPr_comp_le_good {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {R : α → β} {G : β → Prop}
    (hG : ∀ y, G y → #(univ.filter fun x => R x = y) * Fintype.card β = Fintype.card α)
    (A : β → Prop) : uPr α (fun x => A (R x)) ≤ uPr β A + uPr β (fun y => ¬ G y) := by
  have h1 : uPr α (fun x => A (R x))
      ≤ uPr α (fun x => A (R x) ∧ G (R x)) + uPr α (fun x => ¬ G (R x)) :=
    uPr_le_add_of_imp fun x hx => by
      by_cases hg : G (R x)
      · exact Or.inl ⟨hx, hg⟩
      · exact Or.inr hg
  have h2 : uPr α (fun x => A (R x) ∧ G (R x)) = uPr β (fun y => A y ∧ G y) :=
    uPr_comp_good hG (fun y => A y ∧ G y) fun y hy => hy.2
  have h3 : uPr α (fun x => G (R x)) = uPr β G := uPr_comp_good hG G fun y hy => hy
  have h4 : uPr β (fun y => A y ∧ G y) ≤ uPr β A := uPr_mono fun y hy => hy.1
  have h5 : uPr α (fun x => ¬ G (R x)) = uPr β (fun y => ¬ G y) := by
    rw [uPr_not (fun x => G (R x)), h3, uPr_not G]
  linarith

/-- `uPr_comp_le_good` for a table read by a map that depends on a parameter. -/
theorem uPr_param_le_good {π T β : Type} [Fintype π] [Fintype T] [Fintype β] [Nonempty π]
    [Nonempty T] [Nonempty β] (R : π → T → β) (G : π → β → Prop)
    (hG : ∀ p y, G p y → #(univ.filter fun F => R p F = y) * Fintype.card β = Fintype.card T)
    (A : π × β → Prop) :
    uPr (π × T) (fun x => A (x.1, R x.1 x.2))
      ≤ uPr (π × β) A + uPr (π × β) (fun y => ¬ G y.1 y.2) := by
  refine uPr_comp_le_good (R := fun x : π × T => (x.1, R x.1 x.2))
    (G := fun y : π × β => G y.1 y.2) ?_ A
  rintro ⟨p0, y0⟩ hy
  have h : ∀ S : Finset (π × T), (∀ x, x ∈ S ↔ (x.1, R x.1 x.2) = (p0, y0)) →
      #S = #(univ.filter fun F => R p0 F = y0) := by
    intro S hS
    have h1 : S = ({p0} : Finset π) ×ˢ (univ.filter fun F => R p0 F = y0) := by
      ext ⟨p, F⟩
      rw [hS]
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        subst h1
        exact ⟨rfl, h2⟩
      · rintro ⟨h1, h2⟩
        subst h1
        exact ⟨rfl, h2⟩
    rw [h1, card_product, card_singleton, one_mul]
  rw [h _ fun x => by simp, Fintype.card_prod, Fintype.card_prod, ← hG p0 y0 hy]
  ring

/-- Reading a table at the points of an injective family is balanced. -/
theorem bal_comp_inj {K ι V : Type} [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    [Fintype V] [Nonempty V]
    (e : ι → K) (he : Function.Injective e) : Bal (fun F : K → V => fun i => F (e i)) := by
  let E1 : ι ⊕ ↥(Set.range e)ᶜ ≃ K :=
    (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range e))
  let E : (K → V) ≃ (ι → V) × (↥(Set.range e)ᶜ → V) :=
    (Equiv.arrowCongr E1.symm (Equiv.refl V)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have h : (fun F : K → V => fun i => F (e i)) = fun F => (E F).1 := by
    funext F i
    simp [E, E1, Equiv.sumArrowEquivProdArrow]
  rw [h]
  exact (bal_fst (α := ι → V) (β := ↥(Set.range e)ᶜ → V)).comp (bal_equiv E)

/-- **Lazy sampling on an eager table.** `R F` is the vector of answers that a reader gets from
the table `F` when read `i` is made at the key `k i w`, a function of the answers `w` of reads
of smaller rank. If the keys are pairwise distinct for `w`, the number of tables on which the
reader sees `w` is the balanced one. -/
theorem fibre_adaptive {K V ι : Type} [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    [Fintype ι] [DecidableEq ι]
    (R : (K → V) → ι → V) (k : ι → (ι → V) → K) (rank : ι → ℕ)
    (hR : ∀ F i, R F i = F (k i (R F)))
    (hk : ∀ i w w', (∀ j, rank j < rank i → w j = w' j) → k i w = k i w')
    (w : ι → V) (hw : Function.Injective fun i => k i w) :
    #(univ.filter fun F => R F = w) * Fintype.card (ι → V) = Fintype.card (K → V) := by
  have heq : ∀ F, R F = w ↔ (fun i => F (k i w)) = w := by
    intro F
    constructor
    · intro h
      funext i
      have h1 := hR F i
      rw [h] at h1
      exact h1.symm
    · intro h
      have h1 : ∀ n i, rank i < n → R F i = w i := by
        intro n
        induction n with
        | zero => intro i hi; omega
        | succ n ih =>
          intro i hi
          rw [hR F i, hk i (R F) w fun j hj => ih j (by omega)]
          exact congrFun h i
      funext i
      exact h1 (rank i + 1) i (Nat.lt_succ_self _)
  simp only [heq]
  convert (bal_comp_inj (fun i => k i w) hw).card_mul w

/-- A map that acts on every coordinate by one balanced map is balanced. -/
theorem bal_pi {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] {φ : α → β}
    (h : Bal φ) :
    Bal (fun (u : ι → α) => fun i => φ (u i)) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c ^ Fintype.card ι, pow_pos hc _, fun y => ?_⟩
  have h1 : (univ.filter fun u : ι → α => (fun i => φ (u i)) = y)
      = Fintype.piFinset fun i => univ.filter fun a => φ a = y i := by
    ext u
    simp [funext_iff, Fintype.mem_piFinset]
  have h2 : #(Fintype.piFinset fun i => univ.filter fun a => φ a = y i) = c ^ Fintype.card ι := by
    rw [Fintype.card_piFinset]
    simp [h]
  rw [← h2, ← h1]
  congr!

/-- A derivation whose value at `i` reads only values of smaller rank reaches its fixed point
after as many passes as there are ranks. -/
theorem iterate_fix {ι Z : Type} (step : (ι → Z) → ι → Z) (rk : ι → ℕ)
    (hstep : ∀ v v' i, (∀ j, rk j < rk i → v j = v' j) → step v i = step v' i)
    (n : ℕ) (hn : ∀ i, rk i < n) (v0 : ι → Z) : step (step^[n] v0) = step^[n] v0 := by
  have claim : ∀ t i, rk i < t → step^[t + 1] v0 i = step^[t] v0 i := by
    intro t
    induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      intro i hi
      have e1 : step^[t + 1 + 1] v0 = step (step^[t + 1] v0) :=
        Function.iterate_succ_apply' step (t + 1) v0
      have e2 : step^[t + 1] v0 = step (step^[t] v0) := Function.iterate_succ_apply' step t v0
      rw [e1]
      conv_rhs => rw [e2]
      exact hstep _ _ i fun j hj => ih j (by omega)
  funext i
  have h := claim n i (hn i)
  rw [Function.iterate_succ_apply'] at h
  exact h

/-! ## The side digest chain and its collisions -/

/-- The side digest of an absorbed prefix (`soundness-final.md` E0). `Hs none` is the answer at
the creation input `T_SIDE`, and `Hs (some (d, m))` is the answer at the step input
`T_SIDE ‖ d ‖ LE64(|m|) ‖ m`. -/
def dig {Dg Msg : Type} (Hs : Option (Dg × Msg) → Dg) (π : List Msg) : Dg :=
  π.foldl (fun d m => Hs (some (d, m))) (Hs none)

theorem dig_concat {Dg Msg : Type} (Hs : Option (Dg × Msg) → Dg) (π : List Msg) (m : Msg) :
    dig Hs (π ++ [m]) = Hs (some (dig Hs π, m)) := by
  simp [dig, List.foldl_append]

/-- All prefixes of the lists of `S`: the prefixes whose digests a run computes on the way to
the digests of the lists of `S`. -/
def prefixClosure {Msg : Type} (S : Finset (List Msg)) : Finset (List Msg) :=
  S.biUnion fun π => π.inits.toFinset

theorem mem_prefixClosure {Msg : Type} {S : Finset (List Msg)} {ρ : List Msg} :
    ρ ∈ prefixClosure S ↔ ∃ π ∈ S, ρ <+: π := by
  simp [prefixClosure, List.mem_inits]

theorem self_mem_prefixClosure {Msg : Type} {S : Finset (List Msg)} {π : List Msg} (h : π ∈ S) :
    π ∈ prefixClosure S :=
  mem_prefixClosure.2 ⟨π, h, List.prefix_rfl⟩

theorem dropLast_mem_prefixClosure {Msg : Type} {S : Finset (List Msg)} {π : List Msg}
    (h : π ∈ prefixClosure S) : π.dropLast ∈ prefixClosure S := by
  obtain ⟨ρ, hρ, hp⟩ := mem_prefixClosure.1 h
  exact mem_prefixClosure.2 ⟨ρ, hρ, (List.dropLast_prefix π).trans hp⟩

/-- The birthday bound: a uniform family of `n` values of `D` has two equal members with
probability at most `n² / (2 |D|)`. -/
theorem uPr_not_injective_le {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [Nonempty D] :
    uPr (ι → D) (fun v => ¬ Function.Injective v)
      ≤ (Fintype.card ι : ℝ) ^ 2 / (2 * Fintype.card D) := by
  let e := Fintype.equivFin ι
  let P : Type := {p : Fin (Fintype.card ι) × Fin (Fintype.card ι) // p.1 < p.2}
  have hex : ∀ v : ι → D, ¬ Function.Injective v →
      ∃ p : P, v (e.symm p.1.1) = v (e.symm p.1.2) := by
    intro v hv
    simp only [Function.Injective, not_forall] at hv
    obtain ⟨a, b, hab, hne⟩ := hv
    have hne' : e a ≠ e b := fun h => hne (e.injective h)
    rcases lt_or_gt_of_ne hne' with h | h
    · exact ⟨⟨(e a, e b), h⟩, by simpa using hab⟩
    · exact ⟨⟨(e b, e a), h⟩, by simpa using hab.symm⟩
  have h1 : uPr (ι → D) (fun v => ¬ Function.Injective v)
      ≤ ∑ p : P, uPr (ι → D) (fun v => v (e.symm p.1.1) = v (e.symm p.1.2)) :=
    (uPr_mono hex).trans (uPr_exists_le _)
  have h2 : ∀ p : P,
      uPr (ι → D) (fun v => v (e.symm p.1.1) = v (e.symm p.1.2)) ≤ 1 / Fintype.card D := by
    intro p
    have hne : e.symm p.1.2 ≠ e.symm p.1.1 := fun h => (ne_of_gt p.2) (e.symm.injective h)
    refine le_of_eq_of_le ((bal_eval2 (W := fun _ : ι => D) (e.symm p.1.1) (e.symm p.1.2)
      hne).uPr (fun x : D × D => x.1 = x.2)) ?_
    refine uPr_prod_le (A := fun x : D × D => x.1 = x.2) fun a => ?_
    rw [uPr_def]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h3 : #(univ.filter fun b : D => a = b) ≤ 1 :=
      card_le_one.2 fun x hx y hy => by
        simp only [mem_filter, mem_univ, true_and] at hx hy
        rw [← hx, ← hy]
    exact_mod_cast h3
  have hP : 2 * Fintype.card P ≤ Fintype.card ι ^ 2 := by
    have c1 : Fintype.card P
        = #(univ.filter fun p : Fin (Fintype.card ι) × Fin (Fintype.card ι) => p.1 < p.2) :=
      Fintype.card_subtype _
    have c2 : #(univ.filter fun p : Fin (Fintype.card ι) × Fin (Fintype.card ι) => p.1 < p.2)
        = #(univ.filter fun p : Fin (Fintype.card ι) × Fin (Fintype.card ι) => p.2 < p.1) :=
      Finset.card_equiv (Equiv.prodComm _ _) (by simp)
    have c3 : #(univ.filter fun p : Fin (Fintype.card ι) × Fin (Fintype.card ι) => p.2 < p.1)
        ≤ #(univ.filter fun p : Fin (Fintype.card ι) × Fin (Fintype.card ι) => ¬ p.1 < p.2) :=
      card_le_card fun p hp => by
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact not_lt.2 hp.le
    have c4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (Fintype.card ι) ×
      Fin (Fintype.card ι)))) (fun p => p.1 < p.2)
    have c5 : #(univ : Finset (Fin (Fintype.card ι) × Fin (Fintype.card ι)))
        = Fintype.card ι ^ 2 := by
      simp [sq]
    omega
  have h4 : (Fintype.card P : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 := by
    have : (2 * Fintype.card P : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by exact_mod_cast hP
    linarith
  calc uPr (ι → D) (fun v => ¬ Function.Injective v)
      ≤ ∑ _p : P, (1 / Fintype.card D : ℝ) := h1.trans (sum_le_sum fun p _ => h2 p)
    _ = Fintype.card P * (1 / Fintype.card D : ℝ) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card ι : ℝ) ^ 2 / 2 * (1 / Fintype.card D : ℝ) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (Fintype.card ι : ℝ) ^ 2 / (2 * Fintype.card D) := by ring

/-- **Digest collisions (`completeness-final.md` Lemma 1.1, step 1).** For a uniformly random
`H_side`, the side digest fails to be injective on a set of prefixes that is closed under
removing the last message with probability at most `|T|² / (2 |Dg|)`. -/
theorem dig_collision_le {Dg Msg : Type} [Fintype Dg] [DecidableEq Dg] [Nonempty Dg]
    [Fintype Msg] [DecidableEq Msg]
    (T : Finset (List Msg)) (hT : ∀ π ∈ T, π.dropLast ∈ T) :
    uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Set.InjOn (dig Hs) (T : Set (List Msg)))
      ≤ (#T : ℝ) ^ 2 / (2 * Fintype.card Dg) := by
  let R : (Option (Dg × Msg) → Dg) → (↥T → Dg) := fun Hs π => dig Hs π.1
  let k : ↥T → (↥T → Dg) → Option (Dg × Msg) := fun π dv =>
    if h : π.1 = [] then none else some (dv ⟨π.1.dropLast, hT _ π.2⟩, π.1.getLast h)
  have hR : ∀ Hs π, R Hs π = Hs (k π (R Hs)) := by
    intro Hs π
    by_cases h : π.1 = []
    · simp [R, k, h, dig]
    · have e := List.dropLast_append_getLast h
      calc R Hs π = dig Hs (π.1.dropLast ++ [π.1.getLast h]) := by rw [e]
        _ = Hs (some (dig Hs π.1.dropLast, π.1.getLast h)) := dig_concat _ _ _
        _ = Hs (k π (R Hs)) := by simp [R, k, h]
  have hk : ∀ π dv dv', (∀ ρ : ↥T, ρ.1.length < π.1.length → dv ρ = dv' ρ) →
      k π dv = k π dv' := by
    intro π dv dv' hd
    by_cases h : π.1 = []
    · simp [k, h]
    · have hl : π.1.dropLast.length < π.1.length := by
        rw [List.length_dropLast]
        have := List.length_pos_iff.2 h
        omega
      simp only [k, h, ↓reduceDIte]
      rw [hd ⟨π.1.dropLast, hT _ π.2⟩ hl]
  have hinj : ∀ dv : ↥T → Dg, Function.Injective dv → Function.Injective fun π => k π dv := by
    intro dv hdv π π' hkk
    by_cases h : π.1 = [] <;> by_cases h' : π'.1 = []
    · exact Subtype.ext (h.trans h'.symm)
    · simp [k, h, h'] at hkk
    · simp [k, h, h'] at hkk
    · simp only [k, h, h', ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hkk
      have h1 : π.1.dropLast = π'.1.dropLast := congrArg Subtype.val (hdv hkk.1)
      apply Subtype.ext
      rw [← List.dropLast_append_getLast h, ← List.dropLast_append_getLast h', h1, hkk.2]
  have h1 : uPr (Option (Dg × Msg) → Dg) (fun Hs => Function.Injective (R Hs))
      = uPr (↥T → Dg) Function.Injective := by
    refine uPr_comp_good (R := R) (G := Function.Injective) (fun dv hdv => ?_)
      Function.Injective fun dv h => h
    convert fibre_adaptive R k (fun π => π.1.length) hR hk dv (hinj dv hdv)
  have h2 : uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Function.Injective (R Hs))
      = uPr (↥T → Dg) (fun dv => ¬ Function.Injective dv) := by
    rw [uPr_not (fun Hs => Function.Injective (R Hs)), h1, uPr_not Function.Injective]
  have h3 : uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Set.InjOn (dig Hs) (T : Set (List Msg)))
      ≤ uPr (Option (Dg × Msg) → Dg) (fun Hs => ¬ Function.Injective (R Hs)) :=
    uPr_mono fun Hs hn hinj => hn fun a ha b hb hab =>
      congrArg Subtype.val (hinj (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  refine h3.trans (h2.le.trans ?_)
  have h4 := uPr_not_injective_le (ι := ↥T) (D := Dg)
  rwa [Fintype.card_coe] at h4

