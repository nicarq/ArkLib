namespace AkitaOffset

namespace C1

open OffsetDigit L5Range

/-! ## Digit indices and the digit laws -/

section Digits

/-- The index `x + 32` of a balanced base-64 digit `x`. -/
def idx (x : ℤ) : Fin 64 := ⟨((x + 32) % 64).toNat, by omega⟩

theorem idx_val {x : ℤ} (h1 : -32 ≤ x) (h2 : x ≤ 31) : ((idx x).val : ℤ) - 32 = x := by
  simp only [idx]
  omega

theorem low64_mem (x : ℤ) : -32 ≤ lowDigit 64 x ∧ lowDigit 64 x ≤ 31 := by
  have h := lowDigit_mem even_64 (by norm_num) x
  rw [offsets, half_64, mem_Ico] at h
  constructor <;> linarith [h.1, h.2]

/-- The digit index of the low digit of `c + o`, for the response offset index `v`. -/
def Dl (c : ℤ) (v : Fin 64) : Fin 64 := idx (lowDigit 64 (c + ((v.val : ℤ) - 32)))

theorem Dl_val (c : ℤ) (v : Fin 64) :
    ((Dl c v).val : ℤ) - 32 = lowDigit 64 (c + ((v.val : ℤ) - 32)) :=
  idx_val (low64_mem _).1 (low64_mem _).2

theorem Dl_injective (c : ℤ) : Function.Injective (Dl c) := by
  intro v v' h
  have h1 := Dl_val c v
  have h2 := Dl_val c v'
  rw [h] at h1
  have h3 := h1.symm.trans h2
  unfold lowDigit at h3
  rw [half_64] at h3
  have hv := v.isLt
  have hv' := v'.isLt
  apply Fin.ext
  push_cast at h3
  omega

/-- A uniform response offset makes the low digit uniform (completeness.md Lemma 6.1). -/
theorem Dl_count (c : ℤ) (e : Fin 64) : #(univ.filter fun v => Dl c v = e) = cntU e.val := by
  obtain ⟨v, hv⟩ := (Finite.injective_iff_surjective.1 (Dl_injective c)) e
  show _ = 1
  rw [card_eq_one]
  refine ⟨v, ?_⟩
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun h => Dl_injective c (h.trans hv.symm), fun h => h ▸ hv⟩

/-- The digit index of digit `i` of a field element. -/
def Df (i : ℕ) (v : Zq) : Fin 64 := idx (digit 64 6 (fieldRep 64 6 v) i)

theorem fdigit_mem (v : Zq) {i : ℕ} (hi : i < 6) :
    -32 ≤ digit 64 6 (fieldRep 64 6 v) i ∧ digit 64 6 (fieldRep 64 6 v) i ≤ 31 := by
  have h := FieldDigits.layout64.digit_mem v hi
  rw [half_64] at h
  have h2 := h.2
  push_cast at h2
  constructor <;> linarith [h.1]

theorem Df_val (v : Zq) {i : ℕ} (hi : i < 6) :
    ((Df i v).val : ℤ) - 32 = digit 64 6 (fieldRep 64 6 v) i :=
  idx_val (fdigit_mem v hi).1 (fdigit_mem v hi).2

end Digits

/-! ## Rotation of a mask to the coordinates it multiplies -/

section Rotation

/-- The mask index that multiplies coordinate `x` in coefficient `k`. -/
def refl (k x : Fin 128) : Fin 128 :=
  ⟨if x.val ≤ k.val then k.val - x.val else k.val + 128 - x.val, by
    have := x.isLt
    have := k.isLt
    split_ifs <;> omega⟩

theorem refl_invol (k : Fin 128) : Function.Involutive (refl k) := fun x => by
  have := x.isLt
  have := k.isLt
  apply Fin.ext
  simp only [refl]
  split_ifs <;> omega

theorem refl_le_iff (k x : Fin 128) : (refl k x).val ≤ k.val ↔ x.val ≤ k.val := by
  have := x.isLt
  have := k.isLt
  simp only [refl]
  split_ifs <;> omega

/-- The states as coordinate `x` sees them in coefficient `k`: the sign flips on wrap-around. -/
def rotT (k : Fin 128) (t : Fin 128 → Fin 3) : Fin 128 → Fin 3 := fun x =>
  if x.val ≤ k.val then t (refl k x) else Fin.rev (t (refl k x))

theorem sg_rev : ∀ a : Fin 3, sg (Fin.rev a) = -sg a := by decide

theorem hitM_rev : ∀ a : Fin 3, hitM (Fin.rev a) = hitM a := by decide

theorem rotT_rotT (k : Fin 128) (t : Fin 128 → Fin 3) : rotT k (rotT k t) = t := by
  funext x
  by_cases h : x.val ≤ k.val
  · have h' := (refl_le_iff k x).2 h
    simp only [rotT, h, h', ite_true, refl_invol k x]
  · have h' : ¬ (refl k x).val ≤ k.val := fun h0 => h ((refl_le_iff k x).1 h0)
    simp only [rotT, h, h', ite_false, refl_invol k x, Fin.rev_rev]

theorem hitT_rotT (k : Fin 128) (t : Fin 128 → Fin 3) : hitT (rotT k t) = hitT t := by
  unfold hitT
  have h : ∀ x, hitM (rotT k t x) = hitM (t (refl k x)) := fun x => by
    unfold rotT
    split_ifs
    · rfl
    · exact hitM_rev _
  simp only [h]
  exact Equiv.sum_comp (refl_invol k).toPerm fun x => hitM (t x)

/-- The rotation on the shell. -/
def rotS (k : Fin 128) : TS ≃ TS where
  toFun t := ⟨rotT k t.val, (hitT_rotT k t.val).trans t.2⟩
  invFun t := ⟨rotT k t.val, (hitT_rotT k t.val).trans t.2⟩
  left_inv t := Subtype.ext (rotT_rotT k t.val)
  right_inv t := Subtype.ext (rotT_rotT k t.val)

/-- One coefficient of the negacyclic product is the sum over the coordinates of the rotated
mask times the content. -/
theorem negMul_sgv (k : Fin 128) (t : Fin 128 → Fin 3) (s : Fin 128 → ℤ) :
    negMul (sgv t) s k = dot (sgv (rotT k t)) s := by
  unfold negMul dot
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have hj := j.isLt
  have hk := k.isLt
  rw [Finset.sum_eq_single (refl k j)]
  · by_cases h : j.val ≤ k.val
    · have h1 : ((refl k j).val + j.val) % 128 = k.val := by
        simp only [refl, h, ite_true]
        omega
      have h2 : (refl k j).val + j.val < 128 := by
        simp only [refl, h, ite_true]
        omega
      rw [ite_pos' h1, ite_pos' h2]
      simp only [sgv, rotT, h, ite_true]
    · have h1 : ((refl k j).val + j.val) % 128 = k.val := by
        simp only [refl, h, ite_false]
        omega
      have h2 : ¬ (refl k j).val + j.val < 128 := by
        simp only [refl, h, ite_false]
        omega
      rw [ite_pos' h1, ite_neg' h2]
      simp only [sgv, rotT, h, ite_false, sg_rev]
      ring
  · intro i _ hi
    have hi' : i.val ≠ (refl k j).val := fun h => hi (Fin.ext h)
    have hil := i.isLt
    refine ite_neg' (fun h0 => hi' ?_) _ _
    simp only [refl]
    split_ifs <;> omega
  · intro h
    exact absurd (mem_univ _) h

end Rotation

/-! ## The shell as state vectors -/

section Shell

/-- The state of a mask entry. -/
def st (v : ℤ) : Fin 3 := if v = 1 then 2 else if v = -1 then 0 else 1

theorem sg_st {v : ℤ} (h : v = 0 ∨ v = 1 ∨ v = -1) : sg (st v) = v := by
  rcases h with rfl | rfl | rfl <;> decide

theorem hitM_st {v : ℤ} (h : v = 0 ∨ v = 1 ∨ v = -1) : hitM (st v) = if v ≠ 0 then 1 else 0 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem shell_states {c : Fin 128 → ℤ} (h : Shell31 c) :
    hitT (fun x => st (c x)) = 31 ∧ sgv (fun x => st (c x)) = c := by
  constructor
  · unfold hitT
    rw [← h.2, card_filter]
    exact sum_congr rfl fun x _ => hitM_st (h.1 x)
  · funext x
    exact sg_st (h.1 x)

theorem nonempty_TS_of {I : Finset (Fin 128 → ℤ)} (hI : ∀ c, c ∈ I ↔ Shell31 c ∧ Outer c)
    (hne : I.Nonempty) : Nonempty TS := by
  obtain ⟨c, hc⟩ := hne
  exact ⟨⟨_, (shell_states ((hI c).1 hc).1).1⟩⟩

instance instNonemptyTS : Nonempty TS := nonempty_TS_of mem_outerMasks outerMasks_nonempty

theorem card_TS_val (τ : Fin 128 → Fin 3) :
    #(univ.filter fun s : TS => s.val = τ) = if hitT τ = 31 then 1 else 0 := by
  by_cases h : hitT τ = 31
  · rw [ite_pos' h, card_eq_one]
    refine ⟨⟨τ, h⟩, ?_⟩
    ext s
    simp [Subtype.ext_iff]
  · rw [ite_neg' h, card_eq_zero, filter_eq_empty_iff]
    rintro s - rfl
    exact h s.2

/-- Tuples of masks of a subset of the shell inject into tuples of state vectors. -/
theorem tuples_le {I : Finset (Fin 128 → ℤ)} (hI : ∀ c ∈ I, Shell31 c) (W : ℕ)
    (Q : (Fin W → Fin 128 → ℤ) → Prop) :
    #((Fintype.piFinset fun _ : Fin W => I).filter Q) ≤
      #(univ.filter fun τ : Fin W → TS => Q fun r => sgv (τ r).val) := by
  let g : (Fin W → Fin 128 → ℤ) → (Fin W → TS) := fun m r =>
    if h : hitT (fun x => st (m r x)) = 31 then ⟨_, h⟩ else Classical.arbitrary TS
  have hg : ∀ m ∈ Fintype.piFinset fun _ : Fin W => I, ∀ r, sgv (g m r).val = m r := by
    intro m hm r
    have hs := shell_states (hI _ (Fintype.mem_piFinset.1 hm r))
    simp only [g, hs.1, dite_true]
    exact hs.2
  refine card_le_card_of_injOn g ?_ ?_
  · intro m hm
    rw [mem_coe, mem_filter] at hm ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [show (fun r => sgv (g m r).val) = m from funext (hg m hm.1)]
    exact hm.2
  · intro m hm m' hm' h
    rw [mem_coe, mem_filter] at hm hm'
    funext r
    rw [← hg m hm.1 r, ← hg m' hm'.1 r, h]

end Shell

/-! ## The top-row masks of `L5Range.lean` and the shell -/

section TopMasks

/-- The state vector of a top-row mask. -/
def tOf (a : TMask 128) : Fin 128 → Fin 3 := fun x =>
  if x ∈ a.1 then (if a.2 x then 2 else 0) else 1

theorem topY_tOf (s : Fin 128 → ℤ) (a : TMask 128) : topY s a = dot (sgv (tOf a)) s := by
  unfold topY dot
  rw [← Finset.sum_subset (subset_univ a.1)]
  · refine sum_congr rfl fun x hx => ?_
    simp only [sgv, tOf, hx, ite_true]
    cases a.2 x
    · simp only [Bool.false_eq_true, ite_false]
      rw [show sg 0 = -1 from by decide, neg_one_mul]
    · simp only [ite_true]
      rw [show sg 2 = 1 from by decide, one_mul]
  · intro x _ hx
    simp only [sgv, tOf, hx, ite_false]
    rw [show sg 1 = 0 from by decide, zero_mul]

theorem hitM_eq : ∀ a : Fin 3, hitM a = if a ≠ 1 then 1 else 0 := by decide

theorem card_bool_fix (T : Finset (Fin 128)) (β : Fin 128 → Bool) :
    #(univ.filter fun b : Fin 128 → Bool => ∀ x ∈ T, b x = β x) = 2 ^ (128 - #T) := by
  have h : (univ.filter fun b : Fin 128 → Bool => ∀ x ∈ T, b x = β x) =
      Fintype.piFinset fun x => if x ∈ T then {β x} else univ := by
    ext b
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun x => ?_
    by_cases hx : x ∈ T <;> simp [hx]
  rw [h, Fintype.card_piFinset]
  have h2 : ∀ x : Fin 128, #(if x ∈ T then ({β x} : Finset Bool) else univ) =
      if x ∈ T then 1 else 2 := fun x => by
    by_cases hx : x ∈ T <;> simp [hx]
  rw [prod_congr rfl fun x _ => h2 x, prod_ite, prod_const_one, one_mul, prod_const]
  have h3 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 128)))
    (fun x => x ∈ T)
  rw [card_univ, Fintype.card_fin] at h3
  have h4 : (univ.filter fun x : Fin 128 => x ∈ T) = T := by
    ext x
    simp
  rw [h4] at h3
  rw [show #(univ.filter fun x : Fin 128 => ¬ x ∈ T) = 128 - #T by omega]

/-- Every state vector of the shell is the image of exactly `2^97` top-row masks: the signs
outside the support are free. -/
theorem tOf_fiber (τ : Fin 128 → Fin 3) :
    #((shellT 128 31).filter fun a => tOf a = τ) = if hitT τ = 31 then 2 ^ 97 else 0 := by
  set T0 : Finset (Fin 128) := univ.filter fun x => τ x ≠ 1 with hT0
  have hhit : hitT τ = #T0 := by
    unfold hitT
    rw [hT0, card_filter]
    exact sum_congr rfl fun x _ => hitM_eq (τ x)
  have key : ∀ a : TMask 128, tOf a = τ ↔ a.1 = T0 ∧ ∀ x ∈ T0, a.2 x = decide (τ x = 2) := by
    intro a
    constructor
    · intro h
      have h1 : a.1 = T0 := by
        ext x
        rw [hT0, mem_filter]
        have hx := congrFun h x
        simp only [tOf] at hx
        by_cases hm : x ∈ a.1
        · simp only [hm, ite_true] at hx
          refine ⟨fun _ => ⟨mem_univ _, ?_⟩, fun _ => hm⟩
          rw [← hx]
          split_ifs <;> decide
        · simp only [hm, ite_false] at hx
          exact ⟨fun h0 => absurd h0 hm, fun h0 => absurd hx.symm h0.2⟩
      refine ⟨h1, fun x hx => ?_⟩
      have hx' := congrFun h x
      simp only [tOf, h1, hx, ite_true] at hx'
      rw [← hx']
      by_cases hb : a.2 x <;> simp [hb]
    · rintro ⟨h1, h2⟩
      funext x
      simp only [tOf, h1]
      by_cases hx : x ∈ T0
      · simp only [hx, ite_true, h2 x hx]
        have hx1 : τ x ≠ 1 := (mem_filter.1 hx).2
        revert hx1
        generalize τ x = v
        revert v
        decide
      · simp only [hx, ite_false]
        by_contra hne
        exact hx (mem_filter.2 ⟨mem_univ _, fun h0 => hne h0.symm⟩)
  have hset : ((shellT 128 31).filter fun a => tOf a = τ) =
      if #T0 = 31 then ({T0} : Finset (Finset (Fin 128))) ×ˢ
        (univ.filter fun b : Fin 128 → Bool => ∀ x ∈ T0, b x = decide (τ x = 2)) else ∅ := by
    ext a
    rw [mem_filter, key a, shellT, mem_product, mem_powersetCard]
    by_cases hc : #T0 = 31
    · rw [ite_pos' hc, mem_product, mem_singleton, mem_filter]
      constructor
      · rintro ⟨-, h1, h2⟩
        exact ⟨h1, by simp, h2⟩
      · rintro ⟨h1, -, h2⟩
        exact ⟨⟨⟨subset_univ a.1, by rw [h1]; exact hc⟩, by simp⟩, h1, h2⟩
    · rw [ite_neg' hc]
      constructor
      · rintro ⟨⟨⟨-, h0⟩, -⟩, h1, -⟩
        exact absurd (h1 ▸ h0) hc
      · intro h
        exact absurd h (notMem_empty _)
  rw [hset, hhit]
  by_cases hc : #T0 = 31
  · rw [ite_pos' hc, ite_pos' hc, card_product, card_singleton, one_mul, card_bool_fix, hc]
  · rw [ite_neg' hc, ite_neg' hc, card_empty]

theorem card_shellT (N k : ℕ) : #(shellT N k) = shellN N k := by
  rw [shellT, card_product, card_powersetCard, card_univ, card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, shellN]

theorem card_TS_sum : Fintype.card TS = ∑ τ : Fin 128 → Fin 3, ind (hitT τ = 31) := by
  have h0 := card_eq_sum_card_fiberwise (f := fun s : TS => s.val) (s := (univ : Finset TS))
    (t := (univ : Finset (Fin 128 → Fin 3))) fun x _ => by simp
  rw [card_univ] at h0
  rw [h0]
  refine sum_congr rfl fun τ _ => ?_
  rw [ind_eq]
  exact card_TS_val τ

/-- A family that covers every state vector of the shell `c` times has `c` times its size. -/
theorem card_fiber_const {A : Type} (S : Finset A) (f : A → Fin 128 → Fin 3) (c : ℕ)
    (h : ∀ τ, #(S.filter fun a => f a = τ) = if hitT τ = 31 then c else 0) :
    Fintype.card TS * c = #S := by
  have h0 := card_eq_sum_card_fiberwise (f := f) (s := S)
    (t := (univ : Finset (Fin 128 → Fin 3))) fun x _ => by simp
  rw [h0, card_TS_sum, sum_mul]
  refine sum_congr rfl fun τ _ => ?_
  rw [h τ]
  by_cases h1 : hitT τ = 31
  · rw [ind_pos h1, ite_pos' h1, one_mul]
  · rw [ind_neg h1, ite_neg' h1, zero_mul]

/-- The size of the shell: `|shell| · 2^97 = C(128, 31) · 2^128`. -/
theorem card_TS : Fintype.card TS * 2 ^ 97 = shellN 128 31 :=
  (card_fiber_const (shellT 128 31) tOf (2 ^ 97) tOf_fiber).trans (card_shellT 128 31)

/-- Sums over tuples of such a family are `c^n` times sums over tuples of the shell. -/
theorem sum_fiber_const {A : Type} (S : Finset A) (f : A → Fin 128 → Fin 3) (c : ℕ)
    (h : ∀ τ, #(S.filter fun a => f a = τ) = if hitT τ = 31 then c else 0) (nT : ℕ)
    (G : (Fin nT → Fin 128 → Fin 3) → ℕ) :
    ∑ a ∈ Fintype.piFinset fun _ : Fin nT => S, G (fun r => f (a r)) =
      c ^ nT * ∑ τ : Fin nT → TS, G fun r => (τ r).val := by
  have h1 := sum_pi_fiber (ι := Fin nT) (A := A) (R := Fin 128 → Fin 3) S (fun _ a => f a) G
  have h2 := sum_pi_fiber (ι := Fin nT) (A := TS) (R := Fin 128 → Fin 3) (univ : Finset TS)
    (fun _ t => t.val) G
  rw [Fintype.piFinset_univ] at h2
  rw [h1, h2, mul_sum]
  refine sum_congr rfl fun ρ _ => ?_
  rw [prod_congr rfl fun r _ => h (ρ r), prod_congr rfl fun r _ => card_TS_val (ρ r),
    ← mul_assoc]
  refine congrArg (· * G ρ) ?_
  have h3 : ∀ r : Fin nT, (if hitT (ρ r) = 31 then c else 0 : ℕ) =
      c * if hitT (ρ r) = 31 then 1 else 0 := fun r => by
    by_cases h : hitT (ρ r) = 31
    · rw [ite_pos' h, ite_pos' h, mul_one]
    · rw [ite_neg' h, ite_neg' h, mul_zero]
  rw [prod_congr rfl fun r _ => h3 r, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

/-- Sums over the top-row masks of `L5Range.lean` are `(2^97)^4` times sums over the shell. -/
theorem top_sum (s : Fin 4 → Fin 128 → ℤ) (G : ℤ → ℕ) :
    ∑ c ∈ shellTs 128 31 4, G (topSum s c) =
      (2 ^ 97) ^ 4 * ∑ τ : Fin 4 → TS, G (∑ r, dot (sgv (τ r).val) (s r)) := by
  have h := sum_fiber_const (shellT 128 31) tOf (2 ^ 97) tOf_fiber 4
    fun ρ => G (∑ r, dot (sgv (ρ r)) (s r))
  rw [← h]
  refine sum_congr rfl fun c _ => ?_
  unfold topSum
  rw [sum_congr rfl fun r _ => topY_tOf (s r) (c r)]

/-- `card_fiber_const` and `sum_fiber_const` for the top-row masks, with the multiplicity as an
opaque constant (it is `2^97`). -/
theorem top_const_aux {A : Type} (S : Finset A) (f : A → Fin 128 → Fin 3) (c : ℕ) (hc : 0 < c)
    (h : ∀ τ, #(S.filter fun a => f a = τ) = if hitT τ = 31 then c else 0) :
    ∃ c : ℕ, 0 < c ∧ Fintype.card TS * c = #S ∧
      ∀ G : (Fin 4 → Fin 128 → Fin 3) → ℕ,
        ∑ a ∈ Fintype.piFinset fun _ : Fin 4 => S, G (fun r => f (a r)) =
          c ^ 4 * ∑ τ : Fin 4 → TS, G fun r => (τ r).val :=
  ⟨c, hc, card_fiber_const S f c h, sum_fiber_const S f c h 4⟩

theorem top_const : ∃ c : ℕ, 0 < c ∧ Fintype.card TS * c = shellN 128 31 ∧
    ∀ (s : Fin 4 → Fin 128 → ℤ) (G : ℤ → ℕ), ∑ a ∈ shellTs 128 31 4, G (topSum s a) =
      c ^ 4 * ∑ τ : Fin 4 → TS, G (∑ r, dot (sgv (τ r).val) (s r)) := by
  obtain ⟨c, hc, h1, h2⟩ := top_const_aux (shellT 128 31) tOf (2 ^ 97) (Nat.two_pow_pos 97)
    tOf_fiber
  refine ⟨c, hc, h1.trans (card_shellT 128 31), fun s G => ?_⟩
  rw [← h2 fun ρ => G (∑ r, dot (sgv (ρ r)) (s r))]
  refine sum_congr rfl fun a _ => ?_
  unfold topSum
  rw [sum_congr rfl fun r _ => topY_tOf (s r) (a r)]

end TopMasks

end C1

end AkitaOffset
