namespace AkitaOffset

namespace C1

open OffsetDigit L5Range

/-! ## The packing units of a cell

`pack` splits the 128 logical digits and the 128 committed coordinates of a cell into 32 single
units and 48 pair units (`L5Range.lean`, header): a single unit is one digit in one coordinate;
a pair unit is two digits `a`, `b` and two coordinates holding `a + b` and `b - a`. -/

section Units

/-- The logical digit of single unit `i`. -/
def lS (i : Fin 32) : Fin 128 := ⟨4 * i.val, by have := i.isLt; omega⟩

/-- The logical digit `a` of pair unit `u`. -/
def lA (u : Fin 48) : Fin 128 :=
  ⟨if u.val < 16 then 4 * u.val + 1 else if u.val < 32 then 4 * (u.val - 16) + 2
    else 4 * (u.val - 32) + 3, by have := u.isLt; split_ifs <;> omega⟩

/-- The logical digit `b` of pair unit `u`. -/
def lB (u : Fin 48) : Fin 128 :=
  ⟨if u.val < 16 then 4 * (u.val + 16) + 3 else if u.val < 32 then 4 * u.val + 2
    else 4 * (u.val - 16) + 1, by have := u.isLt; split_ifs <;> omega⟩

/-- The committed coordinate of single unit `i`. -/
def pS (i : Fin 32) : Fin 128 :=
  ⟨if i.val < 16 then i.val else i.val + 48, by have := i.isLt; split_ifs <;> omega⟩

/-- The committed coordinate of pair unit `u` that holds `a + b`. -/
def pA (u : Fin 48) : Fin 128 := ⟨u.val + 16, by have := u.isLt; omega⟩

/-- The committed coordinate of pair unit `u` that holds `b - a`. -/
def pB (u : Fin 48) : Fin 128 :=
  ⟨if u.val < 16 then u.val + 112 else if u.val < 32 then u.val + 80 else u.val + 48,
    by have := u.isLt; split_ifs <;> omega⟩

/-- `pack` as a matrix (the statement and proof of `pack_eq` in `PackEnergy.lean`). -/
theorem pack_matrix (l : Fin 128 → ℤ) (p : Fin 128) :
    pack l p = ∑ a : Fin 128, packCoef (a.val / 4) (a.val % 4) p.val * l a := by
  unfold pack
  rw [← (finProdFinEquiv (m := 32) (n := 4)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
  have ht := t.isLt
  have hj := j.isLt
  have h1 : (j.val + 4 * t.val) / 4 = t.val := by omega
  have h2 : (j.val + 4 * t.val) % 4 = j.val := by omega
  have h3 : (finProdFinEquiv (t, j) : Fin (32 * 4)) = (⟨4 * t.val + j.val, by omega⟩ : Fin 128) :=
    Fin.ext (by simp [finProdFinEquiv]; omega)
  rw [h3]
  simp only [h1, h2, show 4 * t.val + j.val = j.val + 4 * t.val by omega]

theorem packCoef_S : ∀ (i : Fin 32) (a : Fin 128),
    packCoef (a.val / 4) (a.val % 4) (pS i).val = if a = lS i then 1 else 0 := by
  decide +kernel

theorem packCoef_A : ∀ (u : Fin 48) (a : Fin 128),
    packCoef (a.val / 4) (a.val % 4) (pA u).val =
      (if a = lA u then 1 else 0) + (if a = lB u then 1 else 0) := by
  decide +kernel

theorem packCoef_B : ∀ (u : Fin 48) (a : Fin 128),
    packCoef (a.val / 4) (a.val % 4) (pB u).val =
      (if a = lB u then 1 else 0) - (if a = lA u then 1 else 0) := by
  decide +kernel

theorem pack_S (l : Fin 128 → ℤ) (i : Fin 32) : pack l (pS i) = l (lS i) := by
  rw [pack_matrix]
  simp only [packCoef_S, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

theorem pack_A (l : Fin 128 → ℤ) (u : Fin 48) : pack l (pA u) = l (lA u) + l (lB u) := by
  rw [pack_matrix]
  simp only [packCoef_A, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true]

theorem pack_B (l : Fin 128 → ℤ) (u : Fin 48) : pack l (pB u) = l (lB u) - l (lA u) := by
  rw [pack_matrix]
  simp only [packCoef_B, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true]

/-- The index of a unit slot: a single unit, or the first or second slot of a pair unit. -/
abbrev UI : Type := Fin 32 ⊕ (Fin 48 ⊕ Fin 48)

def logI : UI → Fin 128 := Sum.elim lS (Sum.elim lA lB)

def physI : UI → Fin 128 := Sum.elim pS (Sum.elim pA pB)

theorem logI_bij : Function.Bijective logI := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  rintro (a | a | a) (b | b | b) h <;> have ha := a.isLt <;> have hb := b.isLt <;>
    simp only [logI, Sum.elim_inl, Sum.elim_inr, lS, lA, lB, Fin.mk.injEq] at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq] <;>
    (first | omega | (split_ifs at h <;> omega))

theorem physI_bij : Function.Bijective physI := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  rintro (a | a | a) (b | b | b) h <;> have ha := a.isLt <;> have hb := b.isLt <;>
    simp only [physI, Sum.elim_inl, Sum.elim_inr, pS, pA, pB, Fin.mk.injEq] at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq] <;>
    (first | omega | (split_ifs at h <;> omega))

theorem sum_phys {M : Type} [AddCommMonoid M] (g : Fin 128 → M) :
    ∑ x, g x = ∑ i, g (pS i) + (∑ u, g (pA u) + ∑ u, g (pB u)) := by
  rw [← (Equiv.ofBijective physI physI_bij).sum_comp g, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  rfl

theorem sum_log {M : Type} [AddCommMonoid M] (g : Fin 128 → M) :
    ∑ x, g x = ∑ i, g (lS i) + (∑ u, g (lA u) + ∑ u, g (lB u)) := by
  rw [← (Equiv.ofBijective logI logI_bij).sum_comp g, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  rfl

theorem prod_log {M : Type} [CommMonoid M] (g : Fin 128 → M) :
    ∏ x, g x = (∏ i, g (lS i)) * ((∏ u, g (lA u)) * ∏ u, g (lB u)) := by
  rw [← (Equiv.ofBijective logI logI_bij).prod_comp g, Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  rfl

end Units

/-! ## Masks as states, and the row of the unit model -/

section Rows

/-- The number of coordinates a state vector hits. -/
def hitT (t : Fin 128 → Fin 3) : ℕ := ∑ x, hitM (t x)

/-- The signed shell as state vectors: exactly 31 coordinates hit. -/
abbrev TS : Type := {t : Fin 128 → Fin 3 // hitT t = 31}

/-- The mask of a state vector. -/
def sgv (t : Fin 128 → Fin 3) : Fin 128 → ℤ := fun x => sg (t x)

/-- The sum over the coordinates of mask times content. -/
def dot (c s : Fin 128 → ℤ) : ℤ := ∑ x, c x * s x

/-- The row of the unit model with digit indices `d` (logical) and states `t` (committed). -/
def rowOf (d : Fin 128 → Fin 64) (t : Fin 128 → Fin 3) : Row 64 32 48 :=
  (fun i => (d (lS i), t (pS i)), fun u => ((d (lA u), d (lB u)), (t (pA u), t (pB u))))

theorem zRow_rowOf (d : Fin 128 → Fin 64) (t : Fin 128 → Fin 3) :
    zRow (rowOf d t) = dot (sgv t) (pack fun j => ((d j).val : ℤ) - 32) := by
  unfold dot
  rw [sum_phys]
  simp only [pack_S, pack_A, pack_B, zRow, rowOf, zS, zP, sgv]
  rw [← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  ring

theorem hRow_rowOf (d : Fin 128 → Fin 64) (t : Fin 128 → Fin 3) : hRow (rowOf d t) = hitT t := by
  unfold hitT
  rw [sum_phys, ← sum_add_distrib]
  rfl

theorem wRow_rowOf (cnt : ℕ → ℕ) (d : Fin 128 → Fin 64) (t : Fin 128 → Fin 3) :
    wRow cnt (rowOf d t) = ∏ j, cnt (d j).val := by
  rw [prod_log, ← prod_mul_distrib]
  rfl

theorem rowOf_inj {d d' : Fin 128 → Fin 64} {t t' : Fin 128 → Fin 3}
    (h : rowOf d t = rowOf d' t') : d = d' ∧ t = t' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  constructor
  · funext j
    obtain ⟨κ, rfl⟩ := logI_bij.2 j
    rcases κ with i | u | u
    · exact congrArg Prod.fst (congrFun h1 i)
    · exact congrArg (fun x => x.1.1) (congrFun h2 u)
    · exact congrArg (fun x => x.1.2) (congrFun h2 u)
  · funext x
    obtain ⟨κ, rfl⟩ := physI_bij.2 x
    rcases κ with i | u | u
    · exact congrArg Prod.snd (congrFun h1 i)
    · exact congrArg (fun x => x.2.1) (congrFun h2 u)
    · exact congrArg (fun x => x.2.2) (congrFun h2 u)

theorem rowOf_surj (ρ : Row 64 32 48) : ∃ d t, rowOf d t = ρ := by
  let eL := Equiv.ofBijective logI logI_bij
  let eP := Equiv.ofBijective physI physI_bij
  have hLS : ∀ i, eL.symm (lS i) = Sum.inl i := fun i => eL.symm_apply_apply (Sum.inl i)
  have hLA : ∀ u, eL.symm (lA u) = Sum.inr (Sum.inl u) := fun u =>
    eL.symm_apply_apply (Sum.inr (Sum.inl u))
  have hLB : ∀ u, eL.symm (lB u) = Sum.inr (Sum.inr u) := fun u =>
    eL.symm_apply_apply (Sum.inr (Sum.inr u))
  have hPS : ∀ i, eP.symm (pS i) = Sum.inl i := fun i => eP.symm_apply_apply (Sum.inl i)
  have hPA : ∀ u, eP.symm (pA u) = Sum.inr (Sum.inl u) := fun u =>
    eP.symm_apply_apply (Sum.inr (Sum.inl u))
  have hPB : ∀ u, eP.symm (pB u) = Sum.inr (Sum.inr u) := fun u =>
    eP.symm_apply_apply (Sum.inr (Sum.inr u))
  refine ⟨fun j => Sum.elim (fun i => (ρ.1 i).1)
      (Sum.elim (fun u => (ρ.2 u).1.1) (fun u => (ρ.2 u).1.2)) (eL.symm j),
    fun x => Sum.elim (fun i => (ρ.1 i).2)
      (Sum.elim (fun u => (ρ.2 u).2.1) (fun u => (ρ.2 u).2.2)) (eP.symm x), ?_⟩
  refine Prod.ext (funext fun i => ?_) (funext fun u => ?_)
  · simp only [rowOf, hLS, hPS, Sum.elim_inl]
  · simp only [rowOf, hLA, hLB, hPA, hPB, Sum.elim_inl, Sum.elim_inr]

/-- **The fibre of a row.** For digit maps `D j` whose fibres have the sizes `cnt`, the number of
(source, mask) pairs that give the row `ρ` is its weight in the unit model if its mask is in the
shell, and zero otherwise. -/
theorem row_fiber {V : Type} [Fintype V] (D : Fin 128 → V → Fin 64) (cnt : ℕ → ℕ)
    (hD : ∀ j (e : Fin 64), #(univ.filter fun v => D j v = e) = cnt e.val) (ρ : Row 64 32 48) :
    #(univ.filter fun a : (Fin 128 → V) × TS => rowOf (fun j => D j (a.1 j)) a.2.val = ρ) =
      wRow cnt ρ * (if hRow ρ = 31 then 1 else 0) := by
  obtain ⟨d, t, rfl⟩ := rowOf_surj ρ
  have key : ∀ a : (Fin 128 → V) × TS, rowOf (fun j => D j (a.1 j)) a.2.val = rowOf d t ↔
      (∀ j, D j (a.1 j) = d j) ∧ a.2.val = t := fun a =>
    ⟨fun h => ⟨congrFun (rowOf_inj h).1, (rowOf_inj h).2⟩, fun h => by rw [funext h.1, h.2]⟩
  have hset : (univ.filter fun a : (Fin 128 → V) × TS =>
        rowOf (fun j => D j (a.1 j)) a.2.val = rowOf d t) =
      univ.filter fun a : (Fin 128 → V) × TS => (∀ j, D j (a.1 j) = d j) ∧ a.2.val = t := by
    ext a
    simp only [mem_filter, mem_univ, true_and]
    exact key a
  rw [hset, card_filter_prod (fun x : Fin 128 → V => ∀ j, D j (x j) = d j)
    (fun s : TS => s.val = t), wRow_rowOf, hRow_rowOf]
  have hA : #(univ.filter fun x : Fin 128 → V => ∀ j, D j (x j) = d j) = ∏ j, cnt (d j).val := by
    have h : (univ.filter fun x : Fin 128 → V => ∀ j, D j (x j) = d j) =
        Fintype.piFinset fun j => univ.filter fun v => D j v = d j := by
      ext x
      simp
    rw [h, Fintype.card_piFinset]
    exact prod_congr rfl fun j _ => hD j (d j)
  have hB : #(univ.filter fun s : TS => s.val = t) = if hitT t = 31 then 1 else 0 := by
    by_cases h : hitT t = 31
    · rw [ite_pos' h, card_eq_one]
      refine ⟨⟨t, h⟩, ?_⟩
      ext s
      simp [Subtype.ext_iff]
    · rw [ite_neg' h, card_eq_zero, filter_eq_empty_iff]
      rintro s - rfl
      exact h s.2
  rw [hA, hB]

end Rows

/-! ## The weighted counts of the unit model as sums over rows -/

section GenW

variable {n : ℕ}

/-- The weighted sum of `G (coefficient)` over the shell outcomes of `n` rows and the offset. -/
def genW (cnts : Fin n → ℕ → ℕ) (G : ℤ → ℕ) : ℕ :=
  ∑ ρ : Fin n → Row 64 32 48, (∏ r, (wRow (cnts r) (ρ r) * if hRow (ρ r) = 31 then 1 else 0)) *
    ∑ u : Fin 64, G (∑ r, zRow (ρ r) + ((u.val : ℤ) - 32))

theorem genW_eq_filter (cnts : Fin n → ℕ → ℕ) (P : ℤ → Prop) [DecidablePred P] :
    ∑ ω : Om 64 32 48 n, (if Good ω ∧ P (total ω) then wOm cnts ω else 0) =
      genW cnts fun v => ind (P v) := by
  unfold genW
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ρ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have hprod : ∏ r, (wRow (cnts r) (ρ r) * if hRow (ρ r) = 31 then 1 else 0) =
      (∏ r, wRow (cnts r) (ρ r)) * ind (∀ r, hRow (ρ r) = 31) := by
    by_cases h1 : ∀ r, hRow (ρ r) = 31
    · rw [ind_pos h1, mul_one]
      exact prod_congr rfl fun r _ => by rw [ite_pos' (h1 r), mul_one]
    · rw [ind_neg h1, mul_zero]
      obtain ⟨r, hr⟩ := not_forall.1 h1
      exact prod_eq_zero (mem_univ r) (by rw [ite_neg' hr, mul_zero])
  rw [hprod]
  change _ = _ * ind (P (∑ r, zRow (ρ r) + ((u.val : ℤ) - 32)))
  by_cases h1 : ∀ r, hRow (ρ r) = 31
  · by_cases h2 : P (∑ r, zRow (ρ r) + ((u.val : ℤ) - 32))
    · rw [ite_pos' ⟨h1, h2⟩, ind_pos h1, ind_pos h2, mul_one, mul_one]
      rfl
    · rw [ite_neg' fun h => h2 h.2, ind_neg h2, mul_zero]
  · rw [ite_neg' fun h => h1 h.1, ind_neg h1, mul_zero, zero_mul]

theorem outWy_eq (cnts : Fin n → ℕ → ℕ) (lo hi y : ℤ) :
    outWy 64 32 48 cnts lo hi y = genW cnts fun v => ind (¬ (lo ≤ v + y ∧ v + y ≤ hi)) := by
  rw [← genW_eq_filter cnts fun v => ¬ (lo ≤ v + y ∧ v + y ≤ hi), outWy, sum_filter]

theorem outW_eq (cnts : Fin n → ℕ → ℕ) (lo hi : ℤ) :
    outW 64 32 48 cnts lo hi = genW cnts fun v => ind (¬ (lo ≤ v ∧ v ≤ hi)) := by
  rw [← genW_eq_filter cnts fun v => ¬ (lo ≤ v ∧ v ≤ hi), outW, sum_filter]

theorem goodW_eq (cnts : Fin n → ℕ → ℕ) : goodW 64 32 48 cnts = genW cnts fun _ => 1 := by
  have h := genW_eq_filter cnts fun _ => True
  simp only [and_true, ind_pos trivial] at h
  rw [← h, goodW, sum_filter]

/-- The rows of a block, counted on their sources: `n` rows with digit maps `D r j`. -/
theorem rows_count {V : Type} [Fintype V] (D : Fin n → Fin 128 → V → Fin 64)
    (cnts : Fin n → ℕ → ℕ)
    (hD : ∀ r j (e : Fin 64), #(univ.filter fun v => D r j v = e) = cnts r e.val)
    (F : (Fin n → Row 64 32 48) → ℕ) :
    ∑ x : Fin n → Fin 128 → V, ∑ t : Fin n → TS,
        F (fun r => rowOf (fun j => D r j (x r j)) (t r).val) =
      ∑ ρ : Fin n → Row 64 32 48,
        (∏ r, (wRow (cnts r) (ρ r) * if hRow (ρ r) = 31 then 1 else 0)) * F ρ := by
  have h := sum_pi_fiber2 (ι := Fin n) (X := Fin 128 → V) (T := TS) (R := Row 64 32 48)
    (fun r x t => rowOf (fun j => D r j (x j)) t.val) F
  refine h.trans ?_
  refine sum_congr rfl fun ρ _ => ?_
  exact congrArg (· * F ρ) (prod_congr rfl fun r _ => row_fiber (D r) (cnts r) (hD r) (ρ r))

/-- A block of `n` rows and the offset, counted on their sources. -/
theorem block_count {V : Type} [Fintype V] (D : Fin n → Fin 128 → V → Fin 64)
    (cnts : Fin n → ℕ → ℕ)
    (hD : ∀ r j (e : Fin 64), #(univ.filter fun v => D r j v = e) = cnts r e.val) (G : ℤ → ℕ) :
    ∑ x : Fin n → Fin 128 → V, ∑ t : Fin n → TS, ∑ u : Fin 64,
        G (∑ r, dot (sgv (t r).val) (pack fun j => ((D r j (x r j)).val : ℤ) - 32)
          + ((u.val : ℤ) - 32)) = genW cnts G := by
  have h := rows_count D cnts hD fun ρ => ∑ u : Fin 64, G (∑ r, zRow (ρ r) + ((u.val : ℤ) - 32))
  simp only [zRow_rowOf] at h
  exact h

/-- The first `a` rows of `a + b` rows taken out of the weighted count. -/
theorem genW_split {a b : ℕ} (cnts : Fin (a + b) → ℕ → ℕ) (G : ℤ → ℕ) :
    genW cnts G = ∑ ρ : Fin a → Row 64 32 48,
      (∏ r, (wRow (cnts (Fin.castAdd b r)) (ρ r) * if hRow (ρ r) = 31 then 1 else 0)) *
        genW (fun j => cnts (Fin.natAdd a j)) (fun v => G (∑ r, zRow (ρ r) + v)) := by
  unfold genW
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ρ₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun ρ₂ _ => ?_
  simp only [Fin.appendEquiv_apply, Fin.prod_univ_add, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, mul_assoc, add_assoc]

end GenW

end C1

end AkitaOffset
