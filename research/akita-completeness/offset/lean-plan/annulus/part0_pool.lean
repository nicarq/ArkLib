import Mathlib

/-! Slice 17 of the abort-bound plan: the product law of the filtered pool (PLAN.md leaf 28), and
the bound on the event `G_h` of `completeness.md` Section 2.3 ("the pool succeeds and all `k`
masks lie in the inner set `I`") from the two filter facts of `Filter.lean`.

The one-frequency annulus premise `AnnulusOne` of `Filter.lean` is NOT proved here. It enters the
last section as the hypothesis `99909 * #accepted ≤ 100000 * #inner`, which is the conclusion of
`AkitaFilter.inner_ratio` read on candidates.

`lean-check.sh` checks single files, so the definitions `colexSets` to `poolMasks` of
`offset/lean-plan/Model.lean` (lines 1360 to 1408) and its `uniformPr` and `uPr` are restated
with identical text. `annulus/build.sh` copies them. -/

open Finset
open scoped Classical

noncomputable section

namespace AkitaAnnulus

/-- The probability of `A` under the uniform law on a finite nonempty type. -/
def uniformPr (Ω : Type*) [Fintype Ω] (A : Ω → Prop) [DecidablePred A] : ℝ :=
  (#(univ.filter A) : ℝ) / Fintype.card Ω

/-- `uniformPr` with the classical decidability instance. Every statement below uses `uPr`, so
that no statement depends on a choice of instance. -/
def uPr (α : Type) [Fintype α] (A : α → Prop) : ℝ := uniformPr α A

/-- The number of elements with `P`, with the classical decidability instance. -/
def cardP {α : Type} [Fintype α] (P : α → Prop) : ℕ := #(univ.filter P)

theorem cardP_eq {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    cardP P = #(univ.filter P) := by
  unfold cardP
  congr

theorem uPr_eq (α : Type) [Fintype α] (A : α → Prop) :
    uPr α A = (cardP A : ℝ) / Fintype.card α := rfl

theorem cardP_mono {α : Type} [Fintype α] {P P' : α → Prop} (h : ∀ x, P x → P' x) :
    cardP P ≤ cardP P' :=
  card_le_card fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact h x hx

theorem cardP_congr {α : Type} [Fintype α] {P P' : α → Prop} (h : ∀ x, P x ↔ P' x) :
    cardP P = cardP P' :=
  congrArg cardP (funext fun x => propext (h x))

theorem cardP_eq_zero {α : Type} [Fintype α] {P : α → Prop} (h : ∀ x, ¬ P x) : cardP P = 0 := by
  rw [cardP, card_eq_zero, filter_eq_empty_iff]
  exact fun x _ => h x

theorem cardP_le_card {α : Type} [Fintype α] (P : α → Prop) : cardP P ≤ Fintype.card α :=
  card_le_univ _

theorem cardP_not {α : Type} [Fintype α] (P : α → Prop) :
    cardP (fun x => ¬ P x) + cardP P = Fintype.card α := by
  rw [cardP_eq, cardP_eq, add_comm, card_filter_add_card_filter_not, card_univ]

theorem cardP_subtype {α : Type} [Fintype α] (P : α → Prop) :
    Fintype.card {x // P x} = cardP P := by
  rw [cardP_eq, Fintype.card_subtype]

theorem uPr_congr {α : Type} [Fintype α] {A B : α → Prop} (h : ∀ x, A x ↔ B x) :
    uPr α A = uPr α B := by
  rw [uPr_eq, uPr_eq, cardP_congr h]

theorem uPr_nonneg (α : Type) [Fintype α] (A : α → Prop) : 0 ≤ uPr α A := by
  rw [uPr_eq]; positivity

theorem uPr_le_one (α : Type) [Fintype α] (A : α → Prop) : uPr α A ≤ 1 := by
  rw [uPr_eq]
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast cardP_le_card A

theorem uPr_not (α : Type) [Fintype α] [Nonempty α] (A : α → Prop) :
    uPr α (fun x => ¬ A x) = 1 - uPr α A := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [uPr_eq, uPr_eq, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc.ne']
  exact_mod_cast cardP_not A

/-! ## 1. The first `W` entries of a list -/

section First

variable {Ω : Type*}

/-- The first `W` entries of `L`, in order; `none` when `L` is shorter than `W`. With `L` the
accepted candidates of a pool this is the selection rule of L11. -/
def firstW (W : ℕ) (L : List Ω) : Option (Fin W → Ω) :=
  if h : W ≤ L.length then some fun r => L[r.val]'(lt_of_lt_of_le r.2 h) else none

theorem firstW_eq_some_iff {W : ℕ} {L : List Ω} {m : Fin W → Ω} :
    firstW W L = some m ↔ List.ofFn m <+: L := by
  constructor
  · intro h
    unfold firstW at h
    split at h
    · rename_i hW
      have hm : (fun r : Fin W => L[r.val]'(lt_of_lt_of_le r.2 hW)) = m := Option.some.inj h
      have ht : List.ofFn m = L.take W := by
        subst hm
        apply List.ext_getElem
        · simp [hW]
        · intro i h1 h2
          simp
      rw [ht]
      exact List.take_prefix _ _
    · exact absurd h (by simp)
  · intro h
    have hlen : W ≤ L.length := by simpa using h.length_le
    unfold firstW
    split
    · congr 1
      funext r
      have h1 := h.getElem (i := r.val) (by simp)
      simpa using h1.symm
    · exact absurd hlen ‹_›

theorem firstW_isSome_iff {W : ℕ} {L : List Ω} : (firstW W L).isSome ↔ W ≤ L.length := by
  unfold firstW
  split <;> simp_all

end First

/-! ## 2. The fibre count: every selection has the same number of pools -/

section Count

variable {Ω : Type} [Fintype Ω]

/-- The number of pools of length `n` whose first `W` accepted entries are a given tuple, when
`N` candidates exist and `a` of them are accepted. -/
def cnt (N a : ℕ) : ℕ → ℕ → ℕ
  | n, 0 => N ^ n
  | 0, _ + 1 => 0
  | n + 1, W + 1 => (N - a) * cnt N a n (W + 1) + cnt N a n W

theorem cnt_zero (N a n : ℕ) : cnt N a n 0 = N ^ n := by
  cases n <;> simp [cnt]

/-- Splitting a pool into its first entry and the rest. -/
theorem card_split {n : ℕ} (R : Ω → (Fin n → Ω) → Prop) :
    cardP (fun f : Fin (n + 1) → Ω => R (f 0) fun i => f i.succ)
      = ∑ x : Ω, cardP (fun g : Fin n → Ω => R x g) := by
  have h1 : cardP (fun f : Fin (n + 1) → Ω => R (f 0) fun i => f i.succ)
      = cardP (fun p : Ω × (Fin n → Ω) => R p.1 p.2) := by
    unfold cardP
    refine card_bij' (fun f _ => (f 0, fun i => f i.succ)) (fun p _ => Fin.cons p.1 p.2)
      ?_ ?_ ?_ ?_
    · intro f hf
      simpa using hf
    · intro p hp
      simpa using hp
    · intro f _
      exact Fin.cons_self_tail f
    · intro p _
      simp
  rw [h1]
  unfold cardP
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [card_filter]

variable (q : Ω → Bool)

theorem card_prefix (t : List Ω) (ht : ∀ x ∈ t, q x = true) (n : ℕ) :
    cardP (fun pool : Fin n → Ω => t <+: (List.ofFn pool).filter q)
      = cnt (Fintype.card Ω) (cardP fun x => q x = true) n t.length := by
  induction n generalizing t with
  | zero =>
    cases t with
    | nil => simp [cardP, cnt]
    | cons y t => simp [cardP, cnt]
  | succ n ih =>
    cases t with
    | nil => simp [cardP, cnt_zero]
    | cons y t =>
      have hy : q y = true := ht y (by simp)
      have ht' : ∀ x ∈ t, q x = true := fun x hx => ht x (by simp [hx])
      have hrw : cardP (fun pool : Fin (n + 1) → Ω => (y :: t) <+: (List.ofFn pool).filter q)
          = cardP (fun f : Fin (n + 1) → Ω =>
            (y :: t) <+: (f 0 :: List.ofFn fun i => f i.succ).filter q) :=
        cardP_congr fun f => by rw [List.ofFn_succ]
      rw [hrw, card_split (n := n)
        (fun (x : Ω) (g : Fin n → Ω) => (y :: t) <+: (x :: List.ofFn g).filter q),
        ← sum_filter_add_sum_filter_not univ (fun x => q x = true)]
      have hpos : ∑ x ∈ univ.filter (fun x => q x = true),
          cardP (fun g : Fin n → Ω => (y :: t) <+: (x :: List.ofFn g).filter q)
          = cnt (Fintype.card Ω) (cardP fun x => q x = true) n t.length := by
        rw [sum_eq_single_of_mem y (by simp [hy])]
        · rw [← ih t ht']
          refine cardP_congr fun g => ?_
          rw [List.filter_cons_of_pos hy, List.cons_prefix_cons]
          simp
        · intro x hx hxy
          have hqx : q x = true := (mem_filter.mp hx).2
          refine cardP_eq_zero fun g => ?_
          rw [List.filter_cons_of_pos hqx, List.cons_prefix_cons]
          exact fun h => hxy h.1.symm
      have hneg : ∑ x ∈ univ.filter (fun x => ¬ q x = true),
          cardP (fun g : Fin n → Ω => (y :: t) <+: (x :: List.ofFn g).filter q)
          = (Fintype.card Ω - cardP fun x => q x = true)
            * cnt (Fintype.card Ω) (cardP fun x => q x = true) n (t.length + 1) := by
        have hc : ∀ x ∈ univ.filter (fun x => ¬ q x = true),
            cardP (fun g : Fin n → Ω => (y :: t) <+: (x :: List.ofFn g).filter q)
            = cnt (Fintype.card Ω) (cardP fun x => q x = true) n (t.length + 1) := by
          intro x hx
          have hqx : ¬ q x = true := (mem_filter.mp hx).2
          rw [← List.length_cons (a := y), ← ih (y :: t) ht]
          refine cardP_congr fun g => ?_
          rw [List.filter_cons_of_neg hqx]
        have hn : #(univ.filter fun x => ¬ q x = true)
            = Fintype.card Ω - cardP fun x => q x = true := by
          have h := cardP_not fun x => q x = true
          rw [cardP_eq fun x => ¬ q x = true] at h
          omega
        rw [sum_congr rfl hc, sum_const, smul_eq_mul, hn]
      rw [hpos, hneg, List.length_cons, cnt, add_comm]

omit [Fintype Ω] in
theorem firstW_mem {W : ℕ} {l : List Ω} {m : Fin W → Ω} (h : firstW W (l.filter q) = some m)
    (r : Fin W) : q (m r) = true := by
  have hmem : m r ∈ l.filter q := (firstW_eq_some_iff.mp h).subset (by simp)
  exact (List.mem_filter.mp hmem).2

/-- **Fibre form of the product law.** The pools whose first `W` accepted entries satisfy `Q`
number `cnt · #{m accepted entrywise with Q m}`: every accepted tuple has the same number of
pools above it. -/
theorem card_event (n W : ℕ) (Q : (Fin W → Ω) → Prop) :
    cardP (fun pool : Fin n → Ω => ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ Q m)
      = cnt (Fintype.card Ω) (cardP fun x => q x = true) n W
        * cardP (fun m : Fin W → Ω => (∀ r, q (m r) = true) ∧ Q m) := by
  have hU : (univ.filter fun pool : Fin n → Ω =>
        ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ Q m)
      = (univ.filter fun m : Fin W → Ω => (∀ r, q (m r) = true) ∧ Q m).biUnion
        fun m => univ.filter fun pool : Fin n → Ω =>
          List.ofFn m <+: (List.ofFn pool).filter q := by
    ext pool
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨m, hm, hQ⟩
      exact ⟨m, ⟨firstW_mem q hm, hQ⟩, firstW_eq_some_iff.mp hm⟩
    · rintro ⟨m, ⟨_, hQ⟩, hp⟩
      exact ⟨m, firstW_eq_some_iff.mpr hp, hQ⟩
  rw [cardP_eq, hU, card_biUnion]
  · have hc : ∀ m ∈ univ.filter fun m : Fin W → Ω => (∀ r, q (m r) = true) ∧ Q m,
        #(univ.filter fun pool : Fin n → Ω => List.ofFn m <+: (List.ofFn pool).filter q)
        = cnt (Fintype.card Ω) (cardP fun x => q x = true) n W := by
      intro m hm
      have hq : ∀ x ∈ List.ofFn m, q x = true := by
        intro x hx
        obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).mp hx
        exact (mem_filter.mp hm).2.1 r
      rw [← cardP_eq, card_prefix q (List.ofFn m) hq n, List.length_ofFn]
    rw [sum_congr rfl hc, sum_const, smul_eq_mul, mul_comm, ← cardP_eq]
  · intro m _ m' _ hne
    rw [Function.onFun, disjoint_left]
    intro pool h1 h2
    have e1 := firstW_eq_some_iff.mpr (mem_filter.mp h1).2
    have e2 := firstW_eq_some_iff.mpr (mem_filter.mp h2).2
    exact hne (Option.some.inj (e1.symm.trans e2))

theorem card_all (p : Ω → Prop) (W : ℕ) :
    cardP (fun m : Fin W → Ω => ∀ r, p (m r)) = cardP p ^ W := by
  have h : (univ.filter fun m : Fin W → Ω => ∀ r, p (m r))
      = Fintype.piFinset fun _ : Fin W => univ.filter p := by
    ext m
    simp [Fintype.mem_piFinset]
  rw [cardP_eq, h, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← cardP_eq]

theorem card_success (n W : ℕ) :
    cardP (fun pool : Fin n → Ω => (firstW W ((List.ofFn pool).filter q)).isSome)
      = cnt (Fintype.card Ω) (cardP fun x => q x = true) n W
        * (cardP fun x => q x = true) ^ W := by
  have h := card_event q n W fun _ => True
  rw [cardP_congr (P' := fun m : Fin W → Ω => ∀ r, q (m r) = true) (fun m => by simp),
    card_all (fun x => q x = true) W] at h
  rw [← h]
  refine cardP_congr fun pool => ?_
  rw [Option.isSome_iff_exists]
  simp

omit [Fintype Ω] in
/-- The pool succeeds iff at least `W` of its entries are accepted. The failure event is
`AkitaFilter.poolFail`. -/
theorem success_iff (n W : ℕ) (pool : Fin n → Ω) :
    (firstW W ((List.ofFn pool).filter q)).isSome
      ↔ W ≤ #(univ.filter fun i => q (pool i) = true) := by
  rw [firstW_isSome_iff, ← List.countP_eq_length_filter, List.countP_ofFn]

end Count

/-! ## 3. The product law: given success, the selected entries are independent and uniform -/

section Law

variable {Ω : Type} [Fintype Ω] (q : Ω → Bool) (i : Ω → Prop)

/-- Tuples in the inner set are functions into the subtype. -/
theorem card_inner_tuples (W : ℕ) (Q : (Fin W → Ω) → Prop) :
    cardP (fun m : Fin W → Ω => (∀ r, i (m r)) ∧ Q m)
      = cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1) := by
  rw [cardP_eq, cardP_eq]
  refine card_bij' (fun m h r => ⟨m r, (mem_filter.mp h).2.1 r⟩) (fun m _ r => (m r).1)
    ?_ ?_ ?_ ?_
  · intro m h
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩
  · intro m h
    exact mem_filter.mpr ⟨mem_univ _, fun r => (m r).2, (mem_filter.mp h).2⟩
  · intro m _
    rfl
  · intro m _
    rfl

variable (hi : ∀ x, i x → q x = true)
include hi

theorem card_inner_event (n W : ℕ) (Q : (Fin W → Ω) → Prop) :
    cardP (fun pool : Fin n → Ω =>
        ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ (∀ r, i (m r)) ∧ Q m)
      = cnt (Fintype.card Ω) (cardP fun x => q x = true) n W
        * cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1) := by
  rw [card_event q n W fun m => (∀ r, i (m r)) ∧ Q m, ← card_inner_tuples]
  congr 1
  exact cardP_congr fun m => ⟨fun h => h.2, fun h => ⟨fun r => hi _ (h.1 r), h⟩⟩

/-- **The product law, exact form.** With `a` accepted candidates of which `b` are inner:
`Pr[pool succeeds, all selected inner, Q] · a^W = Pr[pool succeeds] · b^W · Pr_{I^W}[Q]`, where
`Pr_{I^W}` is the law of `W` independent uniform inner candidates. -/
theorem pool_inner_exact (n W : ℕ) (Q : (Fin W → Ω) → Prop) :
    uPr (Fin n → Ω) (fun pool =>
        ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ (∀ r, i (m r)) ∧ Q m)
      * (cardP fun x => q x = true : ℝ) ^ W
      = uPr (Fin n → Ω) (fun pool => (firstW W ((List.ofFn pool).filter q)).isSome)
        * (cardP i : ℝ) ^ W * uPr (Fin W → {x // i x}) (fun m => Q fun r => (m r).1) := by
  have hK : cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1) ≤ cardP i ^ W := by
    rw [← card_inner_tuples, ← card_all]
    exact cardP_mono fun m h => h.1
  have hcard : Fintype.card (Fin W → {x // i x}) = cardP i ^ W := by
    rw [Fintype.card_fun, cardP_subtype, Fintype.card_fin]
  rw [uPr_eq, uPr_eq, uPr_eq, card_inner_event q i hi, card_success, hcard]
  push_cast
  rcases Nat.eq_zero_or_pos (cardP i ^ W) with h0 | hpos
  · have hK0 : cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1) = 0 := by omega
    rw [hK0]
    simp
  · have hb : ((cardP i : ℝ)) ^ W ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp

/-- **The product law, count form.** `Pr[pool succeeds, all selected inner, Q] · a^W =
Pr[pool succeeds] · #{inner tuples with Q}`. -/
theorem pool_inner_count (n W : ℕ) (Q : (Fin W → Ω) → Prop) :
    uPr (Fin n → Ω) (fun pool =>
        ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ (∀ r, i (m r)) ∧ Q m)
      * (cardP fun x => q x = true : ℝ) ^ W
      = uPr (Fin n → Ω) (fun pool => (firstW W ((List.ofFn pool).filter q)).isSome)
        * cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1) := by
  rw [uPr_eq, uPr_eq, card_inner_event q i hi, card_success]
  push_cast
  ring

/-- **The product law, row form.** On the event "the pool succeeds and all `W` selected
candidates are inner", an event of the selection has at most its probability under `W`
independent uniform inner candidates. -/
theorem pool_inner_le (n W : ℕ) (Q : (Fin W → Ω) → Prop) :
    uPr (Fin n → Ω) (fun pool =>
        ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ (∀ r, i (m r)) ∧ Q m)
      ≤ uPr (Fin W → {x // i x}) (fun m => Q fun r => (m r).1) := by
  have hcard : Fintype.card (Fin W → {x // i x}) = cardP i ^ W := by
    rw [Fintype.card_fun, cardP_subtype, Fintype.card_fin]
  have hba : cardP i ≤ cardP fun x => q x = true := cardP_mono hi
  have hS : cnt (Fintype.card Ω) (cardP fun x => q x = true) n W * cardP i ^ W
      ≤ Fintype.card (Fin n → Ω) := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba W)) ?_
    rw [← card_success q n W]
    exact cardP_le_card _
  rw [uPr_eq, uPr_eq, card_inner_event q i hi, hcard]
  rcases Nat.eq_zero_or_pos (Fintype.card (Fin n → Ω)) with hT | hT
  · rw [hT]
    simp only [Nat.cast_zero, div_zero]
    positivity
  rcases Nat.eq_zero_or_pos (cardP i ^ W) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, div_zero]
    have hK : cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1) ≤ cardP i ^ W := by
      rw [← card_inner_tuples, ← card_all]
      exact cardP_mono fun m h => h.1
    have hK0 : cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1) = 0 := by omega
    rw [hK0]
    simp
  · rw [div_le_div_iff₀ (by exact_mod_cast hT) (by exact_mod_cast hpos)]
    have h := Nat.mul_le_mul_left
      (cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1)) hS
    have h' : (cnt (Fintype.card Ω) (cardP fun x => q x = true) n W
        * cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1)) * cardP i ^ W
        ≤ cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1)
          * Fintype.card (Fin n → Ω) := by
      calc _ = cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1)
            * (cnt (Fintype.card Ω) (cardP fun x => q x = true) n W * cardP i ^ W) := by ring
        _ ≤ _ := h
    exact_mod_cast h'

/-- The event `G`: the pool succeeds and all selected candidates are inner. -/
theorem pool_G_eq (n W : ℕ) :
    uPr (Fin n → Ω) (fun pool =>
        ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ ∀ r, i (m r))
      * (cardP fun x => q x = true : ℝ) ^ W
      = uPr (Fin n → Ω) (fun pool => (firstW W ((List.ofFn pool).filter q)).isSome)
        * (cardP i : ℝ) ^ W := by
  have h1 := card_event q n W fun m => ∀ r, i (m r)
  rw [cardP_congr (P' := fun m : Fin W → Ω => ∀ r, i (m r))
    (fun m => ⟨fun h => h.2, fun h => ⟨fun r => hi _ (h r), h⟩⟩), card_all] at h1
  rw [uPr_eq, uPr_eq, h1, card_success]
  push_cast
  ring

/-- **The bound on `G^c`.** If the pool succeeds with probability at least `1 − ε` and the inner
candidates are at least a `1 − η` fraction of the accepted ones, then `Pr[G^c] ≤ 1 − (1 − ε)(1 − η)^W`.
This is `Pr[G_h^c] ≤ 1 − g_k` of `completeness.md` Section 2.3. -/
theorem pool_notG_le (n W : ℕ) {ε η : ℝ} (hη : η ≤ 1)
    (ha : 0 < cardP fun x => q x = true)
    (hs : 1 - ε ≤ uPr (Fin n → Ω) fun pool => (firstW W ((List.ofFn pool).filter q)).isSome)
    (hr : (1 - η) * (cardP fun x => q x = true : ℝ) ≤ cardP i) :
    uPr (Fin n → Ω) (fun pool =>
        ¬ ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ ∀ r, i (m r))
      ≤ 1 - (1 - ε) * (1 - η) ^ W := by
  have hne : Nonempty Ω := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : cardP (fun x : Ω => q x = true) = 0 := cardP_eq_zero fun x => (hemp.false x).elim
    omega
  have haR : (0 : ℝ) < (cardP fun x => q x = true : ℝ) := by exact_mod_cast ha
  rw [uPr_not]
  have hG := pool_G_eq q i hi n W
  have hpow : (1 - η) ^ W * (cardP fun x => q x = true : ℝ) ^ W ≤ (cardP i : ℝ) ^ W := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) haR.le) hr W
  have h1 : (1 - ε) * (1 - η) ^ W * (cardP fun x => q x = true : ℝ) ^ W
      ≤ uPr (Fin n → Ω) (fun pool =>
        ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ ∀ r, i (m r))
        * (cardP fun x => q x = true : ℝ) ^ W := by
    rw [hG, mul_assoc]
    exact mul_le_mul hs hpow (mul_nonneg (pow_nonneg (by linarith) W) (pow_nonneg haR.le W))
      (uPr_nonneg _ _)
  have h2 := le_of_mul_le_mul_right h1 (pow_pos haR W)
  linarith

end Law
