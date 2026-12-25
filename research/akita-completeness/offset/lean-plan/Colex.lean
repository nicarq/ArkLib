import Mathlib

/-! The colex law of the L1 to L3 masks: `range.md` H1 and H2.

The model (`Model.lean`) decodes a 129-bit candidate as a 98-bit colexicographic rank and 31 sign
bits (`mask31`). `TopRows.lean` works with the uniform law on the union of the 30 cylinders `cyls`
with independent fair signs (`maskE`). This file proves that they are the same law.

Main statements: `sum_colex_lt` (the sets below a threshold set in colex order are a disjoint
union of cylinders, one per element of the threshold), `sum_colexSet_prefix` (the first ranks are
exactly the sets below the threshold), `colex_first_ranks` and `colex_first_ranks_suppE` (the first
`2^98` ranks of the 31-subsets of 128 positions are the union of `cyls`), `cyl_multiplicity_le_one`
(the cylinders are disjoint), `signs_fair` (the 31 sign bits are fair signs on the support),
`mask31_law` and `mask31_rows_law` (the law of `mask31` on a uniform 129-bit candidate is
`TopRows.maskE`, also for independent rows), `incl_count` and `sum_incl` (the inclusion
probabilities `π_k` and `Σ π_k = 31`), `wstar_le` and `wstar_attained` (`W*`), `top56_le` (the 56
largest `π_k`).

The blocks `TopRows` and `AkitaOffset.C1` below are copied verbatim from `TopRows.lean` and
`Model.lean` by `colex/build.sh`, because the check script takes one file. -/

open Finset

namespace TopRows

/-- A cylinder of the colex order: the support holds the positions `fx` and a uniformly random
`kk`-subset of `[0, a)`. -/
structure Cyl where
  /-- The fixed positions, all at least `a`. -/
  fx : List ℕ
  /-- The free positions are `[0, a)`. -/
  a : ℕ
  /-- The number of free positions in the support. -/
  kk : ℕ

/-- The cylinders of the first `2^98` supports of weight 31 in colex order (`budget.CYL`). -/
def cyls : List Cyl := [
  ⟨[], 126, 31⟩,
  ⟨[126], 122, 30⟩,
  ⟨[126, 122], 121, 29⟩,
  ⟨[126, 122, 121], 114, 28⟩,
  ⟨[126, 122, 121, 114], 104, 27⟩,
  ⟨[126, 122, 121, 114, 104], 100, 26⟩,
  ⟨[126, 122, 121, 114, 104, 100], 92, 25⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92], 91, 24⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91], 85, 23⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85], 81, 22⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81], 80, 21⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80], 77, 20⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77], 74, 19⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74], 72, 18⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72], 71, 17⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71], 64, 16⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64], 54, 15⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54], 53, 14⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53], 51, 13⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51], 49, 12⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49], 45, 11⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45], 44, 10⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44], 41, 9⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44, 41], 36, 8⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44, 41, 36], 34, 7⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44, 41, 36, 34], 25, 6⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44, 41, 36, 34, 25], 20, 5⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44, 41, 36, 34, 25, 20], 17, 4⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44, 41, 36, 34, 25, 20, 17], 8, 3⟩,
  ⟨[126, 122, 121, 114, 104, 100, 92, 91, 85, 81, 80, 77, 74, 72, 71, 64, 54, 53, 51, 49, 45, 44, 41, 36, 34, 25, 20, 17, 8], 4, 2⟩]

theorem cyls_valid : ∀ c ∈ cyls, c.kk ≤ c.a ∧ 0 < c.a ∧ c.a ≤ 128 ∧ c.fx.length + c.kk = 31 ∧
    c.fx.Nodup ∧ ∀ f ∈ c.fx, c.a ≤ f ∧ f < 128 := by decide

/-- The fixed positions of a cylinder. -/
def Cyl.fixed (c : Cyl) : Finset (Fin 128) := univ.filter fun i => i.val ∈ c.fx

/-- The free positions of a cylinder. -/
def Cyl.free (c : Cyl) : Finset (Fin 128) := univ.filter fun i => i.val < c.a

/-- The expectation over the support of an L0 to L3 mask: the uniform law on the union of the
cylinders, which has `2^98` elements (`suppE_one`). -/
noncomputable def suppE (F : Finset (Fin 128) → ℝ) : ℝ :=
  (cyls.map fun c => ∑ A ∈ c.free.powersetCard c.kk, F (c.fixed ∪ A)).sum / 2 ^ 98

/-- The mask polynomial with support `A` and signs `e`. -/
def maskOf (A : Finset (Fin 128)) (e : Fin 128 → Bool) (i : Fin 128) : ℤ :=
  if i ∈ A then (if e i then 1 else -1) else 0

/-- The expectation over one L0 to L3 mask: a support from the cylinder law and independent
fair signs. -/
noncomputable def maskE (F : (Fin 128 → ℤ) → ℝ) : ℝ :=
  suppE fun A => (∑ e : Fin 128 → Bool, F (maskOf A e)) / 2 ^ 128

end TopRows

namespace AkitaOffset
namespace C1

section

open scoped Classical

/-- Logical weights: `PᵀP = diag(w)`. -/
def wLog (j : ℕ) : ℤ := if j % 4 = 0 then 1 else 2

/-- The `m`-subsets of `Fin n` in the colexicographic order. -/
def colexSets (n m : ℕ) : Finset (Colex (Finset (Fin n))) :=
  (powersetCard m (univ : Finset (Fin n))).map toColex.toEmbedding

/-- The subset of colexicographic rank `r`; empty when `r` is out of range. -/
def colexSet (n m r : ℕ) : Finset (Fin n) :=
  if h : r < #(colexSets n m) then ofColex ((colexSets n m).orderEmbOfFin rfl ⟨r, h⟩)
  else ∅

/-- A signed set: the sign of the `t`-th smallest position is bit `t` of `signs`. -/
def signedMask {n : ℕ} (S : Finset (Fin n)) (signs : ℕ) (i : Fin n) : ℤ :=
  if i ∈ S then (if signs.testBit #(S.filter (· < i)) then -1 else 1) else 0

/-- L11: a candidate of the 31-of-128 family. Its low 31 bits are the signs and the other bits
are the colexicographic rank of the support. -/
def mask31 (cand : ℕ) : Fin 128 → ℤ :=
  signedMask (colexSet 128 31 (cand / 2 ^ 31)) (cand % 2 ^ 31)

/-- The rank of a candidate is the rank of a support. -/
def inRange31 (cand : ℕ) : Prop := cand / 2 ^ 31 < #(colexSets 128 31)

end

end C1
end AkitaOffset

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

section Signs

/-- Bit 1 is the sign `-1` (`signedMask`), which `maskOf` writes as `false`. -/
def bitSign : Fin 2 ≃ Bool where
  toFun x := decide (x = 0)
  invFun b := if b then 0 else 1
  left_inv := by decide
  right_inv := by decide

theorem testBit_digits {k : ℕ} (d : Fin k → Fin 2) (j : Fin k) :
    (finFunctionFinEquiv d).val.testBit j.val = decide (d j = 1) := by
  have h1 : (finFunctionFinEquiv.symm (finFunctionFinEquiv d)) j = d j := by
    rw [Equiv.symm_apply_apply]
  have h2 : ((finFunctionFinEquiv.symm (finFunctionFinEquiv d)) j).val =
      (finFunctionFinEquiv d).val / 2 ^ j.val % 2 := rfl
  rw [Nat.testBit_eq_decide_div_mod_eq, ← h2, h1]
  exact decide_eq_decide.mpr (by rw [Fin.ext_iff]; rfl)

/-- A mask with support `A` whose signs are indexed by the positions of `A`. -/
def maskOn (A : Finset (Fin 128)) (σ : A → Bool) (i : Fin 128) : ℤ :=
  if h : i ∈ A then (if σ ⟨i, h⟩ then 1 else -1) else 0

theorem signedMask_digits (A : Finset (Fin 128)) (d : Fin #A → Fin 2) :
    signedMask A (finFunctionFinEquiv d).val =
      maskOn A (Equiv.arrowCongr (A.orderIsoOfFin rfl).toEquiv bitSign d) := by
  funext i
  unfold signedMask maskOn
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, ↓reduceDIte]
    obtain ⟨j, hj⟩ := (A.orderIsoOfFin rfl).surjective ⟨i, hi⟩
    have hij : i = A.orderEmbOfFin rfl j := by
      rw [← coe_orderIsoOfFin_apply, hj]
    have hsymm : (A.orderIsoOfFin rfl).toEquiv.symm ⟨i, hi⟩ = j := by
      rw [← hj]
      exact (A.orderIsoOfFin rfl).symm_apply_apply j
    have hrank : #(A.filter (· < i)) = j.val := by
      rw [hij]
      exact card_filter_lt_orderEmb A rfl j
    rw [hrank, testBit_digits, Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_apply,
      hsymm]
    rcases Fin.exists_fin_two.mp ⟨d j, rfl⟩ with h | h <;> rw [h] <;> rfl
  · simp only [hi, ↓reduceIte, ↓reduceDIte]

theorem maskOf_eq_maskOn (A : Finset (Fin 128)) (e : Fin 128 → Bool) :
    maskOf A e = maskOn A fun a => e a.val := by
  funext i
  unfold maskOf maskOn
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, ↓reduceDIte]
  · simp only [hi, ↓reduceIte, ↓reduceDIte]

/-- **`range.md` H1, fair signs.** For a support `A`, the masks `signedMask A s` over all sign
words `s < 2^#A` are the masks `maskOf A e` over all sign patterns `e`, each obtained from
`2^(128 − #A)` patterns. So uniform sign bits give independent fair signs on the support. -/
theorem signs_fair (A : Finset (Fin 128)) (F : (Fin 128 → ℤ) → ℝ) :
    ∑ e : Fin 128 → Bool, F (maskOf A e) =
      2 ^ (128 - #A) * ∑ s ∈ range (2 ^ #A), F (signedMask A s) := by
  have h1 : ∑ s ∈ range (2 ^ #A), F (signedMask A s) = ∑ σ : A → Bool, F (maskOn A σ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun s => F (signedMask A s)) (2 ^ #A),
      ← Equiv.sum_comp finFunctionFinEquiv,
      ← Equiv.sum_comp (Equiv.arrowCongr (A.orderIsoOfFin rfl).toEquiv bitSign)]
    exact sum_congr rfl fun d _ => by rw [signedMask_digits]
  have h2 : ∑ e : Fin 128 → Bool, F (maskOf A e) =
      ∑ p : (A → Bool) × ({x // x ∉ A} → Bool), F (maskOn A p.1) := by
    rw [← Equiv.sum_comp (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ => Bool)]
    exact sum_congr rfl fun e _ => by rw [maskOf_eq_maskOn]; rfl
  have h3 : Fintype.card ({x // x ∉ A} → Bool) = 2 ^ (128 - #A) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe]
  rw [h2, Fintype.sum_prod_type, h1, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [sum_const, card_univ, h3, nsmul_eq_mul]
  rw [Nat.cast_pow, Nat.cast_ofNat]

theorem sum_div_mod {M : Type*} [AddCommMonoid M] (a b : ℕ) (hb : 0 < b) (G : ℕ → ℕ → M) :
    ∑ c ∈ range (a * b), G (c / b) (c % b) = ∑ r ∈ range a, ∑ s ∈ range b, G r s := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun p => p.1 * b + p.2) (fun c => (c / b, c % b)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, s⟩ h
    rw [mem_product, mem_range, mem_range] at h
    rw [mem_range]
    calc r * b + s < r * b + b := by omega
      _ = (r + 1) * b := by ring
      _ ≤ a * b := Nat.mul_le_mul_right b h.1
  · intro c hc
    rw [mem_range] at hc
    rw [mem_product, mem_range, mem_range]
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt _ hb⟩
  · rintro ⟨r, s⟩ h
    rw [mem_product, mem_range, mem_range] at h
    simp only
    rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt h.2,
      Nat.mod_eq_of_lt h.2, zero_add]
  · intro c _
    exact Nat.div_add_mod' c b
  · rintro ⟨r, s⟩ h
    rw [mem_product, mem_range, mem_range] at h
    simp only
    rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt h.2,
      Nat.mod_eq_of_lt h.2, zero_add]

/-- Every 129-bit candidate decodes: its rank is the rank of a support. -/
theorem mask31_inRange (c : Fin (2 ^ 129)) : inRange31 c.val :=
  rank_lt _ (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq c.2 (by norm_num)))

/-- **`range.md` H1 and H2 for the model.** The mask `mask31` of a uniform 129-bit candidate
(the L1, L2 and L3 challenge answer of `Model.lean`) has the law `TopRows.maskE`: a support
uniform on the union of the cylinders `cyls` and independent fair signs. -/
theorem mask31_law (F : (Fin 128 → ℤ) → ℝ) :
    (∑ c : Fin (2 ^ 129), F (mask31 c.val)) / 2 ^ 129 = maskE F := by
  have hrow : ∀ r ∈ range (2 ^ 98), ∑ s ∈ range (2 ^ 31), F (signedMask (colexSet 128 31 r) s) =
      2 ^ 31 * ((∑ e : Fin 128 → Bool, F (maskOf (colexSet 128 31 r) e)) / 2 ^ 128) := by
    intro r hr
    have hcard : #(colexSet 128 31 r) = 31 := card_colexSet (rank_lt r (mem_range.mp hr))
    rw [signs_fair, hcard]
    norm_num
    ring
  rw [Fin.sum_univ_eq_sum_range (fun c => F (mask31 c)) (2 ^ 129)]
  unfold mask31
  rw [show (2 : ℕ) ^ 129 = 2 ^ 98 * 2 ^ 31 by norm_num,
    sum_div_mod (2 ^ 98) (2 ^ 31) (by positivity)
      (fun r s => F (signedMask (colexSet 128 31 r) s)),
    sum_congr rfl hrow, ← mul_sum,
    colex_first_ranks fun B => (∑ e : Fin 128 → Bool, F (maskOf B e)) / 2 ^ 128,
    show (2 : ℝ) ^ 129 = 2 ^ 31 * 2 ^ 98 by norm_num, mul_div_mul_left _ _ (by positivity)]
  rfl

/-- Independent rows: for a product of functions of the masks of independent uniform candidates,
the expectation is the product of the `maskE` expectations. -/
theorem mask31_rows_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → (Fin 128 → ℤ) → ℝ) :
    (∑ a : ι → Fin (2 ^ 129), ∏ r, f r (mask31 (a r).val)) / (2 ^ 129) ^ Fintype.card ι =
      ∏ r, maskE (f r) := by
  simp_rw [← mask31_law]
  rw [prod_div_distrib, prod_const, card_univ, prod_univ_sum, Fintype.piFinset_univ]

end Signs

section Counts

/-- The binomial coefficient in a form the kernel evaluates quickly. -/
def chooseD (a k : ℕ) : ℕ := a.descFactorial k / k.factorial

theorem chooseD_eq (a k : ℕ) : chooseD a k = a.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial a k).symm

/-- The number of ranks below `2^98` whose support holds position `k` (`budget.PI` times `2^98`):
all of a cylinder that fixes `k`, and `C(a − 1, kk − 1)` of a cylinder with `k` free. -/
def inclCount (k : ℕ) : ℕ :=
  (cyls.map fun c => (if k ∈ c.fx then chooseD c.a c.kk else 0) +
    (if k < c.a then chooseD (c.a - 1) (c.kk - 1) else 0)).sum

theorem card_powersetCard_mem {α : Type*} [DecidableEq α] (s : Finset α) (k : α) (hk : k ∈ s)
    (m : ℕ) : #((powersetCard (m + 1) s).filter fun A => k ∈ A) = (#s - 1).choose m := by
  have hni : k ∉ s.erase k := notMem_erase k s
  conv_lhs => rw [← insert_erase hk, powersetCard_succ_insert hni, filter_union]
  have h1 : (powersetCard (m + 1) (s.erase k)).filter (fun A => k ∈ A) = ∅ :=
    filter_eq_empty_iff.mpr fun A hA hkA => hni ((mem_powersetCard.mp hA).1 hkA)
  have h2 : ((powersetCard m (s.erase k)).image (insert k)).filter (fun A => k ∈ A) =
      (powersetCard m (s.erase k)).image (insert k) :=
    filter_true_of_mem fun A hA => by
      obtain ⟨B, -, rfl⟩ := mem_image.mp hA
      exact mem_insert_self k B
  rw [h1, h2, empty_union, card_image_of_injOn, card_powersetCard, card_erase_of_mem hk]
  intro A hA B hB hAB
  have hA' : k ∉ A := fun h => hni ((mem_powersetCard.mp hA).1 h)
  have hB' : k ∉ B := fun h => hni ((mem_powersetCard.mp hB).1 h)
  have hAB' : insert k A = insert k B := hAB
  rw [← erase_insert hA', ← erase_insert hB', hAB']

theorem cyls_kk_pos : ∀ c ∈ cyls, 1 ≤ c.kk := by decide

/-- **The inclusion counts.** Position `k` lies in the support of exactly `inclCount k` of the
first `2^98` ranks, so `π_k = inclCount k / 2^98`. -/
theorem incl_count (k : Fin 128) :
    ∑ r ∈ range (2 ^ 98), (if k ∈ colexSet 128 31 r then 1 else 0) = inclCount k.val := by
  rw [colex_first_ranks fun S => if k ∈ S then 1 else 0]
  unfold inclCount
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  obtain ⟨-, -, -, -, -, h4⟩ := cyls_valid c hc
  have hfree := card_free c hc
  by_cases hfx : k.val ∈ c.fx
  · have hk : k ∈ c.fixed := by simp [Cyl.fixed, hfx]
    have hlt : ¬ k.val < c.a := not_lt.mpr (h4 _ hfx).1
    simp only [hfx, hlt, ↓reduceIte, add_zero, mem_union, hk, true_or, sum_const, smul_eq_mul,
      mul_one, card_powersetCard, hfree, chooseD_eq]
  · have hk : k ∉ c.fixed := by simp [Cyl.fixed, hfx]
    by_cases hlt : k.val < c.a
    · have hkf : k ∈ c.free := by simp [Cyl.free, hlt]
      obtain ⟨m, hm⟩ : ∃ m, c.kk = m + 1 := ⟨c.kk - 1, by have := cyls_kk_pos c hc; omega⟩
      simp only [hfx, hlt, ↓reduceIte, zero_add, mem_union, hk, false_or, chooseD_eq]
      rw [← card_filter, hm, card_powersetCard_mem _ k hkf, hfree, Nat.add_sub_cancel]
    · have hkf : ∀ A ∈ c.free.powersetCard c.kk, k ∉ A := fun A hA hkA => by
        have := (mem_powersetCard.mp hA).1 hkA
        simp [Cyl.free] at this
        exact hlt this
      simp only [hfx, hlt, ↓reduceIte, add_zero, mem_union, hk, false_or]
      exact sum_eq_zero fun A hA => by simp [hkf A hA]

/-- The inclusion probability of position `k` under the support law `TopRows.suppE`. -/
theorem suppE_mem (k : Fin 128) :
    suppE (fun S => if k ∈ S then 1 else 0) = (inclCount k.val : ℝ) / 2 ^ 98 := by
  rw [← colex_first_ranks_suppE, ← incl_count k]
  push_cast
  rfl

/-- The values of `inclCount` at positions 0 to 127, written by `colex/numbers.py`. -/
def inclTab : List ℕ := [
  77919807135636095291163848814, 77919807135636095291163848814, 77919807135636095291163848814,
  77919807135636095291163848814, 77919807135636095291163848811, 77919807135636095291163848811,
  77919807135636095291163848811, 77919807135636095291163848811, 77919807135636095291163848796,
  77919807135636095291163848790, 77919807135636095291163848790, 77919807135636095291163848790,
  77919807135636095291163848790, 77919807135636095291163848790, 77919807135636095291163848790,
  77919807135636095291163848790, 77919807135636095291163848790, 77919807135636095291163848292,
  77919807135636095291163848230, 77919807135636095291163848230, 77919807135636095291163846796,
  77919807135636095291163844354, 77919807135636095291163844354, 77919807135636095291163844354,
  77919807135636095291163844354, 77919807135636095291163819796, 77919807135636095291163801850,
  77919807135636095291163801850, 77919807135636095291163801850, 77919807135636095291163801850,
  77919807135636095291163801850, 77919807135636095291163801850, 77919807135636095291163801850,
  77919807135636095291163801850, 77919807135636095291162889328, 77919807135636095291162694282,
  77919807135636095291161544424, 77919807135636095291155969762, 77919807135636095291155969762,
  77919807135636095291155969762, 77919807135636095291155969762, 77919807135636095291114900079,
  77919807135636095291079065077, 77919807135636095291079065077, 77919807135636095290901321649,
  77919807135636095290901321649, 77919807135636095288033886304, 77919807135636095288033886304,
  77919807135636095288033886304, 77919807135636095278456717191, 77919807135636095265438685936,
  77919807135636095249320800927, 77919807135636095144039034836, 77919807135636095090567411027,
  77919807135636095090567411027, 77919807135636092105045571036, 77919807135636092105045571036,
  77919807135636092105045571036, 77919807135636092105045571036, 77919807135636092105045571036,
  77919807135636092105045571036, 77919807135636092105045571036, 77919807135636092105045571036,
  77919807135636092105045571036, 77919807135635981613160796252, 77919807135635969973311301141,
  77919807135635969973311301141, 77919807135635969973311301141, 77919807135635969973311301141,
  77919807135635969973311301141, 77919807135635969973311301141, 77919807135633990050217541612,
  77919807135633990050217541612, 77919807135623131860989571061, 77919807135620430457203350668,
  77919807135568140178209796677, 77919807135568140178209796677, 77919807135452147638471259132,
  77919807135185679226545952277, 77919807135185679226545952277, 77919807134273135195717929332,
  77919807134273135195717929332, 77919807122433288856423466337, 77919807122433288856423466337,
  77919807122433288856423466337, 77919807077766834157709759412, 77919807028737298530209306817,
  77919807028737298530209306817, 77919807028737298530209306817, 77919807028737298530209306817,
  77919807028737298530209306817, 77919805848266288637507758412, 77919805848266288637507758412,
  77919799478180689219198977192, 77919799478180689219198977192, 77919799478180689219198977192,
  77919799478180689219198977192, 77919799478180689219198977192, 77919799478180689219198977192,
  77919799478180689219198977192, 77919645946034844698329076652, 77919617588728398966358215564,
  77919617588728398966358215564, 77919617588728398966358215564, 77918654194728679731199373640,
  77917926262605733026764044752, 77917926262605733026764044752, 77917926262605733026764044752,
  77917926262605733026764044752, 77917926262605733026764044752, 77917926262605733026764044752,
  77917926262605733026764044752, 77917926262605733026764044752, 77917926262605733026764044752,
  77840591801262951076360313912, 77833349131482328160154845600, 77833349131482328160154845600,
  77833349131482328160154845600, 77833349131482328160154845600, 77833349131482328160154845600,
  77833349131482328160154845600, 76420984463658869916782064728, 76420984463658869916782064728,
  68709433170709712286699239600, 68709433170709712286699239600, 68709433170709712286699239600,
  37642050718043681079849859744, 0]
theorem inclTab_eq : (List.range 128).map inclCount = inclTab := by decide +kernel

theorem inclCount_tab (x : ℕ) (hx : x < 128) : inclCount x = inclTab.getD x 0 := by
  rw [← inclTab_eq]
  simp [hx]

theorem inclCount_shift (i j : Fin 128) :
    inclCount ((j.val + 128 - i.val) % 128) = inclTab.getD ((j.val + 128 - i.val) % 128) 0 :=
  inclCount_tab _ (Nat.mod_lt _ (by norm_num))

/-- `Σ_k π_k = 31`. -/
theorem sum_incl : ∑ k : Fin 128, inclCount k.val = 31 * 2 ^ 98 := by
  have h : ∑ k : Fin 128, inclTab.getD k.val 0 = 31 * 2 ^ 98 := by decide +kernel
  rw [← h]
  exact sum_congr rfl fun k _ => inclCount_tab k.val k.2

/-- `π_k` in the form of `budget.PI`: the cylinder weights `C(a, kk) / 2^98` times 1 on a fixed
position and `kk / a` on a free one. -/
theorem incl_eq_budget (k : ℕ) :
    (inclCount k : ℚ) / 2 ^ 98 =
      (cyls.map fun c => (c.a.choose c.kk : ℚ) / 2 ^ 98 *
        ((if k ∈ c.fx then 1 else 0) + (if k < c.a then (c.kk : ℚ) / c.a else 0))).sum := by
  have hdiv : ∀ (l : List Cyl) (f : Cyl → ℚ) (d : ℚ),
      (l.map f).sum / d = (l.map fun x => f x / d).sum := by
    intro l f d
    induction l with
    | nil => simp
    | cons x l ih => simp [add_div, ih]
  unfold inclCount
  rw [Nat.cast_list_sum, List.map_map, hdiv]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  obtain ⟨-, h2, -⟩ := cyls_valid c hc
  have h1 := cyls_kk_pos c hc
  have hch : ((c.a - 1).choose (c.kk - 1) : ℚ) = (c.a.choose c.kk : ℚ) * c.kk / c.a := by
    have h := Nat.add_one_mul_choose_eq (c.a - 1) (c.kk - 1)
    rw [Nat.sub_add_cancel h2, Nat.sub_add_cancel h1] at h
    have ha : (c.a : ℚ) ≠ 0 := by exact_mod_cast h2.ne'
    rw [eq_div_iff ha]
    exact_mod_cast (by rw [mul_comm]; exact h)
  simp only [Function.comp_apply, chooseD_eq]
  push_cast
  rw [hch]
  split_ifs <;> ring

/-- `W* = max_i Σ_j w_j π_{j−i} ≤ 54.407603` (`budget.WSTAR`), with the logical weights `wLog`. -/
theorem wstar_le (i : Fin 128) :
    (∑ j : Fin 128, wLog j.val * (inclCount ((j.val + 128 - i.val) % 128) : ℤ)) * 10 ^ 6 ≤
      54407603 * 2 ^ 98 := by
  have h : ∀ i : Fin 128,
      (∑ j : Fin 128, wLog j.val * (inclTab.getD ((j.val + 128 - i.val) % 128) 0 : ℤ)) * 10 ^ 6 ≤
        54407603 * 2 ^ 98 := by
    decide +kernel
  simp only [inclCount_shift]
  exact h i

/-- The maximum is attained at shift 1: `W* = 17242457540321941940625981548854 / 2^98`. -/
theorem wstar_attained :
    ∑ j : Fin 128, wLog j.val * (inclCount ((j.val + 128 - (1 : Fin 128).val) % 128) : ℤ) =
      17242457540321941940625981548854 ∧
    ∀ i : Fin 128, ∑ j : Fin 128, wLog j.val * (inclCount ((j.val + 128 - i.val) % 128) : ℤ) ≤
      17242457540321941940625981548854 := by
  have h : ∑ j : Fin 128,
        wLog j.val * (inclTab.getD ((j.val + 128 - (1 : Fin 128).val) % 128) 0 : ℤ) =
        17242457540321941940625981548854 ∧
      ∀ i : Fin 128,
        ∑ j : Fin 128, wLog j.val * (inclTab.getD ((j.val + 128 - i.val) % 128) 0 : ℤ) ≤
          17242457540321941940625981548854 := by
    decide +kernel
  simp only [inclCount_shift]
  exact h

theorem scaled_sum_le (w : Fin 128 → ℤ) (g : Fin 128 → ℕ)
    (h : (∑ j : Fin 128, w j * (g j : ℤ)) * 10 ^ 6 ≤ 54407603 * 2 ^ 98) :
    ∑ j : Fin 128, (w j : ℝ) * ((g j : ℝ) / 2 ^ 98) ≤ 54.407603 := by
  have hR : ((∑ j : Fin 128, w j * (g j : ℤ) : ℤ) : ℝ) * 10 ^ 6 ≤ 54407603 * 2 ^ 98 := by
    exact_mod_cast h
  have e : ∑ j : Fin 128, (w j : ℝ) * ((g j : ℝ) / 2 ^ 98) =
      ((∑ j : Fin 128, w j * (g j : ℤ) : ℤ) : ℝ) / 2 ^ 98 := by
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  rw [e, div_le_iff₀ (by positivity)]
  norm_num at hR ⊢
  linarith

/-- `W* ≤ 54.407603` over the reals, with `π_k = inclCount k / 2^98`. -/
theorem wstar_real (i : Fin 128) :
    ∑ j : Fin 128, (wLog j.val : ℝ) * ((inclCount ((j.val + 128 - i.val) % 128) : ℝ) / 2 ^ 98) ≤
      54.407603 :=
  scaled_sum_le (fun j => wLog j.val) (fun j => inclCount ((j.val + 128 - i.val) % 128))
    (wstar_le i)

/-- The 56 largest `π_k`: with the 56th largest count as threshold, `56 τ + Σ_k (count_k − τ)⁺`
is their sum, and `30 · 256` times it is at most `105,744.44 · 2^98`. -/
theorem top56_nat :
    30 * 256 * (56 * 77919807135636092105045571036 +
      ∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036)) * 100 ≤
      10574444 * 2 ^ 98 := by
  have h : 30 * 256 * (56 * 77919807135636092105045571036 +
      ∑ k : Fin 128, (inclTab.getD k.val 0 - 77919807135636092105045571036)) * 100 ≤
      10574444 * 2 ^ 98 := by decide +kernel
  have e : ∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) =
      ∑ k : Fin 128, (inclTab.getD k.val 0 - 77919807135636092105045571036) :=
    sum_congr rfl fun k _ => by rw [inclCount_tab k.val k.2]
  rw [e]
  exact h

/-- **The second moment of a top coefficient** (`completeness.md` Lemma 7.3, step 2). For squared
cell entries `x_k ∈ [0, 256]` of total at most `56 · 256`, thirty rows give
`30 · Σ_k π_k x_k ≤ 105,744.44`. -/
theorem top_energy_le (x : Fin 128 → ℝ) (h0 : ∀ k, 0 ≤ x k) (h1 : ∀ k, x k ≤ 256)
    (hs : ∑ k, x k ≤ 56 * 256) :
    30 * ∑ k : Fin 128, (inclCount k.val : ℝ) / 2 ^ 98 * x k ≤ 105744.44 := by
  have hk : ∀ k : Fin 128, (inclCount k.val : ℝ) * x k ≤
      (77919807135636092105045571036 : ℝ) * x k +
        ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) * 256 := by
    intro k
    have h2 : (inclCount k.val : ℝ) ≤ (77919807135636092105045571036 : ℝ) +
        ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) := by
      exact_mod_cast (le_add_tsub : inclCount k.val ≤ 77919807135636092105045571036 +
        (inclCount k.val - 77919807135636092105045571036))
    calc (inclCount k.val : ℝ) * x k
        ≤ ((77919807135636092105045571036 : ℝ) +
            ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ)) * x k :=
          mul_le_mul_of_nonneg_right h2 (h0 k)
      _ = (77919807135636092105045571036 : ℝ) * x k +
            ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) * x k := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (h1 k)
            (Nat.cast_nonneg (α := ℝ) (inclCount k.val - 77919807135636092105045571036))
          linarith
  have hsum : ∑ k : Fin 128, (inclCount k.val : ℝ) * x k ≤
      (77919807135636092105045571036 : ℝ) * (56 * 256) + 256 *
        ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ) := by
    calc ∑ k : Fin 128, (inclCount k.val : ℝ) * x k
        ≤ ∑ k : Fin 128, ((77919807135636092105045571036 : ℝ) * x k +
            ((inclCount k.val - 77919807135636092105045571036 : ℕ) : ℝ) * 256) :=
          sum_le_sum fun k _ => hk k
      _ = (77919807135636092105045571036 : ℝ) * ∑ k, x k + 256 *
            ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ) := by
          rw [sum_add_distrib, ← mul_sum, ← sum_mul, Nat.cast_sum]
          ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hs
            (by positivity : (0 : ℝ) ≤ 77919807135636092105045571036)
          linarith
  have hR : (30 * 256 * (56 * 77919807135636092105045571036 +
      ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ)) * 100 : ℝ) ≤
      10574444 * 2 ^ 98 := by exact_mod_cast top56_nat
  have e : ∑ k : Fin 128, (inclCount k.val : ℝ) / 2 ^ 98 * x k =
      (∑ k : Fin 128, (inclCount k.val : ℝ) * x k) / 2 ^ 98 := by
    rw [sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [e, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  revert hsum hR
  generalize ∑ k : Fin 128, (inclCount k.val : ℝ) * x k = S
  generalize ((∑ k : Fin 128, (inclCount k.val - 77919807135636092105045571036) : ℕ) : ℝ) = E
  intro hsum hR
  norm_num at hR ⊢
  linarith

/-- The second moment of a mask coefficient is its inclusion probability. -/
theorem maskE_sq (k : Fin 128) :
    maskE (fun c => ((c k : ℤ) : ℝ) ^ 2) = (inclCount k.val : ℝ) / 2 ^ 98 := by
  rw [← suppE_mem]
  unfold maskE
  refine congrArg suppE (funext fun A => ?_)
  by_cases hk : k ∈ A
  · have h : ∀ e : Fin 128 → Bool, ((maskOf A e k : ℤ) : ℝ) ^ 2 = 1 := by
      intro e
      cases he : e k <;> simp [maskOf, hk, he]
    rw [sum_congr rfl fun e _ => h e]
    simp only [hk, ↓reduceIte, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (by positivity)
  · have h : ∀ e : Fin 128 → Bool, ((maskOf A e k : ℤ) : ℝ) ^ 2 = 0 := by
      intro e
      simp [maskOf, hk]
    rw [sum_congr rfl fun e _ => h e]
    simp [hk]

/-- Fair signs: distinct mask coefficients are uncorrelated. -/
theorem maskE_cross (k l : Fin 128) (hkl : k ≠ l) :
    maskE (fun c => ((c k : ℤ) : ℝ) * ((c l : ℤ) : ℝ)) = 0 := by
  have hflip : Function.Involutive fun e : Fin 128 → Bool => Function.update e k (!e k) := by
    intro e
    funext i
    by_cases hi : i = k
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  have hzero : ∀ A : Finset (Fin 128),
      ∑ e : Fin 128 → Bool, ((maskOf A e k : ℤ) : ℝ) * ((maskOf A e l : ℤ) : ℝ) = 0 := by
    intro A
    have h1 := hflip.bijective.sum_comp fun e : Fin 128 → Bool =>
      ((maskOf A e k : ℤ) : ℝ) * ((maskOf A e l : ℤ) : ℝ)
    have h2 : ∀ e : Fin 128 → Bool,
        ((maskOf A (Function.update e k (!e k)) k : ℤ) : ℝ) *
            ((maskOf A (Function.update e k (!e k)) l : ℤ) : ℝ) =
          -(((maskOf A e k : ℤ) : ℝ) * ((maskOf A e l : ℤ) : ℝ)) := by
      intro e
      have hl : maskOf A (Function.update e k (!e k)) l = maskOf A e l := by
        simp [maskOf, Function.update_of_ne hkl.symm]
      have hk : maskOf A (Function.update e k (!e k)) k = -maskOf A e k := by
        by_cases hA : k ∈ A
        · cases he : e k <;> simp [maskOf, hA, he]
        · simp [maskOf, hA]
      rw [hl, hk]
      push_cast
      ring
    rw [sum_congr rfl fun e _ => h2 e, sum_neg_distrib] at h1
    linarith
  unfold maskE suppE
  simp [hzero]

end Counts

end ColexLaw

#print axioms ColexLaw.sum_colex_lt
#print axioms ColexLaw.sum_colexSet_prefix
#print axioms ColexLaw.card_below_thr
#print axioms ColexLaw.colex_first_ranks
#print axioms ColexLaw.colex_first_ranks_suppE
#print axioms ColexLaw.colexSet_injOn_first
#print axioms ColexLaw.cyl_multiplicity_le_one
#print axioms ColexLaw.mem_first_ranks_iff
#print axioms ColexLaw.signs_fair
#print axioms ColexLaw.mask31_inRange
#print axioms ColexLaw.mask31_law
#print axioms ColexLaw.mask31_rows_law
#print axioms ColexLaw.incl_count
#print axioms ColexLaw.suppE_mem
#print axioms ColexLaw.sum_incl
#print axioms ColexLaw.incl_eq_budget
#print axioms ColexLaw.wstar_le
#print axioms ColexLaw.wstar_attained
#print axioms ColexLaw.wstar_real
#print axioms ColexLaw.top56_nat
#print axioms ColexLaw.top_energy_le
#print axioms ColexLaw.maskE_sq
#print axioms ColexLaw.maskE_cross
