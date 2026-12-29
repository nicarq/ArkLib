import StockSampler
import EarlyRows

open Finset AkitaOffset.C1

namespace AkitaOriginal.Stock

private theorem splitRank {n b k r : ℕ} (hb : b ≤ n) (hr : r < b.choose (k + 1)) :
    ∃ i < b, i.choose (k + 1) ≤ r ∧ r - i.choose (k + 1) < i.choose k ∧
      unrank n (k + 1) r = insert i (unrank n k (r - i.choose (k + 1))) := by
  let s := (range n).filter fun j => j.choose (k + 1) ≤ r
  have hp : 0 < b := by
    by_contra! h
    simp [show b = 0 by omega] at hr
  have hs : s.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (hp.trans_le hb), by simp⟩⟩
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup s hs id
  have hi' := (mem_filter.mp hi).2
  have hib : i < b := by
    by_contra! h
    exact hr.not_ge ((Nat.choose_le_choose _ h).trans hi')
  refine ⟨i, hib, hi', ?_, ?_⟩
  · have hnext : r < (i + 1).choose (k + 1) := by
      by_contra! h
      have hlt : i + 1 < n := by
        by_contra! hn
        exact hr.not_ge ((Nat.choose_le_choose _ (by omega : b ≤ i + 1)).trans h)
      have hle : id (i + 1) ≤ s.sup id := le_sup (mem_filter.mpr ⟨mem_range.mpr hlt, h⟩)
      rw [he] at hle
      exact Nat.not_succ_le_self i hle
    rw [Nat.choose_succ_succ] at hnext
    change r < i.choose k + i.choose (k + 1) at hnext
    omega
  · rw [unrank]
    change insert (s.sup id) (unrank n k (r - (s.sup id).choose (k + 1))) = _
    rw [he]
    rfl

private theorem boundedUnrank {n b k r : ℕ} (hb : b ≤ n) (hr : r < b.choose k) :
    (unrank n k r).card = k ∧ unrank n k r ⊆ range b := by
  induction k generalizing b r with
  | zero => simp [unrank]
  | succ k ih =>
    obtain ⟨i, hi, _, ht, he⟩ := splitRank hb hr
    obtain ⟨hc, hs⟩ := ih (hi.le.trans hb) ht
    rw [he, card_insert_of_notMem (fun h => (lt_irrefl i) (mem_range.mp (hs h))), hc]
    exact ⟨rfl, insert_subset (mem_range.mpr hi) (hs.trans (range_mono hi.le))⟩

theorem unrank_spec {n k r : ℕ} (hr : r < n.choose k) :
    (unrank n k r).card = k ∧ unrank n k r ⊆ Finset.range n :=
  boundedUnrank le_rfl hr

private theorem unrank_lt {n b k r t : ℕ} (hb : b ≤ n) (hrt : r < t) (ht : t < b.choose k) :
    toColex (unrank n k r) < toColex (unrank n k t) := by
  induction k generalizing b r t with
  | zero => simp at ht; omega
  | succ k ih =>
    obtain ⟨i, hi, hil, hir, ei⟩ := splitRank hb (hrt.trans ht)
    obtain ⟨j, hj, hjl, hjr, ej⟩ := splitRank hb ht
    have hij : i ≤ j := by
      by_contra! h
      have hle := Nat.choose_le_choose (k + 1) (show j + 1 ≤ i from h)
      rw [Nat.choose_succ_succ] at hle
      change j.choose k + j.choose (k + 1) ≤ i.choose (k + 1) at hle
      omega
    rw [ei, ej, Finset.Colex.lt_iff_exists_filter_lt]
    rcases hij.eq_or_lt with he | h
    · subst j
      obtain ⟨w, hw, hw'⟩ := Finset.Colex.lt_iff_exists_filter_lt.mp
        (ih (hi.le.trans hb) (by omega : r - i.choose (k + 1) < t - i.choose (k + 1)) hjr)
      obtain ⟨hw₁, hw₂⟩ := mem_sdiff.mp hw
      have hwlt := mem_range.mp ((boundedUnrank (hi.le.trans hb) hjr).2 hw₁)
      refine ⟨w, mem_sdiff.mpr ⟨mem_insert_of_mem hw₁, by simp [hwlt.ne, hw₂]⟩, ?_⟩
      simp only [filter_insert, hw']
    · have hs := (boundedUnrank (hi.le.trans hb) hir).2
      have hu := (boundedUnrank (hj.le.trans hb) hjr).2
      refine ⟨j, mem_sdiff.mpr ⟨mem_insert_self _ _, ?_⟩, ?_⟩
      · simp [h.ne', show j ∉ unrank n k (r - i.choose (k + 1)) from
          fun hmem => h.asymm (mem_range.mp (hs hmem))]
      · ext w
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hw, hlt⟩
          · omega
          · have := mem_range.mp (hs hw)
            omega
        · rintro ⟨rfl | hw, hlt⟩
          · omega
          · have := mem_range.mp (hu hw)
            omega

private theorem unrank_colex {n k r : ℕ} (hr : r < n.choose k) :
    (colexSet n k r).map Fin.valEmbedding = unrank n k r := by
  have hcard : #(colexSets n k) = n.choose k := by simp [colexSets]
  have bound (j : Fin #(colexSets n k)) : j.val < n.choose k := hcard ▸ j.isLt
  have hs (j : Fin #(colexSets n k)) : ∀ a ∈ unrank n k j.val, a < n :=
    fun _ h => mem_range.mp ((unrank_spec (bound j)).2 h)
  let f := fun j : Fin #(colexSets n k) => toColex ((unrank n k j.val).attachFin (hs j))
  have hmem (j) : f j ∈ colexSets n k := by
    apply mem_map.mpr
    refine ⟨_, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, rfl⟩
    rw [card_attachFin, (unrank_spec (bound j)).1]
  have hmono : StrictMono f := by
    intro a b hab
    obtain ⟨w, hw, he⟩ := Finset.Colex.lt_iff_exists_filter_lt.mp
      (unrank_lt (n := n) le_rfl (show a.val < b.val from hab) (bound b))
    obtain ⟨hwb, hwa⟩ := mem_sdiff.mp hw
    let v : Fin n := ⟨w, hs b w hwb⟩
    apply Finset.Colex.lt_iff_exists_filter_lt.mpr
    refine ⟨v, mem_sdiff.mpr ⟨(mem_attachFin _).mpr hwb, mt (mem_attachFin _).mp hwa⟩, ?_⟩
    ext x
    simp only [mem_filter, mem_attachFin]
    have hx := Iff.of_eq (congrArg (fun s => x.val ∈ s) he)
    simp only [mem_filter] at hx
    exact hx
  have h := congrFun (orderEmbOfFin_unique rfl hmem hmono)
    (⟨r, by rwa [hcard]⟩ : Fin #(colexSets n k))
  unfold colexSet
  rw [dite_eq_left (show r < #(colexSets n k) by rwa [hcard]), ← h]
  exact map_valEmbedding_attachFin _

private theorem signed_eq {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 31) (r : ℕ) (i : Fin n) :
    (if i.val ∈ s.map Fin.valEmbedding then sign r (slot (s.map Fin.valEmbedding) i.val)
      else 0) = signedMask s (r % 2 ^ 31) i := by
  have hmem : i.val ∈ s.map Fin.valEmbedding ↔ i ∈ s := by
    change Fin.valEmbedding i ∈ s.map Fin.valEmbedding ↔ _
    exact mem_map' _
  rw [signedMask, if_congr hmem rfl rfl]
  split
  next hi =>
    have hlt : #(s.filter (· < i)) < 31 := by
      rw [← hs]
      apply card_lt_card
      refine ⟨filter_subset _ _, fun h => ?_⟩
      have ht : i ∈ s.filter (· < i) := h hi
      simp at ht
    have he : slot (s.map Fin.valEmbedding) i.val = #(s.filter (· < i)) := by
      rw [slot, filter_map, card_map]
      rfl
    rw [he, sign, Nat.testBit_mod_two_pow]
    simp [hlt]
  next => rfl

theorem laterMask_rank (r : ℕ) (hrank : r / 2 ^ 31 < Nat.choose 128 31) (i : Fin 128) :
    laterMask r i.val = AkitaOffset.C1.mask31 r i := by
  let s := colexSet 128 31 (r / 2 ^ 31)
  have hu : s.map Fin.valEmbedding = unrank 128 31 (r / 2 ^ 31) := unrank_colex hrank
  have hs : s.card = 31 := by
    rw [← card_map (f := Fin.valEmbedding), hu, (unrank_spec hrank).1]
  change (if i.val ∈ unrank 128 31 (r / 2 ^ 31) then
    sign r (slot (unrank 128 31 (r / 2 ^ 31)) i.val) else 0) = signedMask s (r % 2 ^ 31) i
  rw [← hu]
  exact signed_eq s hs r i

theorem laterMask_eq (r : ℕ) (hr : r < 2 ^ 129) (i : Fin 128) :
    laterMask r i.val = AkitaOffset.C1.mask31 r i := by
  have hrank : r / 2 ^ 31 < Nat.choose 128 31 := by
    apply lt_of_lt_of_le (b := 2 ^ 98)
    · omega
    · decide +kernel
  exact laterMask_rank r hrank i

end AkitaOriginal.Stock
