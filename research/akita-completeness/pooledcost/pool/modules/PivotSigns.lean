import Pool.EightLane

namespace PooledCost.PivotSigns

open Finset

variable {X : Type}

theorem count (s : Finset X) (p : Finset (Fin 128))
    (outside positive : X → Finset (Fin 128)) (lo hi : ℕ)
    (subset : ∀ t ∈ s, outside t ⊆ pᶜ ∧ positive t ⊆ outside t)
    (size : ∀ t ∈ s, lo ≤ (outside t).card ∧ (outside t).card ≤ hi)
    (injective : Set.InjOn (fun t => (outside t, positive t)) ↑s) :
    s.card ≤ ∑ j ∈ Icc lo hi, Nat.choose (128-p.card) j * 2^j := by
  let codes (q : Finset (Fin 128)) := q.powerset.image fun a => (q,a)
  let level (j : ℕ) := (powersetCard j pᶜ).biUnion codes
  have hsub : Set.MapsTo (fun t => (outside t, positive t)) ↑s ↑((Icc lo hi).biUnion level) := by
    intro t ht
    refine mem_biUnion.mpr ⟨(outside t).card, mem_Icc.mpr (size t ht), ?_⟩
    refine mem_biUnion.mpr ⟨outside t, mem_powersetCard.mpr ⟨(subset t ht).1,rfl⟩, ?_⟩
    exact mem_image.mpr ⟨positive t, mem_powerset.mpr (subset t ht).2, rfl⟩
  refine (card_le_card_of_injOn _ hsub injective).trans (card_biUnion_le.trans ?_)
  refine sum_le_sum fun j _ => ?_
  have step : (level j).card ≤ ∑ _ ∈ powersetCard j pᶜ, (2:ℕ)^j := by
    refine card_biUnion_le.trans (sum_le_sum fun q hq => ?_)
    have hc := (mem_powersetCard.mp hq).2
    calc
      _ ≤ q.powerset.card := card_image_le
      _ = _ := by rw [card_powerset, hc]
  simpa only [sum_const, smul_eq_mul, card_powersetCard, card_compl, Fintype.card_fin] using step

theorem signed (s : Finset X) (p : Finset (Fin 128))
    (support positive : X → Finset (Fin 128)) (need : ℕ)
    (contained : ∀ t ∈ s, positive t ⊆ support t)
    (weight : ∀ t ∈ s, (support t).card = 31)
    (hits : ∀ t ∈ s, need ≤ (support t ∩ p).card)
    (pivot : Set.InjOn (fun t => (support t \ p, positive t \ p)) ↑s) :
    s.card ≤ ∑ j ∈ Icc (31-p.card) (31-need), Nat.choose (128-p.card) j * 2^j := by
  refine count s p (fun t => support t \ p) (fun t => positive t \ p) _ _ ?_ ?_ pivot
  · intro t ht
    refine ⟨fun _ h => mem_compl.mpr (mem_sdiff.mp h).2, fun _ h => ?_⟩
    exact mem_sdiff.mpr ⟨contained t ht (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  · intro t ht
    have h := card_sdiff_add_card_inter (support t) p
    have k := card_le_card (inter_subset_right (s₁ := support t) (s₂ := p))
    have n := hits t ht
    have w := weight t ht
    omega

end PooledCost.PivotSigns
