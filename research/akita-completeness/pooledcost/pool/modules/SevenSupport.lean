import Pool.LowWindows
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

namespace PooledCost.SevenSupport

open Finset

theorem count (s : Finset (Finset (Fin 128))) (p : Finset (Fin 128))
    (hp : p.card = 7) (h : ∀ t ∈ s, t.card = 31)
    (pivot : Set.InjOn (fun t => t \ p) ↑s) :
    s.card ≤ ∑ j ∈ range 8, Nat.choose 121 (j + 24) := by
  let b := fun j => powersetCard (j+24) pᶜ
  have hsub : Set.MapsTo (fun t => t \ p) ↑s ↑((range 8).biUnion b) := by
    intro t ht
    have ht' := h t ht
    have eq := card_sdiff_add_card_inter t p
    have hi := card_le_card (inter_subset_right (s₁ := t) (s₂ := p))
    refine mem_biUnion.mpr ⟨(t \ p).card - 24, mem_range.mpr (by omega), ?_⟩
    apply mem_powersetCard.mpr
    exact ⟨fun _ hm => mem_compl.mpr (mem_sdiff.mp hm).2, by dsimp; omega⟩
  have hc : pᶜ.card = 121 := by rw [card_compl, hp, Fintype.card_fin]
  calc
    _ ≤ ((range 8).biUnion b).card := card_le_card_of_injOn _ hsub pivot
    _ ≤ ∑ j ∈ range 8, (b j).card := card_biUnion_le
    _ = _ := by simp only [b, card_powersetCard, hc]

theorem rate : 1000 * (∑ j ∈ range 8, Nat.choose 121 (j + 24)) ≤ 314 * 2^98 := by
  simp only [sum_range_succ, sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem probability (s : Finset (Finset (Fin 128))) (p : Finset (Fin 128))
    (hp : p.card = 7) (h : ∀ t ∈ s, t.card = 31)
    (pivot : Set.InjOn (fun t => t \ p) ↑s) : 1000 * s.card ≤ 314 * 2^98 :=
  (Nat.mul_le_mul_left 1000 (count s p hp h pivot)).trans rate

end PooledCost.SevenSupport
