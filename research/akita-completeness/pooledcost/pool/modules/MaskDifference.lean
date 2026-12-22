import Pool.SliceGrid
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace PooledCost.MaskDifference

open Finset Module

variable {F I E Z M : Type} [Field F] [Fintype I] [AddCommGroup E] [Module F E]
  [FiniteDimensional F E] [Fintype Z] [Fintype M]

theorem two_hits [DecidableEq (I → F)] (A : I → Finset F) (size : ∀ i, (A i).card ≤ 8)
    (x : Z → I → F) (grid : ∀ z i, x z i ∈ A i)
    (C : ℕ) (fib : ∀ u, (univ.filter fun z => x z = u).card ≤ C)
    (hit : Finset (Z × M)) (y : Z → M → E) (W : Submodule F E)
    (mem : ∀ z m, (z, m) ∈ hit → y z m ∈ W)
    (decode : M → M → E →ₗ[F] (I → F))
    (read : ∀ z m n, m ≠ n → (z, m) ∈ hit → (z, n) ∈ hit →
      decode m n (y z m - y z n) = x z) :
    hit.card ≤ Fintype.card Z + Fintype.card M ^ 2 * (C * 8 ^ finrank F W) := by
  classical
  let paired (a : M × M) := hit.filter fun p => p.2 = a.1 ∧ a.1 ≠ a.2 ∧ (p.1, a.2) ∈ hit
  have pairBound (a : M × M) : (paired a).card ≤ C * 8 ^ finrank F W := by
    let S := (paired a).image (fun p => x p.1)
    have support (u : I → F) (hu : u ∈ S) : u ∈ W.map (decode a.1 a.2) := by
      obtain ⟨⟨z,m⟩, hp, rfl⟩ := mem_image.mp hu
      obtain ⟨hm, he, hne, hn⟩ := mem_filter.mp hp
      change m = a.1 at he
      subst m
      exact ⟨_, W.sub_mem (mem z _ hm) (mem z _ hn), read z _ _ hne hm hn⟩
    have small : S.card ≤ 8 ^ finrank F W := by
      refine (SliceGrid.section_bound A (by decide) size S ?_ (W.map (decode a.1 a.2))
        (fun u hu v hv => (W.map (decode a.1 a.2)).sub_mem (support u hu) (support v hv))).trans
        (Nat.pow_le_pow_right (by decide) (Submodule.finrank_map_le _ _))
      intro u hu
      obtain ⟨p, _, rfl⟩ := mem_image.mp hu
      exact grid p.1
    refine (card_le_mul_card_image_of_maps_to (f := fun p : Z × M => x p.1) (t := S)
      (fun p hp => mem_image_of_mem _ hp) C ?_).trans (Nat.mul_le_mul_left C small)
    intro u _
    refine (card_le_card_of_injOn Prod.fst ?_ ?_).trans (fib u)
    · exact fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
    · intro p hp q hq eq
      exact Prod.ext eq ((mem_filter.mp (mem_filter.mp hp).1).2.1.trans
        (mem_filter.mp (mem_filter.mp hq).1).2.1.symm)
  let singles := hit.filter fun p => ∀ m, (p.1,m) ∈ hit → p.2 = m
  have cardSingles : singles.card ≤ Fintype.card Z := by
    rw [← card_univ]
    refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
    intro p hp q hq eq
    apply Prod.ext eq
    apply (mem_filter.mp hp).2 q.2
    rw [eq, Prod.mk.eta]
    exact (mem_filter.mp hq).1
  have cover : hit ⊆ singles ∪ univ.biUnion paired := by
    intro p hp
    by_cases h : ∀ m, (p.1,m) ∈ hit → p.2 = m
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    push Not at h
    obtain ⟨n,hn,hne⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨(p.2,n), mem_univ _, mem_filter.mpr
      ⟨hp,rfl,hne,hn⟩⟩)
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add cardSingles ?_))
  refine card_biUnion_le.trans ((sum_le_sum (fun a _ => pairBound a)).trans ?_)
  simp [sq, Fintype.card_prod]

end PooledCost.MaskDifference
