import Pool.SliceGrid
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace PooledCost.MaskClasses

open Finset Module

variable {F I E Z M N : Type} [Field F] [Fintype I] [AddCommGroup E] [Module F E]
  [FiniteDimensional F E] [Fintype Z] [Fintype M] [Fintype N]

theorem two_classes [DecidableEq (I → F)] (A : I → Finset F) (size : ∀ i, (A i).card ≤ 8)
    (x : Z → I → F) (grid : ∀ z i, x z i ∈ A i)
    (C : ℕ) (fib : ∀ u, (univ.filter fun z => x z = u).card ≤ C)
    (hit : Finset (Z × (M × N))) (y : Z → (M × N) → E)
    (decode : (M × N) → (M × N) → E × E →ₗ[F] (I → F))
    (read : ∀ z (m : M × N) (n : M × N), m.1 ≠ n.1 → m.2 ≠ n.2 →
      (z,m) ∈ hit → (z,n.1,m.2) ∈ hit → (z,m.1,n.2) ∈ hit →
      decode m n (y z m - y z (n.1,m.2), y z m - y z (m.1,n.2)) = x z) :
    hit.card ≤ Fintype.card Z * (Fintype.card M + Fintype.card N) +
      Fintype.card (M × N) ^ 2 * (C * 8 ^ (2 * finrank F E)) := by
  classical
  let paired (a : (M × N) × (M × N)) := hit.filter fun p =>
    p.2 = a.1 ∧ a.1.1 ≠ a.2.1 ∧ a.1.2 ≠ a.2.2 ∧
    (p.1,a.2.1,a.1.2) ∈ hit ∧ (p.1,a.1.1,a.2.2) ∈ hit
  have pairBound (a : (M × N) × (M × N)) :
      (paired a).card ≤ C * 8 ^ (2 * finrank F E) := by
    let S := (paired a).image (fun p => x p.1)
    have support (u : I → F) (hu : u ∈ S) : u ∈ LinearMap.range (decode a.1 a.2) := by
      obtain ⟨⟨z,m⟩, hp, rfl⟩ := mem_image.mp hu
      obtain ⟨hm, he, hne, hne', h₁, h₂⟩ := mem_filter.mp hp
      change m = a.1 at he
      subst m
      exact ⟨_, read z _ _ hne hne' hm h₁ h₂⟩
    have small : S.card ≤ 8 ^ (2 * finrank F E) := by
      refine (SliceGrid.section_bound A (by decide) size S ?_ (LinearMap.range (decode a.1 a.2))
        (fun u hu v hv => (LinearMap.range _).sub_mem (support u hu) (support v hv))).trans
        (Nat.pow_le_pow_right (by decide) ?_)
      · intro u hu
        obtain ⟨p, _, rfl⟩ := mem_image.mp hu
        exact grid p.1
      · rw [two_mul, ← finrank_prod]
        exact LinearMap.finrank_range_le _
    refine (card_le_mul_card_image_of_maps_to (f := fun p : Z × (M × N) => x p.1) (t := S)
      (fun p hp => mem_image_of_mem _ hp) C ?_).trans (Nat.mul_le_mul_left C small)
    intro u _
    refine (card_le_card_of_injOn Prod.fst ?_ ?_).trans (fib u)
    · exact fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
    intro p hp q hq eq
    exact Prod.ext eq ((mem_filter.mp (mem_filter.mp hp).1).2.1.trans
      (mem_filter.mp (mem_filter.mp hq).1).2.1.symm)
  let right := hit.filter fun p => ∀ n : N, (p.1,p.2.1,n) ∈ hit → p.2.2 = n
  let left := hit.filter fun p => ∀ m : M, (p.1,m,p.2.2) ∈ hit → p.2.1 = m
  have cardRight : right.card ≤ Fintype.card (Z × M) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun p => (p.1,p.2.1)) (fun _ _ => mem_univ _) ?_
    intro p hp q hq he
    obtain ⟨hz, hm⟩ := Prod.mk.inj he
    refine Prod.ext hz (Prod.ext hm ((mem_filter.mp hp).2 q.2.2 ?_))
    rw [hz,hm]
    exact (mem_filter.mp hq).1
  have cardLeft : left.card ≤ Fintype.card (Z × N) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun p => (p.1,p.2.2)) (fun _ _ => mem_univ _) ?_
    intro p hp q hq he
    obtain ⟨hz, hn⟩ := Prod.mk.inj he
    refine Prod.ext hz (Prod.ext ((mem_filter.mp hp).2 q.2.1 ?_) hn)
    rw [hz,hn]
    exact (mem_filter.mp hq).1
  have cover : hit ⊆ (right ∪ left) ∪ univ.biUnion paired := by
    intro p hp
    by_cases h : ∀ n : N, (p.1,p.2.1,n) ∈ hit → p.2.2 = n
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩))
    by_cases k : ∀ m : M, (p.1,m,p.2.2) ∈ hit → p.2.1 = m
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,k⟩))
    push Not at h k
    obtain ⟨n,hn,hne⟩ := h
    obtain ⟨m,hm,hme⟩ := k
    exact mem_union_right _ (mem_biUnion.mpr ⟨(p.2,m,n),mem_univ _,mem_filter.mpr
      ⟨hp,rfl,hme,hne,hm,hn⟩⟩)
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · rw [Nat.mul_add, ← Fintype.card_prod, ← Fintype.card_prod]
    exact (card_union_le _ _).trans (Nat.add_le_add cardRight cardLeft)
  · refine card_biUnion_le.trans ((sum_le_sum (fun a _ => pairBound a)).trans ?_)
    simp only [sum_const, card_univ, smul_eq_mul, sq]
    exact le_of_eq (congrArg (· * _) (Fintype.card_prod _ _))

end PooledCost.MaskClasses
