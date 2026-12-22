import Pool.AdaptiveCount
import Pool.ResidueRank

namespace PooledCost.MissingRows

variable {X : Type} [Fintype X]

theorem neighbor (s : Equiv.Perm X) (hits wraps changes : Finset X)
    (step : ∀ x ∈ hits, s x ∈ hits → x ∉ wraps → x ∈ changes) :
    2 * hits.card ≤ Fintype.card X + wraps.card + changes.card := by
  classical
  have inc : hits ∩ hits.map s.toEmbedding ⊆ (wraps ∪ changes).map s.toEmbedding := by
    intro x hx
    obtain ⟨hx, h⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
    apply Finset.mem_map.mpr
    refine ⟨y, Finset.mem_union.mpr ?_, rfl⟩
    exact or_iff_not_imp_left.mpr (step y hy hx)
  have both := Finset.card_le_card inc
  rw [Finset.card_map] at both
  have all := Finset.card_le_univ (hits ∪ hits.map s.toEmbedding)
  have sizes := Finset.card_union_add_card_inter hits (hits.map s.toEmbedding)
  rw [Finset.card_map] at sizes
  have extra := Finset.card_union_le wraps changes
  omega

theorem eleven (s : Equiv.Perm X) (hits wraps changes : Finset X)
    (size : Fintype.card X = 4294967197)
    (step : ∀ x ∈ hits, s x ∈ hits → x ∉ wraps → x ∈ changes)
    (carry : wraps.card ≤ 536870901) (pattern : changes.card ≤ 4 * 100842000) :
    10^6 * hits.card ≤ 609459 * Fintype.card X := by
  have := neighbor s hits wraps changes step
  omega

theorem choose (e : Fin 8 → ℕ) (z t : ℕ)
    (into : 2*(∑ i, e i) ≤ z) (small : z < 16*(t+1)) : ∃ i, e i ≤ t := by
  by_contra! h
  have le : ∑ _i : Fin 8, (t+1) ≤ ∑ i, e i :=
    Finset.sum_le_sum fun i _ => h i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at le
  omega

theorem split (z : Fin 10 → ℕ) (t : ℕ) (bad : Finset (Fin 10))
    (cap : (∑ i, z i) ≤ 32768) (large : ∀ i ∈ bad, 16*(t+1) ≤ z i) :
    bad.card * (16*(t+1)) ≤ 32768 := by
  have h : ∑ _i ∈ bad, 16*(t+1) ≤ ∑ i ∈ bad, z i := Finset.sum_le_sum large
  rw [Finset.sum_const, smul_eq_mul] at h
  exact h.trans ((Finset.sum_le_sum_of_subset (Finset.subset_univ bad)).trans cap)

theorem erasures (n r : ℕ) (active : 2960 ≤ n) (deleted : r ≤ 115092) :
    1000 * 13535 + 3000*n + 65*r ≤ 10100*n := by
  omega

theorem budget (joint x y : ℚ)
    (bound : joint ≤ 1/10^9 + 200/199 * (1/65536 + x + y))
    (response : 10^9*x ≤ 1060207) (image : 10^9*y ≤ 2682259) :
    10^9*joint ≤ 3776609 := by
  linarith only [bound, response, image]

end PooledCost.MissingRows
