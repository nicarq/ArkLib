import Pool.ResidueRank

namespace PooledCost.WindowSigns

open Module Submodule

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem localize (H T Z : Submodule F V) (d : ℕ)
    (base : T ≤ H) (extra : finrank F H ≤ finrank F T + d) :
    finrank F ↥(H ⊓ Z) ≤ finrank F ↥(T ⊓ Z) + d := by
  have u := finrank_mono (show T ⊔ (H ⊓ Z) ≤ H from sup_le base inf_le_left)
  have v := finrank_sup_add_finrank_inf_eq T (H ⊓ Z)
  rw [← inf_assoc, inf_eq_left.mpr base] at v
  omega

theorem sign (H T Z G : Submodule F V) (d : ℕ) (s : V ≃ₗ[F] V)
    (base : T ≤ H) (extra : finrank F H ≤ finrank F T + d)
    (stable : (T ⊓ Z).map s.toLinearMap ≤ T ⊓ Z)
    (separate : Disjoint G (G.map s.toLinearMap)) :
    2 * finrank F ↥(G ⊓ (H ⊓ Z)) ≤ finrank F ↥(H ⊓ Z) + d := by
  have b := ResidueRank.paired G (H ⊓ Z) s separate
  have h := finrank_sup_add_finrank_inf_eq (H ⊓ Z) ((H ⊓ Z).map s.toLinearMap)
  rw [s.finrank_map_eq] at h
  have e : T ⊓ Z ≤ H ⊓ Z := inf_le_inf_right _ base
  have a := finrank_mono (le_inf (stable.trans e) (map_mono e (f := s.toLinearMap)))
  rw [s.finrank_map_eq] at a
  have width := localize H T Z d base extra
  omega

theorem bands {n : ℕ} (H T Z : Submodule F V) (d : ℕ)
    (base : T ≤ H) (extra : finrank F H ≤ finrank F T + d)
    (native : finrank F ↥(T ⊓ Z) ≤ 2048)
    (P : Fin n → Submodule F V) (join : ((i : Fin n) → P i) →ₗ[F] V)
    (independent : Function.Injective join) (inside : join.range ≤ H ⊓ Z) :
    (∑ i, finrank F (P i)) ≤ 2048+d := by
  have bound := finrank_mono inside
  rw [LinearMap.finrank_range_of_inj independent, Module.finrank_pi_fintype] at bound
  have width := localize H T Z d base extra
  omega

end PooledCost.WindowSigns
