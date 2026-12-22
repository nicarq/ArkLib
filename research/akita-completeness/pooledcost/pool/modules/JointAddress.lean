import Pool.WindowSigns

namespace PooledCost.JointAddress

open Module Submodule

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W]

omit [FiniteDimensional F V] in
theorem remove (H A Z : Submodule F V) (p : V →ₗ[F] W)
    (low : A ≤ Z) (outside : A ≤ LinearMap.ker p) :
    ((H ⊔ A) ⊓ Z).map p = (H ⊓ Z).map p := by
  refine le_antisymm ?_ (map_mono (inf_le_inf_right Z le_sup_left))
  rintro _ ⟨x, ⟨hx, hz⟩, rfl⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hx
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · simpa using Z.sub_mem hz (low hv)
  · rw [map_add, LinearMap.mem_ker.mp (outside hv), add_zero]

theorem projected (H T A Z : Submodule F V) (p : V →ₗ[F] W) (d : ℕ)
    (native : finrank F ↥(T ⊓ Z) ≤ 2048)
    (base : T ≤ H) (ordinary : finrank F H ≤ finrank F T + (6646+d))
    (low : A ≤ Z) (outside : A ≤ LinearMap.ker p) :
    finrank F ↥(((H ⊔ A) ⊓ Z).map p) ≤ 2048+6646+d := by
  rw [remove H A Z p low outside]
  have w := WindowSigns.localize H T Z (6646+d) base ordinary
  have m := finrank_map_le p (H ⊓ Z)
  omega

theorem line (p : V →ₗ[F] W) (rank : finrank F V = 1) (active : p ≠ 0) :
    Function.Injective p := by
  have e := LinearMap.finrank_range_add_finrank_ker p
  have r : finrank F p.range ≠ 0 := by
    intro h
    exact active (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

theorem cap (a b c d e v : ℚ)
    (mass : 0 ≤ v) (whole : a ≤ (72939685/1000000000)*v)
    (suffix : b ≤ (83961038/1000000000)*v)
    (opening : c ≤ (2383013/1000000000+44410246/1000000000+14344176/1000000000)*v)
    (split : d ≤ (5062881/1000000000+44410246/1000000000+14344176/1000000000)*v)
    (residual : e ≤ (172329/1000000+1/1000000000)*v) :
    a+b+c+d+e ≤ (454184779/1000000000)*v := by
  linarith

end PooledCost.JointAddress
