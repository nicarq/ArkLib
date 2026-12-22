import Pool.JointAddress
import Pool.WidthRank

namespace PooledCost.PointBands

open Module Submodule LinearMap

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]

theorem lowProjection (H T Z : Submodule F V) (p : V →ₗ[F] W)
    (base : T ≤ H) (extra : finrank F H ≤ finrank F T + (6646+1024))
    (native : finrank F ↥(T ⊓ Z) ≤ 2048)
    (U : Fin 9 → Submodule F W) (join : ((i : Fin 9) → U i) →ₗ[F] W)
    (independent : Function.Injective join) (inside : join.range ≤ (H ⊓ Z).map p) :
    finrank F ↥((H ⊓ Z) ⊓ ker p) + (∑ i, finrank F (U i)) ≤ 9718 := by
  have r := finrank_mono inside
  rw [finrank_range_of_inj independent, Module.finrank_pi_fintype] at r
  have budget := WindowSigns.localize H T Z (6646+1024) base extra
  have d := WidthRank.restricted (H ⊓ Z) p
  omega

theorem hidden (a b : ℕ) (total : a+b ≤ 9718) :
    (a ≤ 4800 ∨ b ≤ 7000) ∧ (a ≤ 7000 ∨ b ≤ 7000) := by omega

theorem omitted (p : Fin 10 → ℕ) (budget : (∑ i, p i) ≤ 9458) :
    (Finset.univ.filter (fun i => 2450 < p i)).card ≤ 3 := by
  let S := Finset.univ.filter (fun i => 2450 < p i)
  have a : S.card * 2451 = ∑ _i ∈ S, (2451 : ℕ) := by simp
  have b : (∑ _i ∈ S, (2451 : ℕ)) ≤ ∑ i ∈ S, p i := by
    refine Finset.sum_le_sum fun i hi => ?_
    exact (Finset.mem_filter.mp hi).2
  have c : (∑ i ∈ S, p i) ≤ ∑ i, p i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  change S.card ≤ 3
  omega

end PooledCost.PointBands
