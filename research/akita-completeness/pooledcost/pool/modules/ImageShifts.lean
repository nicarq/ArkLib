import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace PooledCost.ImageShifts

open Module LinearMap

variable {K V U W : Type} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup W] [Module K W]

theorem restriction (g : U →ₗ[K] W) (j : V →ₗ[K] U)
    (hj : Function.Injective j) (B : Submodule K W) [FiniteDimensional K B]
    (hB : ∀ v, g (j v) ∈ B) :
    finrank K V ≤ finrank K B + finrank K (ker g) := by
  have h : range (g.comp j) ≤ B := by
    rintro _ ⟨v, rfl⟩
    exact hB v
  let i : ker (g.comp j) →ₗ[K] ker g :=
    (j.comp (ker (g.comp j)).subtype).codRestrict (ker g) (fun x => x.property)
  have hi : Function.Injective i := by
    intro x y he
    apply Subtype.ext
    exact hj (congrArg Subtype.val he)
  rw [← finrank_range_add_finrank_ker (g.comp j)]
  exact Nat.add_le_add (Submodule.finrank_mono h) (finrank_le_finrank_of_injective hi)

theorem three (g : U →ₗ[K] W) (j : V × V × V →ₗ[K] U)
    (hj : Function.Injective j) (B : Submodule K W) [FiniteDimensional K B]
    (hB : ∀ v, g (j v) ∈ B) (hspan : finrank K B ≤ 7)
    (hk : finrank K (ker g) ≤ 1) : finrank K V ≤ 2 := by
  have h := restriction g j hj B hB
  rw [finrank_prod, finrank_prod] at h
  omega

end PooledCost.ImageShifts
