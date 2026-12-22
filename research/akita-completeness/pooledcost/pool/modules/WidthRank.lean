import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace PooledCost.WidthRank

open Module
variable {F E Z M : Type} [Field F] [AddCommGroup E] [Module F E]
  [FiniteDimensional F E] [AddCommGroup Z] [Module F Z]
  [AddCommGroup M] [Module F M]

theorem restricted (S : Submodule F E) (f : E →ₗ[F] Z) :
    finrank F (S.map f) + finrank F (S ⊓ LinearMap.ker f : Submodule F E) = finrank F S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have h' := ((f.ker.comap S.subtype).equivMapOfInjective S.subtype S.subtype_injective).finrank_eq
  rw [Submodule.map_comap_subtype] at h'
  rw [← h', h]

theorem residual [FiniteDimensional F Z] (W : Submodule F E) (recompose : E →ₗ[F] Z) (masks : Submodule F Z)
    (low : E →ₗ[F] M) :
    finrank F ((W ⊓ masks.comap recompose).map low) + finrank F (W.map recompose) ≤
      finrank F W + finrank F masks := by
  let S := W ⊓ masks.comap recompose
  have sub : S.map recompose ≤ masks := by
    rintro y ⟨x, hx, rfl⟩
    exact hx.2
  have eq : S ⊓ LinearMap.ker recompose = W ⊓ LinearMap.ker recompose := by
    ext x
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    change recompose x ∈ masks
    rw [LinearMap.mem_ker.mp h.2]
    exact masks.zero_mem
  have hS := restricted S recompose
  have hW := restricted W recompose
  rw [eq] at hS
  have h₁ := Submodule.finrank_map_le low S
  have h₂ := Submodule.finrank_mono sub
  change finrank F (S.map low) + _ ≤ _
  omega

end PooledCost.WidthRank
