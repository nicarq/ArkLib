import Pool.WidthRank
import Mathlib.Tactic.Linarith

namespace PooledCost.BoundaryShift

open Module LinearMap

variable {F B Q : Type} [Field F] [AddCommGroup B] [Module F B]
  [AddCommGroup Q] [Module F Q] [FiniteDimensional F Q]

theorem cokernel (b : B →ₗ[F] Q) (Y : Q →ₗ[F] Q) (D : B →ₗ[F] B)
    (low : Submodule F B) (image : D.range ≤ low)
    (relation : ∀ x, b x = -(b (D x) + Y (b (D x))))
    (generates : ∀ S : Submodule F Q, b.range ≤ S → (∀ y ∈ S, Y y ∈ S) → S = ⊤) :
    low.map b = ⊤ := by
  let T : Q →ₗ[F] Q := -(LinearMap.id + Y)
  have eq : T.comp (b.comp D) = b := by
    ext x
    exact (relation x).symm
  have cover : (b.comp D).range = b.range := by
    refine Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range _ _) ?_
    calc
      finrank F b.range = finrank F ((b.comp D).range.map T) := by
        rw [← LinearMap.range_comp, eq]
      _ ≤ _ := Submodule.finrank_map_le _ _
  have closed : ∀ y ∈ b.range, Y y ∈ b.range := by
    intro y hy
    rw [← cover] at hy
    obtain ⟨x, rfl⟩ := hy
    have h : Y (b (D x)) = -b x - b (D x) := by
      conv_rhs => lhs; rw [relation x]
      simp
    change Y (b (D x)) ∈ b.range
    rw [h]
    exact b.range.sub_mem (b.range.neg_mem ⟨x,rfl⟩) ⟨D x,rfl⟩
  apply top_unique
  rw [← generates b.range le_rfl closed, ← cover, LinearMap.range_comp]
  exact Submodule.map_mono image

variable [FiniteDimensional F B]

theorem absorb (f : B →ₗ[F] Q) (S : Submodule F B) (W : Submodule F Q)
    (square : finrank F B = finrank F Q)
    (cover : f.range ⊔ W = ⊤) (into : S.map f ≤ W) :
    finrank F S ≤ finrank F W := by
  have rank := WidthRank.restricted S f
  have ker := Submodule.finrank_mono (show S ⊓ f.ker ≤ f.ker from inf_le_right)
  have contained : S.map f ≤ f.range := by
    rintro x ⟨v, _, rfl⟩
    exact ⟨v, rfl⟩
  have im := Submodule.finrank_mono (show S.map f ≤ f.range ⊓ W from
    le_inf contained into)
  have decomp := Submodule.finrank_sup_add_finrank_inf_eq f.range W
  rw [cover, finrank_top] at decomp
  have total := f.finrank_range_add_finrank_ker
  omega

theorem blockSix (z overlap common rank : ℕ)
    (support : z ≤ 17408) (outside : 128*overlap + z ≤ 32768)
    (commonCount : common ≤ z + 704 + overlap + 320)
    (free : 8*(21*256) ≤ 8*rank + common) :
    3057 ≤ rank := by omega

end PooledCost.BoundaryShift
