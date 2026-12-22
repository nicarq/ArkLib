import Pool.ImageShifts
import Mathlib.Tactic.Linarith

namespace PooledCost.HalvedComponent

open Module LinearMap Submodule

variable {F V W : Type} [Field F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W]

theorem half (T : V →ₗ[F] W) (divide : ker T →ₗ[F] V)
    (unique : Function.Injective (T.comp divide)) :
    finrank F V ≤ 2 * finrank F T.range := by
  have inc : (T.comp divide).range ≤ T.range := range_comp_le_range _ _
  have bound := finrank_mono inc
  rw [finrank_range_of_inj unique] at bound
  have rank := finrank_range_add_finrank_ker T
  omega

theorem budgets (T : V →ₗ[F] W) (divide : ker T →ₗ[F] V)
    (unique : Function.Injective (T.comp divide)) (w d : ℕ)
    (loss : 2048*w ≤ finrank F V + d) :
    2 * (1024*w - finrank F T.range) ≤ d ∧
      (d + 512 ≤ 2048*w → 256 ≤ finrank F T.range) := by
  have rank := half T divide unique
  omega

end PooledCost.HalvedComponent
