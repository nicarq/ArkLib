import Pool.ImageShifts

namespace PooledCost.RemoteLift

open Module LinearMap Submodule

variable {F V W H : Type} [Field F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W]
  [AddCommGroup H] [Module F H] [FiniteDimensional F H]

theorem projected (T : V →ₗ[F] W) (carry : ker T →ₗ[F] H)
    (divide : ker carry →ₗ[F] V) (unique : Function.Injective (T.comp divide)) :
    finrank F V ≤ 2 * finrank F T.range + finrank F H := by
  have inc : (T.comp divide).range ≤ T.range := range_comp_le_range _ _
  have bound := finrank_mono inc
  rw [finrank_range_of_inj unique] at bound
  have rank := finrank_range_add_finrank_ker T
  have loss := finrank_range_add_finrank_ker carry
  have extra : finrank F carry.range ≤ finrank F H := Submodule.finrank_le _
  omega

theorem budget (T : V →ₗ[F] W) (carry : ker T →ₗ[F] H)
    (divide : ker carry →ₗ[F] V) (unique : Function.Injective (T.comp divide))
    (r d n : ℕ) (initial : 8192 ≤ finrank F V + 1024*r + d)
    (cost : finrank F H ≤ 512*n) :
    2 * (4096 - finrank F T.range) ≤ 1024*r + d + 512*n ∧
      (1024*r + d + 512*n ≤ 7680 → 256 ≤ finrank F T.range) := by
  have rank := projected T carry divide unique
  omega

end PooledCost.RemoteLift
