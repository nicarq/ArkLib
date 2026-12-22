import Pool.ImageShifts
import Mathlib.Tactic.Linarith

namespace PooledCost.LayerSavings

open Module LinearMap

variable {F V W : Type} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W]

theorem rotate (T : V →ₗ[F] W) (all : (Fin 8 → ker T) →ₗ[F] V)
    (distinct : Function.Injective all) :
    7 * finrank F V ≤ 8 * finrank F T.range := by
  have h : finrank F all.range ≤ finrank F V := Submodule.finrank_le _
  rw [finrank_range_of_inj distinct, Module.finrank_pi_fintype] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have := finrank_range_add_finrank_ker T
  omega

theorem exponent (v a r u l d n h : ℚ)
    (initial : 56*1024+11*n ≤ v) (cost : d ≤ 2813)
    (full : v-d ≤ r) (projection : a ≤ u+d+22*(n-h))
    (absent : h ≤ n) (lower : 7/8*(v-a)-d ≤ l) :
    131512 ≤ 2*(r-u) + l/2 + 39/16*(u-11*h) := by
  linarith

end PooledCost.LayerSavings
