import Pool.WindowPivots
import Pool.WindowSigns

namespace PooledCost.MaskRestriction

open Module Submodule LinearMap

variable {F V J L : Type} [Field F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup J] [Module F J] [AddCommGroup L] [Module F L]

theorem fiber (f : V →ₗ[F] J) (S : Submodule F V) :
    finrank F (S.map f) + finrank F ↥(S ⊓ f.ker) = finrank F S := by
  have e := (f.comp S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, range_subtype, LinearMap.ker_comp,
    ← finrank_map_subtype_eq, map_comap_subtype] at e
  exact e

theorem supported (f : V →ₗ[F] J) (g : V →ₗ[F] L) :
    finrank F f.range + finrank F (f.ker.map g) =
      finrank F (g.ker.map f) + finrank F g.range := by
  have a := fiber f g.ker
  have b := fiber g f.ker
  rw [inf_comm] at a
  have c := f.finrank_range_add_finrank_ker
  have d := g.finrank_range_add_finrank_ker
  omega

theorem width (f : V →ₗ[F] J) (g : V →ₗ[F] L) (N p u : ℕ)
    (known : finrank F f.range + p = N)
    (cap : finrank F g.range ≤ 4094)
    (joint : u ≤ finrank F (f.ker.map g)) :
    N + u ≤ finrank F (g.ker.map f) + p + 4094 := by
  have e := supported f g
  omega

theorem restrict (f : V →ₗ[F] L) (S : Submodule F V) (d : ℕ)
    (codim : finrank F V ≤ finrank F S + d) :
    finrank F f.range ≤ finrank F (S.map f) + d := by
  have a := fiber f S
  have b := f.finrank_range_add_finrank_ker
  have c := finrank_mono (show S ⊓ f.ker ≤ f.ker from inf_le_right)
  omega

theorem different (f : V →ₗ[F] L) (S : Submodule F V) (d k l r : ℕ)
    (codim : finrank F V ≤ finrank F S + d)
    (large : k*l ≤ finrank F f.range)
    (gap : k*(r-1)+d < k*l) :
    k*(r-1) < finrank F (S.map f) := by
  have e := restrict f S d codim
  omega

theorem affine (f : V →ₗ[F] L) (S : Submodule F V) (d k l r : ℕ)
    (codim : finrank F V ≤ finrank F S + d)
    (large : k*l ≤ finrank F f.range)
    (gap : (k+1)*(r-1)+d < k*l) :
    (k+1)*(r-1) < finrank F (S.map f) := by
  have e := restrict f S d codim
  omega

theorem conditional (s h d r u l : ℕ)
    (first : r ≤ h) (need : h < u)
    (gap : (s+1)*(u-r-1)+d+r < s*l) :
    (s+1)*(u-h-1)+(d+h) < s*l := by
  have e : u-r-1 = u-h-1 + (h-r) := by omega
  rw [e, Nat.mul_add, Nat.add_mul s 1 (h-r), one_mul] at gap
  omega

end PooledCost.MaskRestriction
