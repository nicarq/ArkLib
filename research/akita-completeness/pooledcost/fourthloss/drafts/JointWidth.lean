import Pool.DigitOverlap

namespace PooledCost.JointWidth

open Module Submodule LinearMap

variable {F V J K Y : Type} [Field F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup J] [Module F J] [AddCommGroup K] [Module F K]
  [AddCommGroup Y] [Module F Y]

theorem pair (a : V →ₗ[F] Y) (b : V →ₗ[F] K) :
    finrank F (a.prod b).range = finrank F a.range + finrank F (a.ker.map b) := by
  have l := MaskRestriction.fiber b a.ker
  have m := a.finrank_range_add_finrank_ker
  have n := (a.prod b).finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod] at n
  omega

theorem charge (f : V →ₗ[F] J) (a : V →ₗ[F] Y) (b : V →ₗ[F] K)
    (n p j w : ℕ)
    (before : finrank F f.range + p = n)
    (after : finrank F ((a.prod b).ker.map f) + w = n)
    (joint : j ≤ finrank F (f.ker.map (a.prod b))) :
    w + j ≤ p + finrank F a.range + finrank F (a.ker.map b) := by
  have e := MaskRestriction.supported f (a.prod b)
  rw [pair] at e
  omega

theorem overlap (w s r j p h : ℕ)
    (width : w + j ≤ p + r + s)
    (paid : w + 8*s ≤ h + 8*2047) :
    9*4955*w + 8*4955*j ≤ 8*4955*(p+r+2047) + 9*954*h := by omega

theorem rank (p d r s j u w h : ℕ)
    (budget : p+d ≤ 10997)
    (first : 10*1696 ≤ 11*u+d)
    (delta : 8*1632 ≤ 8*r+d)
    (both : 7*1632+6*u ≤ 7*j+d)
    (width : w+j ≤ p+r+s)
    (paid : w+8*s ≤ h+8*2047) :
    4955*w + 400000 ≤ 31999*r + 954*h := by
  have o := overlap w s r j p h width paid
  linarith only [o, budget, first, delta, both, Nat.zero_le p]

theorem second (h d r u : ℕ) (first : r ≤ h) (need : h < u)
    (gap : 7*(u-r-1)+d+r < 7*1632) : 7*(u-h-1)+d+h < 7*1632 := by omega

end PooledCost.JointWidth
