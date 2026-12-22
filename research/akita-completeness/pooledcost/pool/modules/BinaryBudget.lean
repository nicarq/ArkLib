import Pool.ImageShifts
import Mathlib.Tactic.Linarith

namespace PooledCost.BinaryBudget

open Module LinearMap Submodule

variable {F U V W : Type} [Field F]
  [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

theorem split (f : U →ₗ[F] V) (S : Submodule F U) :
    finrank F (S.map f) + finrank F (S ⊓ ker f : Submodule F U) = finrank F S := by
  let g := f.comp S.subtype
  let j : ker g →ₗ[F] U := S.subtype.comp (ker g).subtype
  have img : g.range = S.map f := by
    ext u
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v.val,v.property,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩,rfl⟩
  have ke : j.range = S ⊓ ker f := by
    ext u
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v.val.property,v.property⟩
    · rintro ⟨h,k⟩
      exact ⟨⟨⟨u,h⟩,k⟩,rfl⟩
  have inj : Function.Injective j := by
    intro a b eq
    exact Subtype.ext (Subtype.ext eq)
  rw [← img, ← ke, finrank_range_of_inj inj, finrank_range_add_finrank_ker]

theorem identity (e : U →ₗ[F] V) (p : U →ₗ[F] W) :
    finrank F e.range + finrank F ((ker e).map p) =
      finrank F p.range + finrank F ((ker p).map e) := by
  have a := split e (ker p)
  rw [inf_comm] at a
  have b := split p (ker e)
  have c := finrank_range_add_finrank_ker e
  have d := finrank_range_add_finrank_ker p
  omega

theorem restored (e : U →ₗ[F] V) (p : U →ₗ[F] W)
    (r t : ℕ) (h : r ≤ finrank F e.range) (m : finrank F p.range ≤ 255)
    (recovery : finrank F e.range < r+t → t ≤ finrank F ((ker e).map p)) :
    r+t ≤ finrank F ((ker p).map e) + 255 := by
  have eq := identity e p
  by_cases a : finrank F e.range < r+t
  · have := recovery a
    omega
  · omega

theorem extract (n d e r : ℚ) (loss : 8600*e ≤ 34*r)
    (deleted : r ≤ 18*(3322+1024*70)) (weighted : n ≤ d+e) :
    (7*728 ≤ d + 11/30*e → 13984 + (132/86)*n ≤ 86/10*d) ∧
    (6*785 ≤ d + 11/30*e → 11257 + (132/86)*n ≤ 86/10*d) := by
  constructor <;> intro h <;> linarith only [loss, deleted, weighted, h]

end PooledCost.BinaryBudget
