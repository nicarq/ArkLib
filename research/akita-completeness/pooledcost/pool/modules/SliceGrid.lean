import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PooledCost.SliceGrid
open Module

variable {F I : Type} [Field F] [Fintype I]

theorem section_bound (A : I → Finset F) {b : ℕ} (hb : 1 ≤ b)
    (size : ∀ i, (A i).card ≤ b) (S : Finset (I → F))
    (within : ∀ x ∈ S, ∀ i, x i ∈ A i) (U : Submodule F (I → F))
    (diff : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ U) :
    S.card ≤ b ^ finrank F U := by
  classical
  generalize hdim : finrank F U = n
  induction n using Nat.strong_induction_on generalizing S U with
  | ind n ih =>
    by_cases hS : S.card ≤ 1
    · exact hS.trans (Nat.one_le_pow n b hb)
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (lt_of_not_ge hS)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    let p : (I → F) →ₗ[F] F := LinearMap.proj i
    let V := U ⊓ LinearMap.ker p
    have lt : V < U := by
      refine lt_of_le_not_ge inf_le_left fun h => hi ?_
      exact sub_eq_zero.mp (show p (x-y) = 0 from (h (diff x hx y hy)).2)
    have hv := Submodule.finrank_lt_finrank_of_lt lt
    rw [hdim] at hv
    have part (c : F) (_ : c ∈ A i) :
        (S.filter fun z => z i = c).card ≤ b ^ finrank F V := by
      refine ih (finrank F V) hv _ ?_ V ?_ rfl
      · exact fun z hz => within z (Finset.mem_filter.mp hz).1
      · intro u hu v hv'
        obtain ⟨hu₁, hu₂⟩ := Finset.mem_filter.mp hu
        obtain ⟨hv₁, hv₂⟩ := Finset.mem_filter.mp hv'
        exact ⟨diff u hu₁ v hv₁, sub_eq_zero.mpr (hu₂.trans hv₂.symm)⟩
    calc
      _ ≤ b ^ finrank F V * (A i).card :=
        Finset.card_le_mul_card_image_of_maps_to (f := fun z => z i)
          (fun z hz => within z hz i) _ part
      _ ≤ b ^ finrank F V * b := Nat.mul_le_mul_left _ (size i)
      _ = b ^ (finrank F V + 1) := (pow_succ _ _).symm
      _ ≤ b ^ n := Nat.pow_le_pow_right hb hv

theorem pullback {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (A : I → Finset F) {b : ℕ} (hb : 1 ≤ b) (size : ∀ i, (A i).card ≤ b)
    (S : Finset (I → F)) (within : ∀ x ∈ S, ∀ i, x i ∈ A i)
    (f : (I → F) →ₗ[F] E) (onto : Function.Surjective f)
    (W : Submodule F E) (hit : ∀ x ∈ S, f x ∈ W) :
    S.card * b ^ (finrank F E - finrank F W) ≤ b ^ Fintype.card I := by
  let g := W.mkQ.comp f
  have gg : Function.Surjective g := W.mkQ_surjective.comp onto
  have d := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr gg, finrank_top, Module.finrank_pi] at d
  have r := W.finrank_quotient_add_finrank
  have eqn : finrank F (LinearMap.ker g) + (finrank F E - finrank F W) =
      Fintype.card I := by omega
  have h : ∀ x ∈ S, g x = 0 :=
    fun x hx => (Submodule.Quotient.mk_eq_zero W).mpr (hit x hx)
  have sub := section_bound A hb size S within (LinearMap.ker g)
    (fun x hx y hy => by rw [LinearMap.mem_ker, map_sub, h x hx, h y hy, sub_zero])
  apply (Nat.mul_le_mul_right _ sub).trans
  rw [← pow_add, eqn]

end PooledCost.SliceGrid
