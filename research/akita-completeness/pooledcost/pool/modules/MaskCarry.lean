import Pool.TwentySlots
import Mathlib.RingTheory.Coprime.Basic

namespace PooledCost.MaskCarry

open Polynomial LinearMap Module

variable {F W : Type} [Field F] [AddCommGroup W] [Module F W]

theorem rank (a b : F[X]) (coprime : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (t : ℕ) (ht : t ≤ 728) (deg : 1320+t ≤ b.natDegree)
    (Q : degreeLT F (2048-t) →ₗ[F] W)
    (prod : ∀ v, Q v = 0 → ∃ u : F[X], u.natDegree < 2048 ∧ a*u = b*v.val) :
    1320 ≤ finrank F Q.range := by
  let _ : FiniteDimensional F (degreeLT F (2048-t)) :=
    Module.Finite.equiv (degreeLTEquiv F (2048-t)).symm
  let L : Q.ker →ₗ[F] (Fin (728-t) → F) := {
    toFun := fun v i => v.val.val.coeff (a.natDegree+i.val)
    map_add' := by intro u v; ext i; simp
    map_smul' := by intro c v; ext i; simp }
  have trivial : ∀ v, L v = 0 → v = 0 := by
    intro v hv
    apply Subtype.ext
    apply Subtype.ext
    change v.val.val = 0
    by_contra nz
    obtain ⟨u, hu, eq⟩ := prod v.val (mem_ker.mp v.property)
    have nu : u ≠ 0 := by
      intro h
      rw [h,mul_zero] at eq
      exact (mul_ne_zero hb nz) eq.symm
    have dv : a ∣ v.val.val := coprime.dvd_of_dvd_mul_left ⟨u,eq.symm⟩
    have lo := natDegree_le_of_dvd dv nz
    have r := congrArg natDegree eq
    rw [natDegree_mul ha nu, natDegree_mul hb nz] at r
    let i : Fin (728-t) := ⟨v.val.val.natDegree-a.natDegree, by omega⟩
    have zero : v.val.val.coeff (a.natDegree+i.val) = 0 := congrFun hv i
    have sum : a.natDegree+i.val = v.val.val.natDegree := Nat.add_sub_of_le lo
    rw [sum,coeff_natDegree] at zero
    exact (leadingCoeff_ne_zero.mpr nz) zero
  have inj : Function.Injective L := by
    intro v w eq
    apply sub_eq_zero.mp
    apply trivial
    suffices L (v-w) + L w = 0 + L w from add_right_cancel this
    have h : v-w+w = v := sub_add_cancel v w
    rw [← L.map_add, h, eq, zero_add]
  have loss := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi, Fintype.card_fin] at loss
  have dim := finrank_range_add_finrank_ker Q
  rw [LinearEquiv.finrank_eq (degreeLTEquiv F (2048-t)), Module.finrank_pi,
    Fintype.card_fin] at dim
  omega

theorem heights (x y z : ℕ) (pair : x + y + z ≤ 1023)
    (hx : 512 ≤ x) : y < 512 ∧ (384 ≤ y → z < 128) := by omega

theorem pair_count :
    (31 : ℕ) ^ 244 * (31^200)^41 * (2^199)^2 * 2 < (4294967197^220)^6 := by decide

theorem price (joint v c m : ℚ)
    (loss : joint ≤ 30154/10^9 + v)
    (retry : 317832282129/200960000000*v ≤
      200/199*m + 100521/78500*(19190611/32000000*v+c))
    (covered : 38/10000 < v → c ≤ 441/1000*v)
    (mean : m ≤ 919375/10^9) : joint ≤ 3830154/10^9 := by
  by_cases h : 38/10000 < v
  · linarith only [h, retry, covered h, mean]
  · linarith only [h, loss]

end PooledCost.MaskCarry
